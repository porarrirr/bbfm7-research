import Swarm.Contributions.BBFM7VarianceShortfallScalar

/-! Literal low-frequency signed integral comparison, with the new
Gaussian reference payment and no integrability assumption. The continuity
proofs are taken from the continuity section of #418, whose failed CI
diagnostics were in other declarations. No import of the failed module. -/
open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
namespace Swarm.BBFM7.VarianceShortfallReference
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns
open ActualSignedArc128 ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open OuterReferenceMoments OuterDependentMoments OuterFourierDamping OuterUnconditionalCurvature
noncomputable section
set_option maxHeartbeats 2000000

private lemma joint_continuous :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect,conditional,weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m-a+j) tail)) (fun tail => hf _)))).div_const _

private lemma continuous_signed_damp (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).damp) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_signed_imagCost (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_signed_realCost (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).realCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_retained (bs : List (ℝ × ℝ)) (k : ℕ) :
    Continuous (fun t => retained k (signedFactors bs t)) := by
  induction bs generalizing k with
  | nil =>
    simp only [signedFactors,List.map_nil,retained]
    exact continuous_const
  | cons a bs ih =>
    cases k with
    | zero =>
      change Continuous (fun t =>
        (signedBernoulli a.1 (a.2*t)).damp*retained 0 (signedFactors bs t))
      exact (continuous_signed_damp a).mul (ih 0)
    | succ k =>
      change Continuous (fun t => max (retained k (signedFactors bs t))
        ((signedBernoulli a.1 (a.2*t)).damp*retained (k+1) (signedFactors bs t)))
      exact (ih k).max ((continuous_signed_damp a).mul (ih (k+1)))

private lemma continuous_sumI (bs : List (ℝ × ℝ)) :
    Continuous (fun t => sumI (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,sumI,List.sum_nil]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t =>
      (signedBernoulli a.1 (a.2*t)).imagCost+sumI (signedFactors bs t))
    exact (continuous_signed_imagCost a).add ih

private lemma continuous_sumE (bs : List (ℝ × ℝ)) :
    Continuous (fun t => sumE (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,sumE,List.sum_nil]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t =>
      (signedBernoulli a.1 (a.2*t)).realCost+sumE (signedFactors bs t))
    exact (continuous_signed_realCost a).add ih

private lemma continuous_pairI (bs : List (ℝ × ℝ)) :
    Continuous (fun t => pairI (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,pairI]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost*
      sumI (signedFactors bs t)+pairI (signedFactors bs t))
    exact ((continuous_signed_imagCost a).mul (continuous_sumI bs)).add ih

theorem signed_error_continuous (d m : ℕ) (lam S : ℝ) (l : ℕ → ℕ) :
    Continuous (fun theta => signedPathErrorS d m lam S theta l) := by
  let bs := actualBits d m (Real.exp (-lam)) l
  have hβ : Continuous (fun t : ℝ => t/lam) := by fun_prop
  exact (((continuous_retained bs 1).mul (continuous_sumE bs)).add
    ((continuous_retained bs 2).mul (continuous_pairI bs))).add
    ((hβ.mul continuous_const).mul
      ((continuous_retained bs 1).mul (continuous_sumI bs)))

theorem actual_signed_error_integrable (d m : ℕ) (lam S a b : ℝ) :
    IntervalIntegrable (fun theta => 2*(1-Real.cos theta)*
      jointExpect d m m 0 (Real.exp (-lam)) (signedPathErrorS d m lam S theta))
      volume a b := by
  have hc := joint_continuous d m m 0 (Real.exp (-lam))
    (fun t l => signedPathErrorS d m lam S t l)
    (fun l => signed_error_continuous d m lam S l)
  have hw : Continuous (fun t : ℝ => 2*(1-Real.cos t)) := by fun_prop
  exact (hw.mul hc).intervalIntegrable (μ := volume) a b

/-- Exact connection to the actual signed Taylor error, not an unsigned
Gaussian approximation. Both terms use the literal jointExpect law. -/
theorem literal_signed_low_arc (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    let d := Nat.log 2 m+1
    let z := Real.exp (-lam)
    let V0 := V m lam
    let a := 9*lam/32
    Real.sqrt (Real.pi/2)*gaussianScore d m z V0 k -
      referencePayment (shortfallUpper d m z V0) (Real.sqrt V0*a) V0 -
      V0^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,
        2*(1-Real.cos t)*jointExpect d m m 0 z (signedPathErrorS d m lam 4 t)) ≤
      V0^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,
        2*(1-Real.cos t)*ExactFourier.phase (numB (2*m)) z k t) := by
  dsimp only
  let d := Nat.log 2 m
  let d1 := d+1
  let z := Real.exp (-lam)
  let V0 := V m lam
  let a := 9*lam/32
  let W := fun t : ℝ => 2*(1-Real.cos t)
  let G := fun t => mixGaussian d1 m z t k
  let E := fun t => jointExpect d1 m m 0 z (signedPathErrorS d1 m lam 4 t)
  let P := fun t => ExactFourier.phase (numB (2*m)) z k t
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hw : Continuous W := by dsimp [W]; fun_prop
  have hg : Continuous G := joint_continuous d1 m m 0 z
    (fun t l => shiftedGaussian (actualBits d1 m z l) t (k:ℝ))
    (fun l => by unfold shiftedGaussian; fun_prop)
  have he : Continuous E := joint_continuous d1 m m 0 z
    (fun t l => signedPathErrorS d1 m lam 4 t l)
    (fun l => signed_error_continuous d1 m lam 4 l)
  have hp : Continuous P := by
    unfold P ExactFourier.phase
    apply continuous_finsetSum
    intro j _
    fun_prop
  have hpoint : ∀ t ∈ Icc (0:ℝ) a, W t*G t-W t*E t ≤ W t*P t := by
    intro t ht
    have h := actual_source_signed_lower_shift d m lam 4 t k hd hl
      (by norm_num) ht.1 ht.2 hk
    have hw0 : 0 ≤ W t := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one t))
    have hh := mul_le_mul_of_nonneg_left h hw0
    change W t*(G t-E t) ≤ W t*P t at hh
    linarith only [hh]
  have hint := intervalIntegral.integral_mono_on ha
    (((hw.mul hg).sub (hw.mul he)).intervalIntegrable (μ := volume) 0 a)
    ((hw.mul hp).intervalIntegrable (μ := volume) 0 a) hpoint
  change (∫ t : ℝ in 0..a, (W*G) t - (W*E) t) ≤ _ at hint
  rw [intervalIntegral.integral_sub ((hw.mul hg).intervalIntegrable (μ := volume) 0 a)
    ((hw.mul he).intervalIntegrable (μ := volume) 0 a)] at hint
  have hV0 : 0 ≤ V0 := by
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have h := GlobalVariancePotential.variance_lower m lam hl hl8 hN
    exact (show 0 ≤ (23/18:ℝ)*(m:ℝ)/lam by positivity).trans h
  have hmul := mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hV0 ((3:ℝ)/2))
  rw [mul_sub] at hmul
  have hG := literal_small_tilt_gaussian_payment m k lam hl hl8 hN
  change Real.sqrt (Real.pi/2)*gaussianScore d1 m z V0 k -
    referencePayment (shortfallUpper d1 m z V0) (Real.sqrt V0*a) V0 ≤
    V0^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,(W*G) t) at hG
  change Real.sqrt (Real.pi/2)*gaussianScore d1 m z V0 k -
    referencePayment (shortfallUpper d1 m z V0) (Real.sqrt V0*a) V0 -
    V0^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,(W*E) t) ≤
    V0^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,(W*P) t)
  linarith only [hG,hmul]

#print axioms actual_signed_error_integrable
#print axioms literal_signed_low_arc
end
end Swarm.BBFM7.VarianceShortfallReference
