import Swarm.Contributions.BBFM7SignedGaussianClosure

/-! Assemble the literal shift-four margin, including the #421 high
frequency payment. The remaining hypotheses are scalar comparison
witnesses and a scalar budget inequality, not Fourier or Gaussian
integral inequalities. This is the interface to the rational checker. -/

open Finset Set MeasureTheory Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.SignedMarginAssembly

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.SignedError
open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open ActualGaussianIntegral ActualSignedArc128 OuterUnconditionalCurvature
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure LiteralHighTail128

noncomputable section
set_option maxHeartbeats 4000000

structure Slabs where
  n : ℕ
  edge : ℕ → ℝ
  cell : ℕ → AngularCell
  lower : ℕ → ℝ
  upper : ℕ → Option ℝ

structure SlabsOK (m : ℕ) (lam : ℝ) (q : ℕ) (L U : ℝ) (p : Slabs) : Prop where
  start : p.edge 0 = L
  finish : p.edge p.n = U
  valid : ∀ i < p.n, AngularOK m lam q (p.cell i)
  nonneg : ∀ i < p.n, 0 ≤ p.lower i
  envelopeLe : ∀ i < p.n, ∀ v, p.upper i = some v → p.lower i ≤ v
  ordered : ∀ i < p.n, p.edge i ≤ p.edge (i+1)
  edgeLe : ∀ i < p.n, p.edge (i+1) ≤ U
  contained : ∀ i < p.n, p.edge i = p.edge (i+1) ∨
    (p.lower i ≤ p.edge i ∧
      (∀ v, p.upper i = some v → p.edge (i+1) ≤ v) ∧
      p.edge (i+1)/R m lam ≤ (p.cell i).beta*lam)

def rewardSum (p : Slabs) (n : ℕ) : ℝ :=
  ∑ i ∈ range p.n,rewardPayment (p.cell i) (p.lower i) (p.upper i) n

def crossPayment (w : AngularCell) (a : ℝ) (b : Option ℝ) (An Ap T : ℝ) : ℝ :=
  min (An*evenMoment w.damp a b 3)
    ((Ap^2/(2*T))*evenMoment w.damp a b 3+(T/2)*squarePayment w a b 3)

def crossSum (p : Slabs) (An Ap : ℝ) (T : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range p.n,crossPayment (p.cell i) (p.lower i) (p.upper i) An Ap (T i)

/-- A scalar envelope for a fixed slab with a moving actual endpoint.
An empty clamped slab need not satisfy the angular cutoff. -/
theorem clamped_cutoff (m : ℕ) (lam A beta u : ℝ)
    (hv : 0 < V m lam) (hA : A ≤ lam*R m lam) (hb : 0 ≤ beta)
    (hu : u ≤ beta*A) : u/R m lam ≤ beta*lam := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 hv)).2
  have h := mul_le_mul_of_nonneg_left hA hb
  nlinarith only [hu,h]

private theorem empty_reward (m : ℕ) (lam : ℝ) (q : ℕ) (L U : ℝ)
    (p : Slabs) (h : SlabsOK m lam q L U p) (i n : ℕ) (hi : i < p.n) :
    0 ≤ rewardPayment (p.cell i) (p.lower i) (p.upper i) n := by
  have w := h.valid i hi
  have hp := rewardPayment_sound (p.cell i) (p.lower i) (p.lower i) (p.lower i)
    (p.upper i) n w.dampPos w.extraNonneg w.fracNonneg w.fracLe
    (h.nonneg i hi) le_rfl le_rfl
    (h.envelopeLe i hi)
  simpa using hp

private theorem empty_cross (m : ℕ) (lam : ℝ) (q : ℕ) (L U : ℝ)
    (p : Slabs) (h : SlabsOK m lam q L U p) (i : ℕ) (hi : i < p.n)
    (An Ap T : ℝ) (hn : 0 ≤ An) (ht : 0 < T) :
    0 ≤ crossPayment (p.cell i) (p.lower i) (p.upper i) An Ap T := by
  have w := h.valid i hi
  have hj := evenMoment_sound (p.cell i).damp (p.lower i) (p.lower i) (p.lower i)
    (p.upper i) 3 w.dampPos (h.nonneg i hi) le_rfl le_rfl
    (h.envelopeLe i hi)
  have hk := squarePayment_sound (p.cell i) (p.lower i) (p.lower i) (p.lower i)
    (p.upper i) w.dampPos w.extraNonneg w.fracNonneg w.fracLe
    (h.nonneg i hi) le_rfl le_rfl
    (h.envelopeLe i hi)
  have hJ : 0 ≤ evenMoment (p.cell i).damp (p.lower i) (p.upper i) 3 := by simpa using hj
  have hK : 0 ≤ squarePayment (p.cell i) (p.lower i) (p.upper i) 3 := by simpa using hk
  unfold crossPayment
  exact le_min (mul_nonneg hn hJ)
    (add_nonneg (mul_nonneg (by positivity) hJ) (mul_nonneg (by positivity) hK))

theorem fourth_partition (m : ℕ) (lam b4 : ℝ) (p : Slabs)
    (hl : 0 < lam) (hv : 0 < V m lam) (hb4 : 0 ≤ b4)
    (h4 : maxMoment (depth m) m (ztilt lam) fourthWeight ≤ 24*b4*(R m lam)^4)
    (hp : SlabsOK m lam 2 0 (R m lam*(9*lam/32)) p) :
    (∫ s in (0:ℝ)..(R m lam*(9*lam/32)),errorFourth m lam s) ≤ b4*rewardSum p 3 := by
  have h := slab_sum_le (errorFourth m lam) (fourth_cont m lam) p.edge
    (fun i => b4*rewardPayment (p.cell i) (p.lower i) (p.upper i) 3) p.n (by
      intro i hi
      rcases hp.contained i hi with he | ⟨hal,hub,hc⟩
      · rw [he,intervalIntegral.integral_same]
        exact mul_nonneg hb4 (empty_reward m lam 2 _ _ p hp i 3 hi)
      · have hs : p.edge (i+1)/R m lam ≤ 9*lam/32 :=
          (div_le_iff₀ (Real.sqrt_pos.2 hv)).2 (by
            simpa only [mul_comm] using hp.edgeLe i hi)
        exact fourth_integral_payment m lam b4 (p.cell i) hl hv (hp.valid i hi) hb4 h4
          (p.lower i) (p.edge i) (p.edge (i+1)) (p.upper i) (hp.nonneg i hi)
          hal (hp.ordered i hi) hub hc hs)
  rw [hp.start,hp.finish,← Finset.mul_sum] at h
  exact h

theorem pair_partition (m : ℕ) (lam b3 : ℝ) (p : Slabs)
    (hl : 0 < lam) (hv : 0 < V m lam)
    (h3 : maxMoment (depth m) m (ztilt lam) cubicWeight ≤ 6*b3*(R m lam)^3)
    (hp : SlabsOK m lam 2 0 (R m lam*(9*lam/32)) p) :
    (∫ s in (0:ℝ)..(R m lam*(9*lam/32)),errorPair m lam s) ≤ (b3^2/2)*rewardSum p 4 := by
  have h := slab_sum_le (errorPair m lam) (pair_cont m lam) p.edge
    (fun i => (b3^2/2)*rewardPayment (p.cell i) (p.lower i) (p.upper i) 4) p.n (by
      intro i hi
      rcases hp.contained i hi with he | ⟨hal,hub,hc⟩
      · rw [he,intervalIntegral.integral_same]
        exact mul_nonneg (by positivity) (empty_reward m lam 2 _ _ p hp i 4 hi)
      · have hs : p.edge (i+1)/R m lam ≤ 9*lam/32 :=
          (div_le_iff₀ (Real.sqrt_pos.2 hv)).2 (by
            simpa only [mul_comm] using hp.edgeLe i hi)
        exact pair_integral_payment m lam b3 (p.cell i) hl hv (hp.valid i hi) h3
          (p.lower i) (p.edge i) (p.edge (i+1)) (p.upper i) (hp.nonneg i hi)
          hal (hp.ordered i hi) hub hc hs)
  rw [hp.start,hp.finish,← Finset.mul_sum] at h
  exact h

theorem cross_partition (m : ℕ) (lam scale bx An Ap : ℝ) (p : Slabs) (T : ℕ → ℝ)
    (hl : 0 < lam) (hv : 0 < V m lam) (hs : 0 < scale) (hb : 0 ≤ bx) (hn : 0 ≤ An)
    (ht : ∀ i < p.n, 0 < T i)
    (hAn : E m lam (adverse m lam scale) ≤ An)
    (hAp : E m lam (fun l => (adverse m lam scale l)^2) ≤ Ap^2)
    (hx : scale*maxMoment (depth m) m (ztilt lam) cubicWeight ≤ 6*bx*lam*(R m lam)^4)
    (hp : SlabsOK m lam 2 0 (R m lam*(9*lam/32)) p) :
    (∫ s in (0:ℝ)..(R m lam*(9*lam/32)),errorCross m lam s) ≤ bx*crossSum p An Ap T := by
  have h := slab_sum_le (errorCross m lam) (cross_cont m lam) p.edge
    (fun i => bx*crossPayment (p.cell i) (p.lower i) (p.upper i) An Ap (T i)) p.n (by
      intro i hi
      rcases hp.contained i hi with he | ⟨hal,hub,hc⟩
      · rw [he,intervalIntegral.integral_same]
        exact mul_nonneg hb (empty_cross m lam 2 _ _ p hp i hi An Ap (T i) hn (ht i hi))
      · have hsmall : p.edge (i+1)/R m lam ≤ 9*lam/32 :=
          (div_le_iff₀ (Real.sqrt_pos.2 hv)).2 (by
            simpa only [mul_comm] using hp.edgeLe i hi)
        exact actual_cross_integral_payment m lam scale bx An Ap (T i) (p.cell i)
          hl hv (hp.valid i hi) hs hb hn (ht i hi) hAn hAp hx
          (p.lower i) (p.edge i) (p.edge (i+1)) (p.upper i) (hp.nonneg i hi)
          hal (hp.ordered i hi) hub hc hsmall)
  rw [hp.start,hp.finish,← Finset.mul_sum] at h
  exact h

theorem middle_partition (m k : ℕ) (lam : ℝ) (p : Slabs)
    (hl : 0 < lam) (hv : 0 < V m lam)
    (hp : SlabsOK m lam 0 (R m lam*(9*lam/32)) (R m lam*(2*lam)) p) :
    (∫ s in (R m lam*(9*lam/32))..(R m lam*(2*lam)),
      normalizedTailIntegrand m k lam s) ≤ rewardSum p 1 := by
  have h := slab_sum_le (normalizedTailIntegrand m k lam) (mid_cont m k lam) p.edge
    (fun i => rewardPayment (p.cell i) (p.lower i) (p.upper i) 1) p.n (by
      intro i hi
      rcases hp.contained i hi with he | ⟨hal,hub,hc⟩
      · rw [he,intervalIntegral.integral_same]
        exact empty_reward m lam 0 _ _ p hp i 1 hi
      · exact middle_integral_payment m k lam (p.cell i) hl hv (hp.valid i hi)
          (p.lower i) (p.edge i) (p.edge (i+1)) (p.upper i) (hp.nonneg i hi)
          hal (hp.ordered i hi) hub hc)
  rw [hp.start,hp.finish] at h
  exact h

/-- Exact change of variables for an arbitrary source payoff; no
absolute-value replacement of the signed Gaussian is made. -/
theorem normalized_weighted_integral (m : ℕ) (lam a b : ℝ)
    (hv : 0 < V m lam) (f : ℝ → ℝ) :
    (V m lam)^((3:ℝ)/2)*(∫ theta in a..b,2*(1-Real.cos theta)*f theta) =
      ∫ s in (R m lam*a)..(R m lam*b),multiplier m lam s*f (s/R m lam) := by
  let r := R m lam
  have hr : 0 < r := Real.sqrt_pos.2 hv
  let g := fun s => multiplier m lam s*f (s/r)
  have hcomp := intervalIntegral.integral_comp_mul_left (a := a) (b := b) (c := r) g
  have hinv : (∫ s in (r*a)..(r*b),g s) = r*∫ theta in a..b,g (r*theta) := by
    rw [hcomp hr.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hpow : (V m lam)^((3:ℝ)/2) = V m lam*r := by
    dsimp [r,R]
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hv,Real.rpow_one,← Real.sqrt_eq_rpow]
  change _ = ∫ s in (r*a)..(r*b),g s
  rw [hinv,hpow,mul_comm (V m lam) r,mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  have he : r*theta/r=theta := by field_simp [hr.ne']
  dsimp [g,multiplier]
  change V m lam*(2*(1-Real.cos theta)*f theta) =
    2*V m lam*(1-Real.cos (r*theta/r))*f (r*theta/r)
  rw [he]
  ring

theorem normalized_error_split (m : ℕ) (lam s : ℝ) :
    multiplier m lam s*E m lam (signedPathErrorS (depth m) m lam 4 (s/R m lam)) =
      errorFourth m lam s+errorPair m lam s+errorCross m lam s := by
  let z := ztilt lam
  have hz : 0 ≤ z := (Real.exp_pos _).le
  let F := fun l => retained 1 (factorsAt m lam s l)*sumE (factorsAt m lam s l)
  let P := fun l => retained 2 (factorsAt m lam s l)*pairI (factorsAt m lam s l)
  let X := fun l => ((s/R m lam)/lam)*max 0 (lam*meanLoss (depth m) z l-4)*
    (retained 1 (factorsAt m lam s l)*sumI (factorsAt m lam s l))
  have addE (f g : (ℕ → ℕ) → ℝ) : E m lam (fun l => f l+g l)=E m lam f+E m lam g := by
    have he : (fun l => f l+g l)=(fun l => 1*f l+1*g l+0) := by funext l; ring
    rw [he]
    unfold E
    rw [joint_linear (depth m) m m 0 le_rfl z hz]
    ring
  have he : signedPathErrorS (depth m) m lam 4 (s/R m lam) =
      (fun l => (F l+P l)+X l) := rfl
  rw [he,addE,addE]
  unfold errorFourth errorPair errorCross
  change multiplier m lam s*(E m lam F+E m lam P+E m lam X) =
    multiplier m lam s*E m lam F+multiplier m lam s*E m lam P+multiplier m lam s*E m lam X
  ring

/-- All remaining inputs are the actual scalar moment inequalities,
table witnesses, and the explicit budget comparison. In particular
neither the old hlow_margin nor any integrated payoff is a premise. -/
theorem hlow_margin_from_scalar_certificate (m k : ℕ)
    (lam A C D0 A0 b3 b4 bx scale An Ap : ℝ)
    (p4 p6 px pm : Slabs) (wt wd : AngularCell) (T : ℕ → ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam)
    (hk : (k:ℝ)=refMean (depth m) m (ztilt lam)-4/lam)
    (hA0 : 0 ≤ A) (hA : A ≤ lam*R m lam)
    (hC0 : 0 < C) (hC : C ≤ Real.sqrt ((m:ℝ)*lam))
    (h4n : 0 ≤ b4) (hxn : 0 ≤ bx) (hscale : 0 < scale) (hAn0 : 0 ≤ An)
    (hT : ∀ i < px.n,0 < T i)
    (h4 : maxMoment (depth m) m (ztilt lam) fourthWeight ≤ 24*b4*(R m lam)^4)
    (h3 : maxMoment (depth m) m (ztilt lam) cubicWeight ≤ 6*b3*(R m lam)^3)
    (hx : scale*maxMoment (depth m) m (ztilt lam) cubicWeight ≤ 6*bx*lam*(R m lam)^4)
    (hAn : E m lam (adverse m lam scale) ≤ An)
    (hAp : E m lam (fun l => (adverse m lam scale l)^2) ≤ Ap^2)
    (hD : E m lam (fun p => varShift (depth m) (ztilt lam) p/(V m lam)) ≤ D0)
    (hM : E m lam (fun p => ((lam*meanLoss (depth m) (ztilt lam) p-4)/
      (lam*R m lam))^2) ≤ A0^2)
    (hG : 0 ≤ 1-(3/2)*D0-(13/5)*A0^2)
    (hp4 : SlabsOK m lam 2 0 (R m lam*(9*lam/32)) p4)
    (hp6 : SlabsOK m lam 2 0 (R m lam*(9*lam/32)) p6)
    (hpx : SlabsOK m lam 2 0 (R m lam*(9*lam/32)) px)
    (hpm : SlabsOK m lam 0 (R m lam*(9*lam/32)) (R m lam*(2*lam)) pm)
    (ht : GaussianOK m lam wt) (hd : GaussianOK m lam wd)
    (hbudget :
      b4*rewardSum p4 3+(b3^2/2)*rewardSum p6 4+bx*crossSum px An Ap T+
      rewardSum pm 1+exponentialTail2 (C/25) (2*A)+2*exponentialTail2 (C/80) (8*A)+
      rewardPayment wt ((9/32)*A) none 1+(1/(12*V m lam))*rewardPayment wd 0 none 2 ≤
        (1253/1000)*(1-(3/2)*D0-(13/5)*A0^2)) :
    (∫ theta in (0:ℝ)..(9*lam/32),2*(1-Real.cos theta)*
      E m lam (signedPathErrorS (depth m) m lam 4 theta))+
    (∫ theta in (9*lam/32)..Real.pi,2*(1-Real.cos theta)*
      |ExactFourier.phase (numB (2*m)) (ztilt lam) k theta|) ≤
    ∫ theta in (0:ℝ)..(9*lam/32),2*(1-Real.cos theta)*
      mixGaussian (depth m) m (ztilt lam) theta k := by
  have hm : 0 < (m:ℝ) := by
    by_contra hn
    push Not at hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hl.le
    linarith only [h,hN]
  have hv : 0 < V m lam :=
    lt_of_lt_of_le (by positivity : 0 < (23/20:ℝ)*(m:ℝ)/lam)
      (variance_small_lower_eighth m lam hl hl8 hN)
  let s0 := R m lam*(9*lam/32)
  let q := (V m lam)^((3:ℝ)/2)
  have hq : 0 < q := Real.rpow_pos_of_pos hv _
  have hf4 := fourth_partition m lam b4 p4 hl hv h4n h4 hp4
  have hf6 := pair_partition m lam b3 p6 hl hv h3 hp6
  have hfx := cross_partition m lam scale bx An Ap px T hl hv hscale hxn hAn0 hT
    hAn hAp hx hpx
  have hmid := middle_partition m k lam pm hl hv hpm
  have hhi := literal_high_integral_payment m k lam A C hl hl8 hN hA0 hA hC0 hC
  have hga := truncated_gaussian_lower m k lam s0 ((9/32)*A) D0 A0 wt wd hl hv ht hd
    (by positivity) (by dsimp [s0]; nlinarith only [hA]) hk hD hM hG
  have hlow := normalized_weighted_integral m lam 0 (9*lam/32) hv
    (fun theta => E m lam (signedPathErrorS (depth m) m lam 4 theta))
  rw [mul_zero] at hlow
  have he : (fun s => multiplier m lam s*E m lam
      (signedPathErrorS (depth m) m lam 4 (s/R m lam))) =
    (fun s => errorFourth m lam s+errorPair m lam s+errorCross m lam s) :=
    funext (normalized_error_split m lam)
  have hi45 : IntervalIntegrable (fun s => errorFourth m lam s+errorPair m lam s)
      volume 0 s0 :=
    ((fourth_cont m lam).add (pair_cont m lam)).intervalIntegrable _ _
  have hix : IntervalIntegrable (errorCross m lam) volume 0 s0 :=
    (cross_cont m lam).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (errorFourth m lam) volume 0 s0 :=
    (fourth_cont m lam).intervalIntegrable _ _
  have hi6 : IntervalIntegrable (errorPair m lam) volume 0 s0 :=
    (pair_cont m lam).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_add hi45 hix,
    intervalIntegral.integral_add hi4 hi6] at hlow
  have hmids := normalized_tail_substitution m k lam (9*lam/32) (2*lam) hv
  have hgs := normalized_weighted_integral m lam 0 (9*lam/32) hv
    (fun theta => mixGaussian (depth m) m (ztilt lam) theta k)
  rw [mul_zero] at hgs
  change _ = ∫ s in (0:ℝ)..s0,multiplier m lam s*mixAt m k lam s at hgs
  let f := fun theta => 2*(1-Real.cos theta)*
    |ExactFourier.phase (numB (2*m)) (ztilt lam) k theta|
  have hfc : Continuous f := by
    dsimp [f]
    exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (ExactFourier.phase_continuous (numB (2*m)) (ztilt lam) k).abs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (μ := volume) (9*lam/32) (2*lam)) (hfc.intervalIntegrable (μ := volume) (2*lam) Real.pi)
  apply (mul_le_mul_iff_of_pos_left hq).mp
  rw [mul_add]
  change q*(∫ theta in (0:ℝ)..(9*lam/32),2*(1-Real.cos theta)*
      E m lam (signedPathErrorS (depth m) m lam 4 theta))+
    q*(∫ theta in (9*lam/32)..Real.pi,f theta) ≤
    q*(∫ theta in (0:ℝ)..(9*lam/32),2*(1-Real.cos theta)*
      mixGaussian (depth m) m (ztilt lam) theta k)
  rw [← hsplit,mul_add]
  dsimp [q,f]
  rw [hlow,hmids,hgs]
  dsimp [s0] at hga
  linarith only [hf4,hf6,hfx,hmid,hhi,hga,hbudget]

end

#print axioms normalized_weighted_integral
#print axioms normalized_error_split
#print axioms hlow_margin_from_scalar_certificate

end Swarm.BBFM7.SignedMarginAssembly
