import Swarm.Contributions.BBFM7LiteralCarryDominator
import Swarm.Contributions.BBFM7UnboundedCoarseTable

/-! Pay the explicit fine residual and the entire finite-band coarse
suffix without stochastic independence or an assumed hdom field.
All tail sums below are finite, at the actual physical depth. -/

open Finset Set
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryResiduals

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.AllTiltDisplacement
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance OuterReferenceMoments
open ExcessDecoder ClippedGeometricLaw SourceDeficitWindow
open DirectedScalarReplay DirectedFiniteDominator
open FiniteCarryResidual SourceDeficitPayment
open FiniteMeanCompletion UnboundedSourceDeficit UnboundedCoarseTable
open ExactWindowCarry LiteralCarryDominator

noncomputable section

lemma lossCoeff_logistic (lam : ℝ) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i =
      2*(lam*(2:ℝ)^i)*(ReferenceVariance.p (lam*(2:ℝ)^i)-
        ReferenceVariance.p (2*(lam*(2:ℝ)^i))) := by
  have ht : levelTilt i (Real.exp (-lam))=Real.exp (-(lam*(2:ℝ)^i)) := by
    rw [tilt_exp,neg_mul]
  have h2 : (Real.exp (-(lam*(2:ℝ)^i)))^2=
      Real.exp (-(2*(lam*(2:ℝ)^i))) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  unfold lossCoeff
  rw [ht,h2,probability_exp_neg,probability_exp_neg]
  ring

lemma logistic_drop (t : ℝ) (ht : 0≤t) :
    ReferenceVariance.p t-ReferenceVariance.p (2*t)≤t/4 := by
  let f : ℝ → ℝ := fun x => ReferenceVariance.p x+x/4
  have hd (x : ℝ) : HasDerivAt f (-ReferenceVariance.v x+1/4) x := by
    simpa [f] using (p_deriv x).add ((hasDerivAt_id x).div_const (4:ℝ))
  have hf : Continuous f :=
    continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(hd x).deriv]; linarith only [v_le_quarter x])
  have h := hm (show t∈Ici (0:ℝ) from ht)
    (show 2*t∈Ici (0:ℝ) by change 0≤2*t; positivity)
    (show t≤2*t by linarith)
  change ReferenceVariance.p t+t/4≤ReferenceVariance.p (2*t)+(2*t)/4 at h
  linarith only [h]

lemma lossCoeff_fine (lam : ℝ) (hl : 0≤lam) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i≤(lam*(2:ℝ)^i)^2/2 := by
  rw [lossCoeff_logistic]
  have ht : 0≤lam*(2:ℝ)^i := by positivity
  have h := mul_le_mul_of_nonneg_left (logistic_drop _ ht)
    (show 0≤2*(lam*(2:ℝ)^i) by positivity)
  nlinarith only [h]

lemma fine_prob (lam : ℝ) (i : ℕ) (ht : lam*(2:ℝ)^i≤1/2) :
    (1/3:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) := by
  rw [tilt_exp,neg_mul]
  have h := Real.add_one_le_exp (-(lam*(2:ℝ)^i))
  change (1/3:ℝ)≤Real.exp (-(lam*(2:ℝ)^i))/
    (1+Real.exp (-(lam*(2:ℝ)^i)))
  apply (le_div_iff₀ (by positivity)).2
  linarith only [h,ht]

lemma geometric_fine_sum (lam : ℝ) (s : ℕ) :
    (∑ i ∈ range s,(lam*(2:ℝ)^i)^2/2)≤(lam*(2:ℝ)^s)^2/6 := by
  induction s with
  | zero => simp; positivity
  | succ s ih =>
    rw [Finset.sum_range_succ,pow_succ]
    nlinarith only [ih]

lemma fine_stride_le (lam : ℝ) (hl : 0≤lam) {i s : ℕ} (hi : i≤s) :
    lam*(2:ℝ)^i≤lam*(2:ℝ)^s :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi) hl

/-- The actual residual built by actual_hdom_none has the exact #422
finePay bound, for any physical pivot whose omitted prefix ends below
the prescribed cutoff. The omitted prefix may be empty. -/
theorem actual_fineResidual_payment (D m s : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b : ℚ) (cut : ℕ) (hc : cut≤4) (hsD : s≤D)
    (hs : s=0 ∨ lam*(2:ℝ)^s≤1/4096) :
    actualNorm D m (Real.exp (-lam))
      (fineResidual s (cut+13) (weights a b) lam (Real.exp (-lam)))≤
        (finePay (rows a b 19) cut:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp (i : ℕ) (hi : i<s) : (1/3:ℝ)≤SmallTilt.prob (levelTilt i z) := by
    apply fine_prob
    rcases hs with h|h
    · omega
    · have hle := fine_stride_le lam hl.le (Nat.le_of_lt hi)
      linarith only [hle,h]
  have hsum : (∑ i ∈ range s,lossCoeff lam z i)≤1/(6*(4096:ℝ)^2) := by
    rcases hs with h|h
    · simp [h] <;> norm_num
    · calc
        _ ≤ ∑ i ∈ range s,(lam*(2:ℝ)^i)^2/2 :=
          Finset.sum_le_sum (fun i _ => lossCoeff_fine lam hl.le i)
        _ ≤ (lam*(2:ℝ)^s)^2/6 := geometric_fine_sum lam s
        _ ≤ _ := by
          have hsq := pow_le_pow_left₀ (show 0≤lam*(2:ℝ)^s by positivity) h 2
          norm_num at hsq ⊢
          linarith only [hsq]
  have hP : actualNorm D m z (previous s)≤8 := by
    by_cases h0 : s=0
    · unfold actualNorm
      rw [show (fun l => (previous s l)^2)=(fun _ : ℕ → ℕ => (0:ℝ)) by
        funext l; simp [previous,h0]]
      rw [joint_const D m m 0 le_rfl z hz.le]
      norm_num
    · have hi : s-1<s := by omega
      have hnorm := actual_fine_lag_norm D m (s-1) z hz hz1
        (by omega) (hp _ hi)
      simpa [previous,h0] using hnorm
  let c := adjoint (cut+13) (weights a b) 0/2
  have hc0 : 0≤c :=
    div_nonneg (adjoint_nonneg _ _ (weights_nonneg a b) 0) (by norm_num)
  have he := predecessor_coeff a b cut hc
  have h := actual_finePay_budget D m z hz hz1 (rows a b 19) cut
    (range s) (lossCoeff lam z)
    (fun i hi => by have := mem_range.mp hi; omega)
    (fun i hi => hp i (mem_range.mp hi))
    (fun i _ => lossCoeff_nonneg lam z hl.le hz hz1 i)
    hsum (previous s) hP c hc0 he
  exact h

/-- Literal capacity controls the scaled loss on a coarse physical
layer, pathwise, not only in expectation. -/
lemma coarse_path_cap (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (hi : i<D) (l : ℕ → ℕ) (hcap : CapOK D m l) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤
      2*((m:ℝ)*lam)*Real.exp (-(lam*(2:ℝ)^i)) := by
  let t := lam*(2:ℝ)^i
  let z := Real.exp (-lam)
  have hp : ReferenceVariance.p t≤Real.exp (-t) := by
    rw [← probability_exp_neg]
    exact prob_le_tilt _ (Real.exp_pos _).le
  have hc : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (hcap i hi)).trans
      (Nat.div_mul_le_self m (2^i))
  have h0 : 0≤t := by dsimp [t]; positivity
  have ha : lossCoeff lam z i≤2*t*Real.exp (-t) := by
    rw [lossCoeff_logistic]
    change 2*t*(ReferenceVariance.p t-ReferenceVariance.p (2*t))≤_
    have h := p_nonneg (2*t)
    exact mul_le_mul_of_nonneg_left (by linarith only [hp,h]) (by positivity)
  calc
    _≤(2*t*Real.exp (-t))*(l i:ℝ) :=
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _=(2*Real.exp (-t))*((l i:ℝ)*(2:ℝ)^i*lam) := by dsimp [t]; ring
    _≤(2*Real.exp (-t))*((m:ℝ)*lam) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hl.le) (by positivity)
    _=_ := by dsimp [t]; ring

lemma exp64_small : Real.exp (-64)≤1/(2:ℝ)^64 := by
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have h64 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 64
  rw [← Real.exp_nat_mul] at h64
  norm_num at h64
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by positivity) h64

/-- The finite-count beyond-table pad 10^-8 is unconditional on CapOK.
In particular it pays every omitted high layer, not a bounded-depth
sample and not a probabilistic tail assumption. -/
theorem finite_high_suffix_payment (D m i0 h : ℕ) (lam : ℝ) (hl : 0<lam)
    (hN : (m:ℝ)*lam≤400) (hD : i0+h≤D)
    (ht : 64≤lam*(2:ℝ)^i0)
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    (∑ j ∈ range h,lossCoeff lam (Real.exp (-lam)) (i0+j)*
      (l (i0+j):ℝ))≤1/10^8 := by
  let t := lam*(2:ℝ)^i0
  have he : Real.exp (-t)≤1/(2:ℝ)^64 :=
    (Real.exp_le_exp.mpr (by dsimp [t]; linarith only [ht])).trans exp64_small
  have hcut : Real.exp (-t)≤1/4 := by norm_num at he; linarith only [he]
  have hs := exp_high_sum h t hcut
  calc
    _≤∑ j ∈ range h,2*((m:ℝ)*lam)*Real.exp (-(lam*(2:ℝ)^(i0+j))) :=
      Finset.sum_le_sum (fun j hj => coarse_path_cap D m (i0+j) lam hl
        (by have := mem_range.mp hj; omega) l hcap)
    _≤∑ j ∈ range h,800*Real.exp (-(t*(2:ℝ)^j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [pow_add,← mul_assoc]
      change 2*((m:ℝ)*lam)*Real.exp (-(t*(2:ℝ)^j))≤_
      exact mul_le_mul_of_nonneg_right (by linarith only [hN]) (Real.exp_pos _).le
    _=800*(∑ j ∈ range h,Real.exp (-(t*(2:ℝ)^j))) := by rw [Finset.mul_sum]
    _≤800*(2*Real.exp (-t)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _≤1/10^8 := by norm_num at he ⊢; linarith only [he]

/-- A finite selected-table row pays its exact physical coarse term
using N<=U and t_lower<=t. -/
theorem finite_row_cap (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (hi : i<D) (U : ℚ) (hN : (m:ℝ)*lam≤(U:ℝ))
    (r : Row) (ht : 0<r.tl) (htl : (r.tl:ℝ)≤lam*(2:ℝ)^i)
    (ha : lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ))
    (hac : 0≤r.ac) (l : ℕ → ℕ) (hcap : CapOK D m l) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤(up (r.ac*U/r.tl):ℝ) := by
  have htr : 0<(r.tl:ℝ) := by exact_mod_cast ht
  have hcapR : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (hcap i hi)).trans
      (Nat.div_mul_le_self m (2^i))
  have hL : (l i:ℝ)≤(U:ℝ)/(r.tl:ℝ) := by
    apply (le_div_iff₀ htr).2
    calc
      _≤(l i:ℝ)*(lam*(2:ℝ)^i) :=
        mul_le_mul_of_nonneg_left htl (Nat.cast_nonneg _)
      _=((l i:ℝ)*(2:ℝ)^i)*lam := by ring
      _≤(m:ℝ)*lam := mul_le_mul_of_nonneg_right hcapR hl.le
      _≤_ := hN
  calc
    _≤(r.ac:ℝ)*(l i:ℝ) := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _≤(r.ac:ℝ)*((U:ℝ)/(r.tl:ℝ)) :=
      mul_le_mul_of_nonneg_left hL (by exact_mod_cast hac)
    _=((r.ac*U/r.tl:ℚ):ℝ) := by push_cast; ring
    _≤_ := by exact_mod_cast le_up (r.ac*U/r.tl)

#print axioms lossCoeff_fine
#print axioms actual_fineResidual_payment
#print axioms finite_high_suffix_payment
#print axioms finite_row_cap

end
end Swarm.BBFM7.LiteralCarryResiduals
