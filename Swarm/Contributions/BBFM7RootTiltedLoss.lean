import Swarm.Contributions.BBFM7RootTiltedQuadratic

/-!
Explicit root-weighted centered mean-loss norm on the actual joint law.
The tail cap is deterministic; the stochastic cap follows from the same
conditional law after a root-only change of measure. No fourth moment.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.RootTiltedQuadratic
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments (joint_minkowski_finset joint_cauchy_schwarz joint_nonneg_all)
open RootWeightedTaylor

noncomputable section
set_option maxHeartbeats 2000000

def massCap (z q : ℝ) : ℝ :=
  (1-rho z)/(1-tiltedRatio z q)

theorem rootMass_le (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 1 ≤ q)
    (hr : tiltedRatio z q < 1) : rootMass m z q ≤ massCap z q := by
  have hW := normalizer_pos m m 0 le_rfl z hz.le
  have hm := actual_excess_mgf m m 0 le_rfl z q hz hq
  have he : weighted (tiltedWeight m z q) (fun _ => 1) (m+1) =
      weighted (excessWeight m m 0 z) (fun i => q^i) (m+1) := by
    simp only [weighted, tiltedWeight, mul_one]
  unfold rootMass massCap
  rw [he]
  apply (le_div_iff₀ (sub_pos.mpr hr)).2
  have h : (1-tiltedRatio z q)*weighted (excessWeight m m 0 z)
      (fun i => q^i) (m+1) ≤
      (1-rho z)*weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
    simpa only [tiltedRatio, Nat.sub_self, Nat.sub_zero, Nat.zero_add] using hm
  have hh := (div_le_iff₀ hW).2 h
  rw [mul_div_assoc] at hh
  linarith only [hh]

def lossCoeff (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(SmallTilt.prob (levelTilt i z)-SmallTilt.prob ((levelTilt i z)^2))

def shiftTerm (z : ℝ) (i l : ℕ) : ℝ :=
  if i=0 then lossCoeff z i*(l:ℝ)-1 else lossCoeff z i*(l:ℝ)

/-- Keep the signed root centering; at all other levels take the better
of the propagated second moment and the finite row capacity. -/
def termCap (m : ℕ) (z q : ℝ) (i : ℕ) : ℝ :=
  if i=0 then centerCap (tiltedRatio z q) (lossCoeff z 0)
  else min ((lossCoeff z i / SmallTilt.prob (levelTilt i z))^2 * secondCap z q i)
    ((lossCoeff z i)^2 * (levelRow i m:ℝ)^2)

def phaseNormCap (d m : ℕ) (z q : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), Real.sqrt (massCap z q * termCap m z q i)

theorem tilted_term_bound (i m : ℕ) (z q : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 1 ≤ q) (hr : tiltedRatio z q < 1) :
    tiltedMarginal i m z q (fun l => (shiftTerm z i l)^2) ≤ termCap m z q i := by
  by_cases hi : i=0
  · subst i
    simpa only [tiltedMarginal, shiftTerm, termCap, if_pos rfl] using
      tilted_center_square m z q (lossCoeff z 0) hz hq hr
  · simp only [shiftTerm, termCap, if_neg hi]
    apply le_min
    · let p := SmallTilt.prob (levelTilt i z)
      have hp : 0 < p := SmallTilt.prob_pos _ (AllTiltDisplacement.tilt_all i z hz hz1).1
      have he : (fun l : ℕ => (lossCoeff z i*(l:ℝ))^2) =
          (fun l : ℕ => (lossCoeff z i / p)^2*(p*(l:ℝ))^2) := by
        funext l
        field_simp [hp.ne'] <;> ring
      rw [he, tiltedMarginal_scale i m z q hz.le hq]
      exact mul_le_mul_of_nonneg_left
        (tilted_all_depth_moments i m z q hz hz1 hq hr).2 (sq_nonneg _)
    · have h := tiltedMarginal_mono i m z q hz.le hq
        (fun l => (lossCoeff z i*(l:ℝ))^2)
        (fun _ => (lossCoeff z i)^2*(levelRow i m:ℝ)^2) (by
          intro l hl
          have hl' : (l:ℝ) ≤ (levelRow i m:ℝ) := by exact_mod_cast hl
          have hs : (l:ℝ)^2 ≤ (levelRow i m:ℝ)^2 :=
            pow_le_pow_left₀ (by positivity) hl' 2
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hs (sq_nonneg _))
      rw [tiltedMarginal_const i m z q hz.le hq] at h
      exact h

lemma termCap_nonneg (i m : ℕ) (z q : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 1 ≤ q) (hr : tiltedRatio z q < 1) :
    0 ≤ termCap m z q i := by
  have h := tiltedMarginal_mono i m z q hz.le hq (fun _ => 0)
    (fun l => (shiftTerm z i l)^2) (fun _ _ => sq_nonneg _)
  rw [tiltedMarginal_const i m z q hz.le hq] at h
  exact h.trans (tilted_term_bound i m z q hz hz1 hq hr)

/-- Minkowski after multiplication by sqrt of the actual root weight.
No independence between the terms is required. -/
theorem weighted_minkowski {ι : Type*} (s : Finset ι) (d m : ℕ) (z q : ℝ)
    (hz : 0 ≤ z) (hq : 1 ≤ q) (f : ι → (ℕ → ℕ) → ℝ) :
    Real.sqrt (jointExpect (d+1) m m 0 z (fun l => q^(l 0)*(∑ i ∈ s, f i l)^2)) ≤
      ∑ i ∈ s, Real.sqrt (jointExpect (d+1) m m 0 z (fun l => q^(l 0)*(f i l)^2)) := by
  let g : ι → (ℕ → ℕ) → ℝ := fun i l => Real.sqrt (q^(l 0))*f i l
  have hq0 : 0 ≤ q := by linarith
  have hs : (fun l => (∑ i ∈ s, g i l)^2) =
      (fun l => q^(l 0)*(∑ i ∈ s, f i l)^2) := by
    funext l
    dsimp only [g]
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (pow_nonneg hq0 _)]
  have h := joint_minkowski_finset s (d+1) m m 0 le_rfl z hz g
  rw [hs] at h
  calc
    _ ≤ ∑ i ∈ s, Real.sqrt (jointExpect (d+1) m m 0 z (fun l => (g i l)^2)) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : (fun l => (g i l)^2) = (fun l => q^(l 0)*(f i l)^2) := by
        funext l
        dsimp only [g]
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hq0 _)]
      rw [he]

lemma weighted_term_norm (d i m : ℕ) (hi : i < d+1) (z q : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 1 ≤ q) (hr : tiltedRatio z q < 1) :
    Real.sqrt (jointExpect (d+1) m m 0 z
      (fun l => q^(l 0)*(shiftTerm z i (l i))^2)) ≤
      Real.sqrt (massCap z q * termCap m z q i) := by
  rw [actual_weighted_marginal d i m hi z q hz.le hq (fun j => (shiftTerm z i j)^2)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ rootMass m z q * termCap m z q i := mul_le_mul_of_nonneg_left
      (tilted_term_bound i m z q hz hz1 hq hr) (rootMass_pos m z q hz.le hq).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (rootMass_le m z q hz hq hr)
      (termCap_nonneg i m z q hz hz1 hq hr)

lemma shift_sum_eq (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    (∑ i ∈ range (d+1), shiftTerm z i (l i)) = meanLoss (d+1) z l-1 := by
  have he : ∀ i : ℕ, shiftTerm z i (l i) =
      lossCoeff z i*(l i:ℝ)-(if i=0 then 1 else 0) := by
    intro i
    by_cases hi : i=0 <;> simp [shiftTerm, hi]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  have h0 : (∑ i ∈ range (d+1), if i=0 then (1:ℝ) else 0)=1 := by simp
  rw [h0]
  rfl

/-- The actual joint quadratic phase deficit at the shift-one saddle,
with explicit scalar right side, for arbitrary depth and finite row. -/
theorem actual_weighted_shift_one (d m : ℕ) (z q : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 1 ≤ q) (hr : tiltedRatio z q < 1) :
    Real.sqrt (jointExpect (d+1) m m 0 z
      (fun l => q^(l 0)*(meanLoss (d+1) z l-1)^2)) ≤ phaseNormCap d m z q := by
  have h := weighted_minkowski (range (d+1)) d m z q hz.le hq
    (fun i l => shiftTerm z i (l i))
  simp_rw [shift_sum_eq] at h
  exact h.trans (Finset.sum_le_sum (fun i hi =>
    weighted_term_norm d i m (Finset.mem_range.mp hi) z q hz hz1 hq hr))

/-- Specialization to the actual angular weight. All hypotheses are
ordinary parameter-domain bounds, not unknown analytic moment estimates. -/
theorem actual_angular_shift_one (d m : ℕ) (z theta : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) :
    Real.sqrt (jointExpect (d+1) m m 0 z
      (fun l => rootWeight z theta l*(meanLoss (d+1) z l-1)^2)) ≤
      phaseNormCap d m z (Real.exp (2*rootCost z theta)) := by
  have h := angular_ratio z theta hz ht0 ht1
  have hv : 0 < variance (probability z) := by
    rw [logistic_variance z hz.le]
    positivity
  have hr : tiltedRatio z (Real.exp (2*rootCost z theta)) < 1 := by
    linarith only [h.2,hv]
  have he : (fun l : ℕ → ℕ => rootWeight z theta l*(meanLoss (d+1) z l-1)^2) =
      (fun l : ℕ → ℕ => (Real.exp (2*rootCost z theta))^(l 0)*
        (meanLoss (d+1) z l-1)^2) := by
    funext l
    unfold rootWeight
    rw [AggregateLoss.exp_nat_mul]
  rw [he]
  exact actual_weighted_shift_one d m z _ hz hz1 h.1 hr

#print axioms rootMass_le
#print axioms actual_weighted_shift_one
#print axioms actual_angular_shift_one

end
end Swarm.BBFM7.RootTiltedQuadratic
