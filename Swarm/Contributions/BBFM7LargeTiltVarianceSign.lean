import Swarm.Contributions.BBFM7ActualSignedArc128

/-! In the entire large-tilt regime every binary merge decreases variance.
This is a supported-path assertion, stronger than an averaged bound on
the absolute variance change. It permits a one-sided Gaussian comparison
without paying any positive variance-shift error. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LargeTiltVarianceSign
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

lemma variance_probability (x : ℝ) (hx : 0 ≤ x) :
    variance (probability x) = x/(1+x)^2 := by
  unfold variance probability
  have h : 1+x ≠ 0 := by linarith
  field_simp [h] <;> ring

theorem merge_variance_le (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    4*variance (probability (x^2)) ≤ 2*variance (probability x) := by
  rw [variance_probability _ (sq_nonneg x), variance_probability _ hx]
  have hx2 : x^2 ≤ (1/9:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (add_nonneg hx (by norm_num : 0 ≤ (1:ℝ)/3))]
  have hx3 : x^3 ≤ (1/27:ℝ) := calc
    x^3 = x^2*x := by ring
    _ ≤ (1/9:ℝ)*(1/3) := mul_le_mul hx2 hu hx (by norm_num)
    _ = _ := by norm_num
  have hp : 2*x*(1+x)^2 ≤ (1+x^2)^2 := by
    nlinarith only [hu,hx2,hx3,sq_nonneg (x^2)]
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*x by positivity)
  calc
    4*(x^2/(1+x^2)^2) = (4*x^2)/(1+x^2)^2 := by ring
    _ ≤ (2*x)/(1+x)^2 := (div_le_div_iff₀ (by positivity)
        (by positivity)).2 (by nlinarith only [hh])
    _ = 2*(x/(1+x)^2) := by ring

lemma levelTilt_le_third (i : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hu : z ≤ 1/3) : 0 ≤ levelTilt i z ∧ levelTilt i z ≤ 1/3 := by
  induction i generalizing z with
  | zero => simpa [levelTilt]
  | succ i ih =>
    rw [levelTilt]
    apply ih _ (sq_nonneg z)
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hu), hu]

theorem varShift_nonpos (d : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hu : z ≤ 1/3) : varShift d z l ≤ 0 := by
  unfold varShift
  apply Finset.sum_nonpos
  intro i hi
  obtain ⟨h0,h1⟩ := levelTilt_le_third i z hz hu
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (merge_variance_le _ h0 h1))) (Nat.cast_nonneg _)

theorem actual_variance_le_reference (d m : ℕ) (z : ℝ)
    (l : ℕ → ℕ) (hz : 0 ≤ z) (hu : z ≤ 1/3)
    (hc : CapOK d m l) :
    bitsVariance (actualBits d m z l) ≤ refVariance d m z := by
  rw [actual_variance d m z l hc]
  linarith only [varShift_nonpos d z l hz hu]

/-- Compare to the larger reference variance before charging the phase loss.
In particular there is no absolute variance difference term. -/
theorem one_sided_gaussian (A V delta theta : ℝ) (h : A ≤ V) :
    Real.exp (-(V*theta^2/2)) -
        (delta*theta)^2/2*Real.exp (-(A*theta^2/2)) ≤
      Real.cos (delta*theta)*Real.exp (-(A*theta^2/2)) := by
  have he : Real.exp (-(V*theta^2/2)) ≤ Real.exp (-(A*theta^2/2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg theta)]
  have hc := mul_le_mul_of_nonneg_right
    (Real.one_sub_sq_div_two_le_cos (x := delta*theta))
    (Real.exp_pos (-(A*theta^2/2))).le
  linarith only [he,hc]

end
end Swarm.BBFM7.LargeTiltVarianceSign

#print axioms Swarm.BBFM7.LargeTiltVarianceSign.actual_variance_le_reference
#print axioms Swarm.BBFM7.LargeTiltVarianceSign.one_sided_gaussian
