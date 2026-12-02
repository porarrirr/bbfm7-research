import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.ShiftedGaussianMixture

/-- If the true deficit is dominated by a positive random variable, one may
recenter it without assuming a lower bound on its mean. The right side
can be averaged using the mean and variance of the dominating law. -/
theorem shift_square_budget (x y a : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) :
    (x-a)^2 ≤ (y-a)^2+a^2 := by
  by_cases h : x ≤ a
  · have h1 := mul_nonneg hx (show 0 ≤ 2*a-x by linarith)
    nlinarith only [h1, sq_nonneg (y-a)]
  · have h1 := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y-2*a by linarith)
    nlinarith only [h1, sq_nonneg a]

/-- Centered fourth moment and matching Gaussian Taylor remainder combine
to the variance divided by 24, rather than a bound by the success
probability divided by 6. -/
theorem bernoulli_fourth_budget (p : ℝ) :
    (p*(1-p)^4+(1-p)*p^4)/24 + (p*(1-p))^2/8 = p*(1-p)/24 := by
  ring

/-- The exact shifted-Gaussian second derivative factor is bounded below
on the whole nonnegative axis. This is used after Fourier integration,
rather than paying the phase square against a weaker damping envelope. -/
theorem gaussian_factor_lower (x : ℝ) (hx : 0 ≤ x) :
    1-3*x/2 ≤ (1-x)*Real.exp (-x/2) := by
  by_cases h : x ≤ 1
  · have he : 1-x/2 ≤ Real.exp (-x/2) := by
      have ht := Real.add_one_le_exp (-x/2)
      linarith
    have hm := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)
    nlinarith only [hm, sq_nonneg x]
  · have he : Real.exp (-x/2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ x-1 by linarith)
    nlinarith only [hm, hx]

/-- Convert a positive normalized centered second-difference lower bound
into a relative Turan margin, including the endpoints where one neighbor
is zero. The comparison is invariant under positive exponential tilting. -/
theorem centered_gap_margin (u v t : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (h : u+v ≤ 2-t) :
    t/2 ≤ 1-u*v := by
  have ht2 : t ≤ 2 := by linarith
  have h1 := mul_nonneg (show 0 ≤ 2-t-u-v by linarith)
    (show 0 ≤ 2-t+u+v by linarith)
  have h2 := mul_nonneg ht (show 0 ≤ 2-t by linarith)
  nlinarith only [h1, h2, sq_nonneg (u-v)]

#print axioms shift_square_budget
#print axioms bernoulli_fourth_budget
#print axioms gaussian_factor_lower
#print axioms centered_gap_margin

end Swarm.BBFM7.ShiftedGaussianMixture
