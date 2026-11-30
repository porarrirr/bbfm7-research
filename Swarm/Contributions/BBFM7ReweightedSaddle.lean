import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Swarm.BBFM7.ReweightedSaddle

/-- The path constraint improves the bit-count bound from 4m/w to 2m/w. -/
theorem dyadic_bit_count (m parent child : ℕ) (hp : parent ≤ m)
    (hc : 2 * child ≤ parent) :
    2 * child + (m - parent) ≤ m := by
  omega

/-- Exact absolute third moment (with the positive unit stride removed). -/
theorem bernoulli_third_moment (p : ℝ) :
    p * (1-p)^3 + (1-p) * p^3 =
      p*(1-p)*(1-2*p*(1-p)) := by
  ring

/-- The Gaussian fourth-order remainder cancels the negative variance
squared term in the centered Bernoulli fourth moment. -/
theorem bernoulli_fourth_payment (p : ℝ) :
    p * (1-p)^4 + (1-p) * p^4 + 3*(p*(1-p))^2 =
      p*(1-p) := by
  ring

/-- Exponential upper bound used to retain the geometric lag tail
after the extra change of measure. -/
theorem exp_inv_sub (x : ℝ) (hx : x < 1) :
    Real.exp x ≤ (1-x)⁻¹ := by
  have h : 1-x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hm : Real.exp x * (1-x) ≤ 1 := by
    calc
      Real.exp x * (1-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [← one_div]
  exact (le_div_iff₀ (sub_pos.mpr hx)).2 hm

/-- Even after damping is transferred to the path measure, its local
geometric weight is strictly below one. -/
theorem reweight_ratio (v c y : ℝ) (hv : 0 < v) (hv' : v ≤ 1/4)
    (hc : 0 ≤ c) (hc' : c < 2) (hy : y ≤ c*v) :
    (1-2*v)*Real.exp y ≤ (1-2*v)/(1-c*v) ∧
      (1-2*v)/(1-c*v) < 1 := by
  have hpos := mul_pos (sub_pos.mpr hc') hv
  have hcv : c*v < 1 := by nlinarith only [hpos, hv']
  have hden : 0 < 1-c*v := sub_pos.mpr hcv
  have hbase : 0 ≤ 1-2*v := by linarith
  constructor
  · calc
      (1-2*v)*Real.exp y ≤ (1-2*v)*Real.exp (c*v) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hbase
      _ ≤ (1-2*v)*(1-c*v)⁻¹ :=
        mul_le_mul_of_nonneg_left (exp_inv_sub (c*v) hcv) hbase
      _ = (1-2*v)/(1-c*v) := by rw [div_eq_mul_inv]
  · apply (div_lt_iff₀ hden).2
    nlinarith only [hpos]

/-- Uniform low-frequency loss in the geometric tail parameter. -/
theorem reweight_gap (v c : ℝ) (hv : 0 < v) (hv' : v ≤ 1/4)
    (hc : 0 ≤ c) (hc' : c ≤ 6/25) :
    (7/4)*v ≤ 1-(1-2*v)/(1-c*v) := by
  have hpos := mul_pos (show 0 < 2-c by linarith) hv
  have hden : 0 < 1-c*v := by nlinarith only [hpos, hv']
  have he : 1-(1-2*v)/(1-c*v) = (2-c)*v/(1-c*v) := by
    field_simp [ne_of_gt hden]
    <;> ring
  rw [he]
  apply (le_div_iff₀ hden).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc') hv.le,
    mul_nonneg hc (sq_nonneg v), hv.le]

/-- The exact Gaussian phase integral with multiplier s^2 has
this pointwise lower bound, before taking the path expectation. -/
theorem gaussian_phase_payment (x : ℝ) (hx : 0 ≤ x) :
    1-3*x/2 ≤ (1-x)*Real.exp (-x/2) := by
  by_cases h : x ≤ 1
  · have hl : 1-x/2 ≤ Real.exp (-x/2) := by
      linarith [Real.add_one_le_exp (-x/2)]
    have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    nlinarith only [hm, sq_nonneg x]
  · have he : Real.exp (-x/2) ≤ 1 := by
      calc
        Real.exp (-x/2) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hm := mul_le_mul_of_nonpos_left he (show 1-x ≤ 0 by linarith)
    linarith only [hm, hx]

/-- The two Fourier integrals give a relative Turan margin.
The inverse reference variance is t. -/
theorem centered_gap (a b c t : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : (t/8)*b ≤ 2*b-a-c) :
    (t/10)*b^2 ≤ b^2-a*c := by
  have hcap : a+c ≤ (2-t/8)*b := by linarith only [h]
  have hsum : 0 ≤ (2-t/8)*b + (a+c) := by
    linarith only [hcap, add_nonneg ha hc]
  have hsq := mul_nonneg (sub_nonneg.mpr hcap) hsum
  have hsc : (2-t/8)^2 ≤ 4-(2/5)*t := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht'), ht]
  have hm := mul_le_mul_of_nonneg_right hsc (sq_nonneg b)
  nlinarith only [hsq, hm, sq_nonneg (a-c)]

end Swarm.BBFM7.ReweightedSaddle

#print axioms Swarm.BBFM7.ReweightedSaddle.dyadic_bit_count
#print axioms Swarm.BBFM7.ReweightedSaddle.bernoulli_third_moment
#print axioms Swarm.BBFM7.ReweightedSaddle.bernoulli_fourth_payment
#print axioms Swarm.BBFM7.ReweightedSaddle.exp_inv_sub
#print axioms Swarm.BBFM7.ReweightedSaddle.reweight_ratio
#print axioms Swarm.BBFM7.ReweightedSaddle.reweight_gap
#print axioms Swarm.BBFM7.ReweightedSaddle.gaussian_phase_payment
#print axioms Swarm.BBFM7.ReweightedSaddle.centered_gap
