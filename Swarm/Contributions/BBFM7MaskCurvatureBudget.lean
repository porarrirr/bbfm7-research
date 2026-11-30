import Swarm.Contributions.BBFM7ShortMaskLC
import Mathlib.Tactic

/-! The scalar curvature budget for the selected-bit coupling.
The exact probabilistic/source-block argument is in the accompanying note. -/

namespace Swarm.BBFM7.MaskCurvature

/-- A monotone selected-bit posterior pays for its whole two-step span
from the ordinary normalized curvature of the smoothed sequence. -/
theorem bit_span_budget (x y z : ℝ) (_hx : 0 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (_hz : z ≤ 1) :
    (z-x)*y*(1-y) ≤ z*(1-x)-y*(1-y) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hyz) (sq_nonneg (1-y))
  have h2 := mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg y)
  have h3 := mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hxy)
  nlinarith only [h1,h2,h3]

/-- The ordinary LC of the one-bit-deleted sequence implies monotonicity
of the corresponding selected-bit probabilities, in cross-product form. -/
theorem bit_posterior_mono (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 ≤ c) (hlc : a*c ≤ b^2) :
    a/(a+b) ≤ b/(b+c) := by
  apply (div_le_div_iff₀ (by linarith : 0<a+b) (by linarith : 0<b+c)).mpr
  nlinarith only [hlc]

/-- Combine an absolute curvature charge with a relative rare-event charge;
this is stronger than either separate estimate. -/
theorem combine_charges (c l g R m : ℝ)
    (hc : 0 ≤ c) (_hl : 0 ≤ l) (_hg : 0 ≤ g) (_hR : 0 ≤ R)
    (h1 : c ≤ 2*l*g) (h2 : m*c ≤ 64*l*R) :
    m*c^2 ≤ 128*l^2*g*R := by
  have h3 := mul_le_mul_of_nonneg_right h2 hc
  have h4 := mul_le_mul_of_nonneg_left h1
    (show 0≤64*l*R by positivity)
  calc
    m*c^2 = (m*c)*c := by ring
    _ ≤ (64*l*R)*c := h3
    _ ≤ (64*l*R)*(2*l*g) := h4
    _ = 128*l^2*g*R := by ring

/-- The elementary recurrence used to prevent the genuine geometric
summand from becoming too small at even dyadic transitions. -/
theorem mass_ratio_recurrence (s t : ℝ) (h : s ≤ 1+(7/5:ℝ)*t) :
    s+5/2 ≤ (7/5:ℝ)*(t+5/2) := by linarith

/-- Two-step control pays for the signed adjacent product even if the two
adjacent changes have opposite signs. -/
theorem two_step_pays_mixed (a b c R g : ℝ)
    (h : (c-a)^2 ≤ 2*R^2*g) :
    2*(b-a)*(c-b) ≤ R^2*g := by
  nlinarith only [h,sq_nonneg ((b-a)-(c-b))]

end Swarm.BBFM7.MaskCurvature

#print axioms Swarm.BBFM7.MaskCurvature.bit_span_budget
#print axioms Swarm.BBFM7.MaskCurvature.combine_charges
#print axioms Swarm.BBFM7.MaskCurvature.two_step_pays_mixed
