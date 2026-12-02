import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.RecurrenceEnvelopeLinearTuran

/-- The exact common multiplier bound, before Fourier inversion.
This eliminates a separate first derivative error term. -/
theorem multiplier_sq (A B a : ℝ) (hB : B^2 ≤ A) :
    (A-a^2)^2 + (2*a*B)^2 ≤ (A+a^2)^2 := by
  calc
    (A-a^2)^2 + (2*a*B)^2 =
        (A+a^2)^2 + 4*a^2*(B^2-A) := by ring
    _ ≤ (A+a^2)^2 := by
      have h : 0 ≤ 4*a^2 := by positivity
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hB))

/-- The linear test can be paid for a whole Bernstein mixture with a
single common score. It does not require a bound on score variance. -/
theorem linear_curvature (a x y : ℝ) :
    2*a*x-a^2-y ≤ x^2-y := by
  nlinarith only [sq_nonneg (x-a)]

/-- The exact discrete-grid correction is small at the certified row
threshold. This is only the closing algebra; the source-specific
analytic and finite certificates are not formalized in this module. -/
theorem grid_margin (a x y H : ℝ)
    (hH : 262144 ≤ H)
    (hlin : (13/10 : ℝ) ≤ 2*a*x-a^2-y)
    (hy : y^2 ≤ 10000) :
    1 < x^2-y-y^2/(4*H^2) := by
  have hpos : 0 < H := by linarith
  have hp : 0 < 4*H^2 := by positivity
  have hc : (13/10 : ℝ) ≤ x^2-y :=
    hlin.trans (linear_curvature a x y)
  have hH2 : (10000 : ℝ) < (3/10)*(4*H^2) := by
    nlinarith [sq_nonneg (H-262144)]
  have hsmall : y^2/(4*H^2) < (3/10 : ℝ) :=
    (div_lt_iff₀ hp).2 (lt_of_le_of_lt hy hH2)
  linarith

#print axioms multiplier_sq
#print axioms linear_curvature
#print axioms grid_margin

end Swarm.BBFM7.RecurrenceEnvelopeLinearTuran
