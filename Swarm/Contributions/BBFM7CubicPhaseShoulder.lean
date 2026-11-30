import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.CubicPhaseShoulder

/-- Polynomial identity for the Gaussian-weighted squared cubic phase.
The coefficient 5 is dictated by the fourth and sixth Gaussian moments,
not by an independent triangle inequality for the third cumulant. -/
theorem cubic_phase_square (a b h : ℝ) :
    3*a^2*b^2 - 30*a*b*h + 105*h^2 =
      3*(a*b-5*h)^2 + 30*h^2 := by
  ring

/-- Pointwise quadratic majorizer for the excess squared shift of a
stochastically dominated nonnegative deficit. -/
theorem shift_square_identity (A y f : ℝ) :
    (1-f^2)*(y^2-A^2)+(f*y-A)^2 = (y-f*A)^2 := by
  ring

theorem shift_max_payment (A y f : ℝ) (_hf : 0 ≤ 1-f^2) :
    (1-f^2)*max (A^2) (y^2) ≤
      (1-f^2)*A^2+(y-f*A)^2 := by
  rcases le_total (A^2) (y^2) with h | h
  · rw [max_eq_right h]
    calc
      (1-f^2)*y^2 ≤ (1-f^2)*y^2+(f*y-A)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (1-f^2)*A^2+(y-f*A)^2 := by ring
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Conversion from a relative centered-second-difference bound to a
relative Turan margin. -/
theorem gap_margin (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (h : u+v ≤ 2-t) : t/2 ≤ 1-u*v := by
  have h1 := mul_nonneg (show 0 ≤ 2-t-u-v by linarith)
    (show 0 ≤ 2-t+u+v by linarith)
  have h2 := mul_nonneg ht (show 0 ≤ 2-t by linarith)
  nlinarith only [h1, h2, sq_nonneg (u-v)]

#print axioms cubic_phase_square
#print axioms shift_square_identity
#print axioms shift_max_payment
#print axioms gap_margin

end Swarm.BBFM7.CubicPhaseShoulder
