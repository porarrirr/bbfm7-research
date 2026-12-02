import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.TiltedShoulderCarry

/-- Exact comparison of normalized tilted complex factors at adjacent strides.
The variables a,b are the corresponding unnormalized cosh factors. -/
theorem tilted_double (a b : ℂ) (hb : b ≠ 0) (hd : 2*b^2-1 ≠ 0) :
    (2*a^2-1)/(2*b^2-1) =
      1+(2*b^2/(2*b^2-1))*((a/b)^2-1) := by
  field_simp [hb, hd]
  ring

/-- The first-order cancellation in merging four fine bits into one
double-stride bit. The remaining error is quadratic in A-1, plus
the exact tilt-dependent correction q. -/
theorem fourth_transfer (A q : ℂ) :
    A^2-(1+(2-q)*(A-1)) = (A-1)^2+q*(A-1) := by
  ring

lemma norm_pow_le_one (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖a^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ha

/-- Telescoping powers in the closed complex unit disk. -/
theorem power_difference (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (n : ℕ) : ‖a^n-b^n‖ ≤ (n : ℝ)*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a^(n+1)-b^(n+1) =
        (a^n-b^n)*a+b^n*(a-b) := by
      rw [pow_succ, pow_succ]
      ring
    rw [h]
    calc
      _ ≤ ‖(a^n-b^n)*a‖ + ‖b^n*(a-b)‖ := norm_add_le _ _
      _ = ‖a^n-b^n‖*‖a‖ + ‖b^n‖*‖a-b‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖a^n-b^n‖+‖a-b‖ := by
        apply add_le_add
        · exact mul_le_of_le_one_right (norm_nonneg _) ha
        · exact mul_le_of_le_one_left (norm_nonneg _) (norm_pow_le_one b hb n)
      _ ≤ (↑n.succ : ℝ)*‖a-b‖ := by
        rw [Nat.cast_succ]
        linarith

/-- A single exact binary carry in the fine-kernel approximation. This avoids
complex logarithms, while retaining a fourth-order local merge error.
The two summands account separately for the merge and the floor digit. -/
theorem fine_carry_step (U c d : ℂ) (m M b : ℕ)
    (hm : m=2*M+b) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖U*c^(2*m)-d^(2*M)‖ ≤ ‖U-c^(2*m)‖ +
      (m : ℝ)*‖c^4-d‖ + (b : ℝ)*‖d-1‖ := by
  have hmul : c^(2*m)*c^(2*m)=(c^4)^m := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hfirst : ‖U*c^(2*m)-(c^4)^m‖ ≤ ‖U-c^(2*m)‖ := by
    rw [← hmul, ← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one c hc _)
  have hsecond := power_difference (c^4) d (norm_pow_le_one c hc 4) hd m
  have hthird : ‖d^m-d^(2*M)‖ ≤ (b : ℝ)*‖d-1‖ := by
    have hh : d^m-d^(2*M)=d^(2*M)*(d^b-1) := by
      rw [hm, pow_add]
      ring
    rw [hh, norm_mul]
    calc
      _ ≤ ‖d^b-1‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_pow_le_one d hd _)
      _ ≤ (b : ℝ)*‖d-1‖ := by
        simpa using power_difference d (1 : ℂ) hd (by simp) b
  have ht : U*c^(2*m)-d^(2*M) =
      (U*c^(2*m)-(c^4)^m) + ((c^4)^m-d^m) + (d^m-d^(2*M)) := by ring
  rw [ht]
  calc
    _ ≤ ‖(U*c^(2*m)-(c^4)^m)+((c^4)^m-d^m)‖ + ‖d^m-d^(2*M)‖ :=
      norm_add_le _ _
    _ ≤ (‖U*c^(2*m)-(c^4)^m‖+‖(c^4)^m-d^m‖)+‖d^m-d^(2*M)‖ := by
      have hh := norm_add_le (U*c^(2*m)-(c^4)^m) ((c^4)^m-d^m)
      linarith only [hh]
    _ ≤ _ := add_le_add (add_le_add hfirst hsecond) hthird

/-- Exact normalized Turan curvature on a centered finite grid.
The perturbation from continuous-style derivative curvature is quadratic
in the second-difference ratio. -/
theorem grid_turan (H x y : ℝ) (hH : H ≠ 0) :
    H^2*(1-(1-x/H+y/(2*H^2))*(1+x/H+y/(2*H^2))) =
      x^2-y-y^2/(4*H^2) := by
  field_simp [hH]
  ring

#print axioms tilted_double
#print axioms fourth_transfer
#print axioms fine_carry_step
#print axioms grid_turan

end Swarm.BBFM7.TiltedShoulderCarry
