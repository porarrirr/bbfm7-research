import BBFM.Binary.SourceEdge
import Mathlib.Tactic

/-! An unconditional polynomial lower bound for the literal binary-partition
count. This discharges the count absorption premise of the proposed
positive-core proof with margin 1/(2^31*m^2), independently of the analytic
curvature estimates and without a finite table. -/

namespace Swarm.BBFM7.CountAbsorption

open BinaryResearch

def cost : ℕ → ℤ
  | 0 => 1
  | d + 1 => ((d : ℤ) + 1) * 2^d * cost d

private theorem cost_pos (d : ℕ) : 0 < cost d := by
  induction d with
  | zero => norm_num [cost]
  | succ d ih =>
    simp only [cost]
    positivity

private theorem power_step (x : ℤ) (hx : 0 ≤ x) (d : ℕ) :
    (x + 1)^(d + 1) ≤ x^(d + 1) + ((d : ℤ) + 1) * (x + 1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : 0 ≤ x + 1 := by omega
    have hm : x^(d + 1) ≤ (x + 1)^(d + 1) :=
      pow_le_pow_left₀ hx (by omega) _
    calc
      (x + 1)^(d + 1 + 1) = (x + 1)^(d + 1) * (x + 1) := by rw [pow_succ]
      _ ≤ (x^(d + 1) + ((d : ℤ) + 1) * (x + 1)^d) * (x + 1) :=
        mul_le_mul_of_nonneg_right ih hp
      _ = x^(d + 1 + 1) + x^(d + 1) + ((d : ℤ) + 1) * (x + 1)^(d + 1) := by
        simp only [pow_succ]
        ring
      _ ≤ x^(d + 1 + 1) + ((↑(d + 1) : ℤ) + 1) * (x + 1)^(d + 1) := by
        push_cast
        linarith only [hm]

private theorem b_half (m : ℕ) : b m = b (2 * (m / 2)) := by
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · exact congrArg b (show m = 2 * (m / 2) by omega)
  · exact (congrArg b (show m = 2 * (m / 2) + 1 by omega)).trans (b_odd _)

private theorem b_step (m : ℕ) :
    b (2 * (m + 1)) = b (2 * m) + b (2 * ((m + 1) / 2)) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, b_even, b_half (m + 1)]

/-- For all degrees and all rows, the count dominates the polynomial
lower bound with denominator d! * 2^(d*(d-1)/2). The recursive cost avoids
any division or rounding in the statement. -/
theorem polynomial_count_lower (d m : ℕ) :
    ((m : ℤ) + 1)^d ≤ cost d * b (2 * m) := by
  induction d generalizing m with
  | zero =>
    simp only [pow_zero, cost, one_mul]
    rw [← b_zero]
    exact b_mono (Nat.zero_le _)
  | succ d ih =>
    induction m with
    | zero =>
      have hc : 1 ≤ cost (d + 1) := by
        have h := cost_pos (d + 1)
        omega
      simpa [b_zero] using hc
    | succ m hm =>
      let q : ℕ := (m + 1) / 2
      have hq : (m : ℤ) + 2 ≤ 2 * ((q : ℤ) + 1) := by
        exact_mod_cast (show m + 2 ≤ 2 * (q + 1) by dsimp [q]; omega)
      have hpow : ((m : ℤ) + 2)^d ≤ 2^d * ((q : ℤ) + 1)^d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hq _
      have hhalf := ih q
      have hdelta : ((d : ℤ) + 1) * ((m : ℤ) + 2)^d ≤
          cost (d + 1) * b (2 * q) := by
        calc
          _ ≤ ((d : ℤ) + 1) * (2^d * ((q : ℤ) + 1)^d) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (((d : ℤ) + 1) * 2^d) * ((q : ℤ) + 1)^d := by ring
          _ ≤ (((d : ℤ) + 1) * 2^d) * (cost d * b (2 * q)) :=
            mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ = _ := by simp only [cost]; ring
      have hstep : b (2 * (m + 1)) = b (2 * m) + b (2 * q) := b_step m
      change ((m : ℤ) + 1 + 1)^(d + 1) ≤ cost (d + 1) * b (2 * (m + 1))
      rw [hstep, mul_add]
      calc
        _ ≤ ((m : ℤ) + 1)^(d + 1) + ((d : ℤ) + 1) * ((m : ℤ) + 1 + 1)^d :=
          power_step ((m : ℤ) + 1) (by positivity) d
        _ ≤ _ := add_le_add hm (by
          have hcast : (m : ℤ) + 1 + 1 = (m : ℤ) + 2 := by ring
          simpa [hcast] using hdelta)

/-- Exact count budget needed by the current large-row margin candidate.
No previous-row LC/PC or analytic estimate is assumed. -/
theorem count_absorption (m : ℕ) (hm : 8192 ≤ m) :
    2^34 * (m : ℤ)^2 ≤ b (2 * m) := by
  have hmZ : (8192 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have h6 : (8192 : ℤ)^6 ≤ (m : ℤ)^6 :=
    pow_le_pow_left₀ (by norm_num) hmZ _
  have hc : cost 8 ≤ (2 : ℤ)^44 := by norm_num [cost]
  have hp : (m : ℤ)^8 ≤ ((m : ℤ) + 1)^8 :=
    pow_le_pow_left₀ hm0 (by omega) _
  have hb := polynomial_count_lower 8 m
  have hprod : cost 8 * (2^34 * (m : ℤ)^2) ≤ cost 8 * b (2 * m) := by
    calc
      _ ≤ (2 : ℤ)^44 * (2^34 * (m : ℤ)^2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (8192 : ℤ)^6 * (m : ℤ)^2 := by norm_num; ring
      _ ≤ (m : ℤ)^6 * (m : ℤ)^2 :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (m : ℤ)^8 := by ring
      _ ≤ ((m : ℤ) + 1)^8 := hp
      _ ≤ _ := hb
  exact le_of_mul_le_mul_left hprod (cost_pos 8)

end Swarm.BBFM7.CountAbsorption

#print axioms Swarm.BBFM7.CountAbsorption.polynomial_count_lower
#print axioms Swarm.BBFM7.CountAbsorption.count_absorption
