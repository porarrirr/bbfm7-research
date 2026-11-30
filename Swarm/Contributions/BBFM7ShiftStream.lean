import BBFM.Binary.Results
import BBFM.Binary.Jump
import Mathlib.Tactic

/-!
The shift-only finite bridge in #160, at the original polynomial level.
Recursive levels avoid an explicit valuation-dependent product when
proving the update; its implementation only needs parity and half-index
recursion. This is not yet the rounded checker or its finite certificate.
-/

open Polynomial BinaryResearch

namespace Swarm.BBFM7.ShiftStream

noncomputable def row : ℕ → ℕ → ℤ[X]
  | 0, m => numB (2 * m)
  | r + 1, m => (1 + X) ^ (2 * m) * (row r (m / 2)).comp (X ^ 2)

noncomputable def mask : ℕ → ℕ → ℤ[X]
  | 0, m => jump m
  | r + 1, m =>
    if m % 2 = 0 then (1 + X) ^ 2
    else (1 + X) ^ 2 * (mask r (m / 2)).comp (X ^ 2)

def carry : ℕ → ℕ → Bool
  | 0, _ => true
  | r + 1, m => if m % 2 = 0 then false else carry r (m / 2)

theorem numerator_even_part (n : ℕ) :
    numB n = numB (2 * (n / 2)) := by
  by_cases h : n % 2 = 0
  · exact congrArg numB (by omega)
  · calc
      numB n = numB (2 * (n / 2) + 1) := congrArg numB (by omega)
      _ = numB (2 * (n / 2)) := numB_odd _

theorem row_zero_index (r : ℕ) : row r 0 = 1 := by
  induction r with
  | zero => simp [row, numB_zero]
  | succ r ih => simp [row, ih]

/-- The entire layered update, with the next layer on the *new* row
index. This is the algebraic identity that permits simultaneous
positive shifts and a descending sweep over the layer index. -/
theorem row_step (r m : ℕ) :
    row r (m + 1) =
      mask r m * row r m +
        if carry r m then row (r + 1) (m + 1) else 0 := by
  induction r generalizing m with
  | zero =>
    simp only [row, mask, carry, if_true]
    rw [← numerator_even_part (m + 1)]
    simpa only [Nat.mul_add, Nat.mul_one] using numB_even_recurrence m
  | succ r ih =>
    by_cases he : m % 2 = 0
    · have hd : (m + 1) / 2 = m / 2 := by omega
      simp [row, mask, carry, he, hd, show 2 * (m + 1) = 2 + 2 * m by omega, pow_add, mul_assoc]
    · have hd : (m + 1) / 2 = m / 2 + 1 := by omega
      have hp : 2 * (m + 1) = 2 + 2 * m := by omega
      by_cases hc : carry r (m / 2) = true
      · simp only [row, mask, carry, he, if_neg, hc, if_true, hd]
        rw [ih (m / 2)]
        simp [hc, row, add_comp, mul_comp, hp, pow_add] <;> ring
      · simp only [row, mask, carry, he, if_neg, hc, hd, add_zero]
        rw [ih (m / 2)]
        simp [hc, mul_comp, hp, pow_add] <;> ring

/-- A top layer beyond the original row has already stabilized. -/
theorem row_stable (r m : ℕ) (h : m < 2 ^ r) :
    row (r + 1) m = row r m := by
  induction r generalizing m with
  | zero =>
    have hm : m = 0 := by simpa using h
    subst m
    rw [row_zero_index, row_zero_index]
  | succ r ih =>
    have hh : m / 2 < 2 ^ r := by
      rw [pow_succ] at h
      omega
    change (1 + X) ^ (2 * m) * (row (r + 1) (m / 2)).comp (X ^ 2) =
      (1 + X) ^ (2 * m) * (row r (m / 2)).comp (X ^ 2)
    rw [ih (m / 2) hh]

end Swarm.BBFM7.ShiftStream

#print axioms Swarm.BBFM7.ShiftStream.row_step
#print axioms Swarm.BBFM7.ShiftStream.row_stable
