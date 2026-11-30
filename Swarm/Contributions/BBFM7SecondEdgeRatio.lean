import BBFM.Binary.Results
import BBFM.Binary.PowerConcavity

open Polynomial Finset BinaryResearch
namespace Swarm.BBFM7.SecondEdgeRatio

set_option maxHeartbeats 0

lemma jump_coeff_three_local (m : ℕ) : (jump m).coeff 3 = 0 := by
  change (BinarySummandCoefficients.product _ (2 * m + 3)).coeff 3 = 0
  rw [BinarySummandCoefficients.truncate _ _ _ (by omega) (by omega),
    BinarySummandCoefficients.product_two_coeff_three]
  simp

lemma coeff_three_even (m : ℕ) :
    (numB (2 * m + 2)).coeff 3 =
      (numB (2 * m)).coeff 3 + (numB (2 * m)).coeff 1 +
        ((2 * m + 2).choose 3 : ℤ) * b (m + 1) +
        (2 * m + 2 : ℤ) * (numB (m + 1)).coeff 1 := by
  rw [numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_coeff_three_local,
    comp_square_coeff, numB_coeff_zero]
  ring

lemma twice_sum_indices (m : ℕ) :
    2 * (∑ j ∈ range (m + 1), (j : ℤ)) = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith only [ih]

lemma previous_first_bound (m : ℕ) :
    (numB (2 * m)).coeff 1 ≤ (m : ℤ) * (m + 1) * b (m + 1) := by
  rw [coeff_one_moment]
  have hs : (∑ j ∈ range (m + 1), (j : ℤ) * b j) ≤
      ∑ j ∈ range (m + 1), (j : ℤ) * b (m + 1) := by
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (b_mono (by
      have h := mem_range.mp hj
      omega)) (by positivity)
  rw [← sum_mul] at hs
  calc
    _ ≤ 2 * ((∑ j ∈ range (m + 1), (j : ℤ)) * b (m + 1)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by rw [← mul_assoc, twice_sum_indices]

/-- A lower bound on the second-to-first coefficient ratio. -/
theorem lower_ratio (m : ℕ) :
    (2 * (m : ℤ) + 1) * (numB (2 * m)).coeff 1 ≤
      3 * (numB (2 * m)).coeff 2 := by
  induction m with
  | zero => norm_num [numB_zero, coeff_one]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      coeff_one_even, coeff_two_even_simplified]
    push_cast
    nlinarith only [ih, previous_first_bound m]

lemma choose_three_balance (m : ℕ) :
    3 * ((2 * m + 2).choose 3 : ℤ) + 6 * ((m : ℤ) + 1)^2 =
      4 * ((m : ℤ) + 1)^3 + 2 * ((m : ℤ) + 1) := by
  have htwo : (2 * m + 2).choose 2 = (m + 1) * (2 * m + 1) := by
    rw [Nat.choose_two_right (2 * m + 2),
      show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    rw [show (2 * m + 2) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring]
    omega
  have hthree : (2 * m + 2).choose 3 * 3 =
      (2 * m + 2).choose 2 * (2 * m) := by
    have h := Nat.choose_succ_right_eq (2 * m + 2) 2
    rw [show 2 * m + 2 - 2 = 2 * m by omega] at h
    exact h
  rw [htwo] at hthree
  have hz : ((2 * m + 2).choose 3 : ℤ) * 3 =
      ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) * (2 * (m : ℤ)) := by
    exact_mod_cast hthree
  nlinarith only [hz]

lemma third_increment_bound (m : ℕ) :
    3 * ((numB (2 * m + 2)).coeff 3 - (numB (2 * m)).coeff 3) ≤
      (2 * ((m : ℤ) + 1) + 1) * (2 * ((m : ℤ) + 1)^2 * b (m + 1)) := by
  rw [coeff_three_even]
  have hprev := numB_first_ratio_bound (2 * m)
  rw [numB_coeff_zero, b_even_sum] at hprev
  push_cast at hprev
  have hs : 0 ≤ ∑ j ∈ range (m + 1), b j :=
    sum_nonneg fun j _ => b_nonneg j
  have hp : (numB (2 * m)).coeff 1 ≤
      (2 * ((m : ℤ) + 1)) * ∑ j ∈ range (m + 1), b j := by
    nlinarith only [hprev, hs]
  have hbal := first_balance (m + 1)
  push_cast at hbal
  have hbal' := congrArg (fun x : ℤ => 6 * ((m : ℤ) + 1) * x) hbal
  have hc := congrArg (fun x : ℤ => x * b (m + 1)) (choose_three_balance m)
  have hd := mul_nonneg (show 0 ≤ 2 * (m : ℤ) * ((m : ℤ) + 1) by positivity)
    (b_nonneg (m + 1))
  nlinarith only [hp, hbal', hc, hd]

/-- An upper bound on the third-to-second coefficient ratio. -/
theorem upper_ratio (m : ℕ) :
    3 * (numB (2 * m)).coeff 3 ≤
      (2 * (m : ℤ) + 1) * (numB (2 * m)).coeff 2 := by
  induction m with
  | zero => norm_num [numB_zero, coeff_one]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, coeff_two_even_simplified]
    push_cast
    nlinarith only [ih, third_increment_bound m, numB_nonneg (2 * m) 2]

/-- All even source parameters satisfy the second internal Turan inequality. -/
theorem second_edge_even (m : ℕ) :
    (numB (2 * m)).coeff 1 * (numB (2 * m)).coeff 3 ≤
      ((numB (2 * m)).coeff 2)^2 := by
  have h1 := mul_le_mul_of_nonneg_left (upper_ratio m) (numB_nonneg (2 * m) 1)
  have h2 := mul_le_mul_of_nonneg_right (lower_ratio m) (numB_nonneg (2 * m) 2)
  nlinarith only [h1, h2]

/-- No finite upper cutoff is needed for the second edge. -/
theorem second_edge (n : ℕ) :
    (numB n).coeff 1 * (numB n).coeff 3 ≤ ((numB n).coeff 2)^2 := by
  rw [numB_even_part n]
  exact second_edge_even (n / 2)

end Swarm.BBFM7.SecondEdgeRatio
