import BBFM.Binary.Results
import BBFM.Binary.SourceEdge

open Polynomial Finset BinaryResearch
namespace Swarm.BBFM7.SecondEdgePrefix

lemma jump_three (m : ℕ) : (jump m).coeff 3 = 0 := by
  change (BinarySummandCoefficients.product _ (2 * m + 3)).coeff 3 = 0
  rw [BinarySummandCoefficients.truncate _ _ _ (by omega) (by omega),
    BinarySummandCoefficients.product_two_coeff_three]
  norm_num

lemma coeff_three_step (m : ℕ) :
    (numB (2 * m + 2)).coeff 3 =
      (numB (2 * m)).coeff 3 + (numB (2 * m)).coeff 1 +
        ((2 * m + 2).choose 3 : ℤ) * b (m + 1) +
        (2 * m + 2 : ℤ) * (numB (m + 1)).coeff 1 := by
  rw [numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_three,
    comp_square_coeff, numB_coeff_zero] ; ring

lemma choose_three_identity (m : ℕ) :
    3 * ((2 * m + 2).choose 3 : ℤ) =
      (2 * m + 2 : ℤ) * (2 * m + 1) * m := by
  have h2 := Nat.choose_two_right (2 * m + 1)
  rw [show 2 * m + 1 - 1 = 2 * m by omega,
      show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring] at h2
  have h2' : (2 * m + 1).choose 2 = (2 * m + 1) * m := by omega
  have h := Nat.add_one_mul_choose_eq (2 * m + 1) 2
  change (2 * m + 2) * (2 * m + 1).choose 2 = (2 * m + 2).choose 3 * 3 at h
  rw [h2'] at h
  exact_mod_cast (show 3 * (2 * m + 2).choose 3 =
    (2 * m + 2) * (2 * m + 1) * m by simpa [mul_assoc, mul_comm, mul_left_comm] using h.symm)

lemma b_half_sum (t : ℕ) : b t = ∑ j ∈ range (t / 2 + 1), b j := by
  rw [← numB_coeff_zero, numB_even_part t, numB_coeff_zero, b_even_sum]

lemma prefix_bound (t : ℕ) (ht : 0 < t) :
    (t : ℤ) * b t ≤ ∑ j ∈ range t, 2 * ((t : ℤ) - j) * b j := by
  rw [b_half_sum t, mul_sum]
  calc
    _ ≤ ∑ j ∈ range (t / 2 + 1), 2 * ((t : ℤ) - j) * b j := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ t / 2 := by simpa using mem_range.mp hj
      have hh : (2 : ℤ) * j ≤ t := by exact_mod_cast (show 2 * j ≤ t by omega)
      exact mul_le_mul_of_nonneg_right (by linarith) (b_nonneg j)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact range_mono (by omega)
      · intro j hj _
        have hj' : (j : ℤ) ≤ t := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hj))
        exact mul_nonneg (by linarith) (b_nonneg j)

lemma coeff_three_increment_bound (m : ℕ) :
    3 * (numB (2 * m + 2)).coeff 3 ≤
      3 * (numB (2 * m)).coeff 3 + 4 * (m + 1 : ℤ)^3 * b (m + 1) := by
  have hp := prefix_bound (m + 1) (by omega)
  have hb := first_balance (m + 1)
  have hc := choose_three_identity m
  rw [coeff_three_step, coeff_one_moment] 
  have hsum : (∑ j ∈ range (m + 1), 2 * ((m + 1 : ℤ) - j) * b j) =
      2 * (m + 1 : ℤ) * (∑ j ∈ range (m + 1), b j) -
        2 * (∑ j ∈ range (m + 1), (j : ℤ) * b j) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_sum]
    apply congrArg₂ (· - ·)
    · apply sum_congr rfl
      intro j hj
      ring
    · apply sum_congr rfl
      intro j hj
      ring
  push_cast at hp
  rw [hsum] at hp
  push_cast at hp hb
  have hh := congrArg (fun x : ℤ => x * b (m + 1)) hc
  have hb' := congrArg (fun x : ℤ => (6 * (m + 1 : ℤ)) * x) hb
  have hn := mul_nonneg (show (0 : ℤ) ≤ m + 1 by positivity) (b_nonneg (m + 1))
  nlinarith [hp, hh, hb', hn]

lemma third_ratio (m : ℕ) :
    3 * (numB (2 * m)).coeff 3 ≤ 2 * (m : ℤ) * (numB (2 * m)).coeff 2 := by
  induction m with
  | zero => norm_num [numB_zero, coeff_one]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, coeff_two_even_simplified]
    push_cast
    have h := coeff_three_increment_bound m
    have hn := numB_nonneg (2 * m) 2
    nlinarith

lemma triangular (m : ℕ) : 2 * (∑ j ∈ range (m + 1), (j : ℤ)) = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    linarith

lemma weighted_prefix (m : ℕ) :
    2 * (∑ j ∈ range (m + 1), (j : ℤ) * b j) ≤ (m : ℤ) * (m + 1) * b (m + 1) := by
  rw [← triangular]
  simp only [sum_mul, mul_sum]
  -- Both sides are now sums over the same range.
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ m + 1 := Nat.le_of_lt (mem_range.mp hj)
  have h := mul_le_mul_of_nonneg_left (b_mono hj') (show (0 : ℤ) ≤ 2 * (j : ℤ) by positivity)
  simpa [mul_assoc] using h

lemma weighted_ratio (m : ℕ) :
    (2 * (m : ℤ) + 1) * (∑ j ∈ range (m + 1), (j : ℤ) * b j) ≤
      3 * ∑ j ∈ range (m + 1), (j : ℤ)^2 * b j := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ (fun j => (j : ℤ) * b j) (m + 1),
      sum_range_succ (fun j => (j : ℤ)^2 * b j) (m + 1)]
    push_cast
    have h := weighted_prefix m
    nlinarith only [ih, h]

lemma first_ratio (m : ℕ) :
    2 * (m : ℤ) * (numB (2 * m)).coeff 1 ≤ 3 * (numB (2 * m)).coeff 2 := by
  rw [coeff_one_moment, coeff_two_moment]
  have h := weighted_ratio m
  have hn : 0 ≤ ∑ j ∈ range (m + 1), (j : ℤ) * b j :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (b_nonneg j)
  nlinarith

theorem second_edge_even (m : ℕ) :
    (numB (2 * m)).coeff 1 * (numB (2 * m)).coeff 3 ≤
      (numB (2 * m)).coeff 2 ^ 2 := by
  have h1 := first_ratio m
  have h3 := third_ratio m
  have ha := mul_le_mul_of_nonneg_left h3 (numB_nonneg (2 * m) 1)
  have hb := mul_le_mul_of_nonneg_right h1 (numB_nonneg (2 * m) 2)
  nlinarith

theorem second_edge (n : ℕ) :
    (numB n).coeff 1 * (numB n).coeff 3 ≤ (numB n).coeff 2 ^ 2 := by
  rw [numB_even_part n]
  exact second_edge_even (n / 2)

end Swarm.BBFM7.SecondEdgePrefix
