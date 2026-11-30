import BBFM.Binary.SourceEdge

open Polynomial Finset
open BinaryResearch

namespace Swarm.BBFM7.SecondEdge

lemma jump_coeff_three (m : ℕ) : (jump m).coeff 3 = 0 := by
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
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_coeff_three,
    comp_square_coeff, numB_coeff_zero] <;> ring

lemma three_choose (m : ℕ) :
    3 * ((2 * m + 2).choose 3 : ℤ) =
      (m + 1 : ℤ) * (2 * m + 1) * (2 * m) := by
  have htwo : (2 * m + 2).choose 2 = (m + 1) * (2 * m + 1) := by
    rw [Nat.choose_two_right, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    rw [show (2 * m + 2) * (2 * m + 1) =
      2 * ((m + 1) * (2 * m + 1)) by ring]
    omega
  have hthree := Nat.choose_succ_right_eq (2 * m + 2) 2
  rw [show 2 * m + 2 - 2 = 2 * m by omega, htwo] at hthree
  have hnat : (2 * m + 2).choose 3 * 3 =
      (m + 1) * (2 * m + 1) * (2 * m) := hthree
  have hz : ((2 * m + 2).choose 3 : ℤ) * 3 =
      (m + 1 : ℤ) * (2 * m + 1) * (2 * m) := by
    exact_mod_cast hnat
  linarith

/-- The increment at coefficient 3 is bounded above by a cubic moment. -/
lemma coeff_three_increment_bound (m : ℕ) :
    3 * (numB (2 * m + 2)).coeff 3 ≤
      3 * (numB (2 * m)).coeff 3 +
        (4 * (m + 1 : ℤ)^3 + 2 * (m + 1 : ℤ)) * b (m + 1) := by
  have hsum : 0 ≤ ∑ j ∈ range (2 * m), b j :=
    sum_nonneg fun j _ => b_nonneg j
  have hprev : (numB (2 * m)).coeff 1 ≤ (2 * m + 2 : ℤ) * b (2 * m) := by
    nlinarith only [first_balance_even m, hsum, b_nonneg (2 * m)]
  have hbalance := first_balance (m + 1)
  rw [← b_even_sum] at hbalance
  push_cast at hbalance
  have hs := congrArg (fun x : ℤ => (2 * m + 2 : ℤ) * x) hbalance
  dsimp only at hs
  have hbound : (numB (2 * m)).coeff 1 +
      (2 * m + 2 : ℤ) * (numB (m + 1)).coeff 1 ≤
        2 * (m + 1 : ℤ)^2 * b (m + 1) := by
    nlinarith only [hprev, hs]
  have hc := congrArg (fun x : ℤ => x * b (m + 1)) (three_choose m)
  dsimp only at hc
  rw [coeff_three_even]
  nlinarith only [hbound, hc]

noncomputable def moment (p m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1), (j : ℤ)^p * b j

lemma moment_succ (p m : ℕ) :
    moment p (m + 1) = moment p m + ((m + 1 : ℕ) : ℤ)^p * b (m + 1) := by
  unfold moment
  rw [sum_range_succ]

lemma moment_nonneg (p m : ℕ) : 0 ≤ moment p m := by
  unfold moment
  exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg (by positivity) _) (b_nonneg j)

lemma coeff_three_bound (m : ℕ) :
    3 * (numB (2 * m)).coeff 3 ≤ 4 * moment 3 m + 2 * moment 1 m := by
  induction m with
  | zero => norm_num [numB_zero, moment]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      moment_succ 3 m, moment_succ 1 m]
    push_cast
    simp only [pow_one]
    nlinarith only [ih, coeff_three_increment_bound m]

lemma sum_indices (m : ℕ) :
    2 * (∑ j ∈ range (m + 1), (j : ℤ)) = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith only [ih]

lemma two_first_bound (m : ℕ) :
    2 * moment 1 m ≤ (m : ℤ) * (m + 1) * b m := by
  have hs : moment 1 m ≤ (∑ j ∈ range (m + 1), (j : ℤ)) * b m := by
    unfold moment
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left
      (b_mono (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
  have ht := congrArg (fun x : ℤ => x * b m) (sum_indices m)
  dsimp only at ht
  nlinarith only [hs, ht]

/-- Monotonicity of the partition counts gives a sharper size-biased mean. -/
lemma mean_bound (m : ℕ) :
    (2 * (m : ℤ) + 1) * moment 1 m ≤ 3 * moment 2 m := by
  induction m with
  | zero => norm_num [moment]
  | succ m ih =>
    have hscaled := mul_le_mul_of_nonneg_left (b_mono (Nat.le_succ m))
      (show 0 ≤ (m : ℤ) * (m + 1) by positivity)
    rw [moment_succ 1 m, moment_succ 2 m]
    push_cast
    simp only [pow_one]
    nlinarith only [ih, two_first_bound m, hscaled]

lemma first_le_second (m : ℕ) : moment 1 m ≤ moment 2 m := by
  unfold moment
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (b_nonneg j)
  rw [pow_one]
  by_cases hz : j = 0
  · simp [hz]
  · have hj0 : (0 : ℤ) ≤ j := by positivity
    have hj1 : (1 : ℤ) ≤ j := by omega
    nlinarith only [mul_nonneg hj0 (sub_nonneg.mpr hj1)]

lemma third_le_m_second (m : ℕ) :
    moment 3 m ≤ (m : ℤ) * moment 2 m := by
  unfold moment
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hjm : (j : ℤ) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  have h := mul_le_mul_of_nonneg_right hjm
    (mul_nonneg (sq_nonneg (j : ℤ)) (b_nonneg j))
  nlinarith only [h]

/-- Second internal coefficient inequality for every even source parameter. -/
theorem secondEdgeEven (m : ℕ) :
    (numB (2 * m)).coeff 1 * (numB (2 * m)).coeff 3 ≤
      (numB (2 * m)).coeff 2 ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right (mean_bound m) (moment_nonneg 2 m)
  have h2 := mul_le_mul_of_nonneg_left (third_le_m_second m) (moment_nonneg 1 m)
  have h3 := mul_le_mul_of_nonneg_left (first_le_second m) (moment_nonneg 1 m)
  have hc := mul_le_mul_of_nonneg_left (coeff_three_bound m) (moment_nonneg 1 m)
  rw [show (numB (2 * m)).coeff 1 = 2 * moment 1 m by
        simpa only [moment, pow_one] using coeff_one_moment m,
      show (numB (2 * m)).coeff 2 = 2 * moment 2 m by
        exact coeff_two_moment m]
  nlinarith only [h1, h2, h3, hc]

/-- All parameters, including odd parameters, satisfy the second edge. -/
theorem secondEdge (n : ℕ) :
    (numB n).coeff 1 * (numB n).coeff 3 ≤ (numB n).coeff 2 ^ 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn]
    exact secondEdgeEven _
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, numB_odd]
    exact secondEdgeEven _

end Swarm.BBFM7.SecondEdge
