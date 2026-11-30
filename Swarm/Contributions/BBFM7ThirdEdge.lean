import BBFM.Binary.SourceEdge
import BBFM.Binary.CorrectionBounds

open Polynomial Finset
open BinaryResearch

namespace Swarm.BBFM7.ThirdEdge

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

noncomputable def M (p m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1), (j : ℤ)^p * b j

lemma M_nonneg (p m : ℕ) : 0 ≤ M p m := by
  unfold M
  exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg (by positivity) _) (b_nonneg j)

lemma M_succ (p m : ℕ) :
    M p (m + 1) = M p m + ((m + 1 : ℕ) : ℤ)^p * b (m + 1) := by
  unfold M
  rw [sum_range_succ]

lemma choose_two_cast (m : ℕ) :
    ((2 * m + 2).choose 2 : ℤ) = (m + 1 : ℤ) * (2 * m + 1) := by
  have h : (2 * m + 2).choose 2 = (m + 1) * (2 * m + 1) := by
    rw [Nat.choose_two_right, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    rw [show (2 * m + 2) * (2 * m + 1) =
      2 * ((m + 1) * (2 * m + 1)) by ring]
    omega
  exact_mod_cast h

lemma choose_four_scaled (m : ℕ) :
    6 * ((2 * m + 2).choose 4 : ℤ) =
      (m + 1 : ℤ) * (2 * m + 1) * m * (2 * m - 1) := by
  by_cases hm : m = 0
  · subst m
    norm_num
  have hn := Nat.choose_succ_right_eq (2 * m + 2) 3
  have h : ((2 * m + 2).choose 4 : ℤ) * 4 =
      ((2 * m + 2).choose 3 : ℤ) * ((2 * m + 2 - 3 : ℕ) : ℤ) := by
    exact_mod_cast hn
  have he : ((2 * m + 2 - 3 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he] at h
  have h3 := congrArg (fun x : ℤ => x * (2 * (m : ℤ) - 1)) (three_choose m)
  dsimp only at h3
  nlinarith only [h, h3]

lemma coeff_four_even (m : ℕ) :
    (numB (2 * m + 2)).coeff 4 =
      (numB (2 * m)).coeff 4 + (numB (2 * m)).coeff 2 +
        (jump m).coeff 4 * b (2 * m) +
        ((2 * m + 2).choose 4 : ℤ) * b (m + 1) +
        ((2 * m + 2).choose 2 : ℤ) * (numB (m + 1)).coeff 1 +
        (numB (m + 1)).coeff 2 := by
  rw [numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_coeff_three,
    comp_square_coeff, numB_coeff_zero] <;> ring

lemma coeff_two_bound_even (m : ℕ) :
    (numB (2 * m)).coeff 2 ≤ 2 * (m : ℤ)^2 * b (2 * m) := by
  rw [coeff_two_moment, b_even_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  have hjm : (j : ℤ) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  have hj0 : 0 ≤ (j : ℤ) := by positivity
  have hm0 : 0 ≤ (m : ℤ) := by positivity
  have hp : (j : ℤ)^2 ≤ (m : ℤ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hjm) (add_nonneg hm0 hj0)]
  have h := mul_le_mul_of_nonneg_right hp (b_nonneg j)
  nlinarith only [h]

lemma coeff_two_bound (n : ℕ) :
    (numB n).coeff 2 ≤ (n : ℤ)^2 * b n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn]
    have h := coeff_two_bound_even (n / 2)
    push_cast at h ⊢
    have hz := mul_nonneg (sq_nonneg ((n / 2 : ℕ) : ℤ)) (b_nonneg (2 * (n / 2)))
    nlinarith only [h, hz]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, numB_odd, b_odd]
    have h := coeff_two_bound_even (n / 2)
    push_cast at h ⊢
    have hz := mul_nonneg
      (show 0 ≤ 2 * ((n / 2 : ℕ) : ℤ)^2 + 4 * ((n / 2 : ℕ) : ℤ) + 1 by positivity)
      (b_nonneg (2 * (n / 2)))
    nlinarith only [h, hz]

lemma coeff_three_lower_step (m : ℕ) :
    3 * (numB (2 * m + 2)).coeff 3 ≥
      3 * (numB (2 * m)).coeff 3 +
        (4 * (m + 1 : ℤ)^3 - 6 * (m + 1 : ℤ)^2) * b (m + 1) := by
  rw [coeff_three_even]
  have hc := congrArg (fun x : ℤ => x * b (m + 1)) (three_choose m)
  dsimp only at hc
  have ha := numB_nonneg (2 * m) 1
  have hb := mul_nonneg (show 0 ≤ (2 * m + 2 : ℤ) by positivity)
    (numB_nonneg (m + 1) 1)
  have hd := mul_nonneg (show 0 ≤ (2 * (m + 1 : ℤ)) by positivity) (b_nonneg (m + 1))
  nlinarith only [hc, ha, hb, hd]

lemma coeff_three_lower (m : ℕ) :
    3 * (numB (2 * m)).coeff 3 ≥ 4 * M 3 m - 6 * M 2 m := by
  induction m with
  | zero => norm_num [numB_zero, M]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, M_succ 3 m, M_succ 2 m]
    push_cast
    nlinarith only [ih, coeff_three_lower_step m]

lemma coeff_four_upper_step (m : ℕ) :
    6 * (numB (2 * m + 2)).coeff 4 ≤
      6 * (numB (2 * m)).coeff 4 +
        (4 * (m + 1 : ℤ)^4 + 12 * (m + 1 : ℤ)^2) * b (m + 1) := by
  rw [coeff_four_even, choose_two_cast]
  have hprev := coeff_two_bound_even m
  have hj := mul_le_mul_of_nonneg_right (jump_coeff_bounded m 4).2 (b_nonneg (2 * m))
  have hbalance := first_balance (m + 1)
  rw [← b_even_sum] at hbalance
  push_cast at hbalance
  have hb := congrArg (fun x : ℤ => ((m + 1 : ℤ) * (2 * m + 1)) * x) hbalance
  dsimp only at hb
  have hcancel := mul_nonneg (show 0 ≤ 3 * (m : ℤ) by positivity) (b_nonneg (2 * m))
  have hc := congrArg (fun x : ℤ => x * b (m + 1)) (choose_four_scaled m)
  dsimp only at hc
  have htwo := coeff_two_bound (m + 1)
  push_cast at htwo
  have hsmall := mul_nonneg
    (show 0 ≤ (m + 1 : ℤ)^2 + 3 * (m + 1 : ℤ) by positivity) (b_nonneg (m + 1))
  nlinarith only [hprev, hj, hb, hcancel, hc, htwo, hsmall]

lemma coeff_four_upper (m : ℕ) :
    3 * (numB (2 * m)).coeff 4 ≤ 2 * M 4 m + 6 * M 2 m := by
  induction m with
  | zero => norm_num [numB_zero, M]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, M_succ 4 m, M_succ 2 m]
    push_cast
    nlinarith only [ih, coeff_four_upper_step m]

lemma reflect_sum (m : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range (m + 1), f (m - j)) = ∑ j ∈ range (m + 1), f j :=
  sum_range_reflect f (m + 1)

/-- An antisymmetric function with one sign change has nonnegative weighted sum. -/
lemma reflected_nonneg (m : ℕ) (g w : ℕ → ℤ) (hw : Monotone w)
    (href : ∀ j ≤ m, g (m - j) = -g j)
    (hpos : ∀ j ≤ m, m ≤ 2 * j → 0 ≤ g j)
    (hneg : ∀ j ≤ m, 2 * j ≤ m → g j ≤ 0) :
    0 ≤ ∑ j ∈ range (m + 1), g j * w j := by
  have hterm : ∀ j ∈ range (m + 1), 0 ≤ g j * (w j - w (m - j)) := by
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases h : m ≤ 2 * j
    · exact mul_nonneg (hpos j hjm h) (sub_nonneg.mpr (hw (by omega)))
    · exact mul_nonneg_of_nonpos_of_nonpos (hneg j hjm (by omega))
        (sub_nonpos.mpr (hw (by omega)))
  have hs := sum_nonneg hterm
  have hr : (∑ j ∈ range (m + 1), g j * w (m - j)) =
      - ∑ j ∈ range (m + 1), g j * w j := by
    calc
      _ = ∑ j ∈ range (m + 1), g (m - j) * w j := by
        rw [← reflect_sum m (fun j => g (m - j) * w j)]
        apply sum_congr rfl
        intro j hj
        have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [Nat.sub_sub_self hjm]
      _ = _ := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        rw [href j (Nat.le_of_lt_succ (mem_range.mp hj)), neg_mul]
  simp only [mul_sub, sum_sub_distrib] at hs
  rw [hr] at hs
  linarith

lemma weight_mono_one : Monotone (fun j : ℕ => (j : ℤ) * b j) := by
  intro i j hij
  have h : (i : ℤ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul h (b_mono hij) (b_nonneg i) (by positivity)

lemma weight_mono_two : Monotone (fun j : ℕ => (j : ℤ)^2 * b j) := by
  intro i j hij
  have h : (i : ℤ) ≤ j := by exact_mod_cast hij
  have h0 : 0 ≤ (i : ℤ) + j := by positivity
  have hp : (i : ℤ)^2 ≤ (j : ℤ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) h0]
  exact mul_le_mul hp (b_mono hij) (b_nonneg i) (sq_nonneg _)

lemma half_mean (m : ℕ) : (m : ℤ) * M 2 m ≤ 2 * M 3 m := by
  let g : ℕ → ℤ := fun j => 2 * (j : ℤ) - m
  let w : ℕ → ℤ := fun j => (j : ℤ)^2 * b j
  have hr : ∀ j ≤ m, g (m - j) = -g j := by
    intro j hj
    dsimp [g]
    rw [Nat.cast_sub hj]
    ring
  have hp : ∀ j ≤ m, m ≤ 2 * j → 0 ≤ g j := by
    intro j _ hj
    dsimp [g]
    omega
  have hn : ∀ j ≤ m, 2 * j ≤ m → g j ≤ 0 := by
    intro j _ hj
    dsimp [g]
    omega
  have h := reflected_nonneg m g w weight_mono_two hr hp hn
  have he : (∑ j ∈ range (m + 1), g j * w j) =
      2 * M 3 m - (m : ℤ) * M 2 m := by
    unfold M
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    dsimp [g, w]
    ring
  rw [he] at h
  linarith

/-- A reflected weighted sum controls the fourth moment in terms of lower moments. -/
lemma fourth_linear_bound (m : ℕ) :
    2 * M 4 m ≤ 3 * (m : ℤ) * M 3 m - (m : ℤ)^2 * M 2 m := by
  let g : ℕ → ℤ := fun j => (j : ℤ) * ((m : ℤ) - j) * (2 * (j : ℤ) - m)
  let w : ℕ → ℤ := fun j => (j : ℤ) * b j
  have hr : ∀ j ≤ m, g (m - j) = -g j := by
    intro j hj
    dsimp [g]
    rw [Nat.cast_sub hj]
    ring
  have hp : ∀ j ≤ m, m ≤ 2 * j → 0 ≤ g j := by
    intro j hjm hj
    dsimp [g]
    exact mul_nonneg (mul_nonneg (by positivity) (by omega)) (by omega)
  have hn : ∀ j ≤ m, 2 * j ≤ m → g j ≤ 0 := by
    intro j hjm hj
    dsimp [g]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by omega)) (by omega)
  have h := reflected_nonneg m g w weight_mono_one hr hp hn
  have he : (∑ j ∈ range (m + 1), g j * w j) =
      3 * (m : ℤ) * M 3 m - 2 * M 4 m - (m : ℤ)^2 * M 2 m := by
    unfold M
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    dsimp [g, w]
    ring
  rw [he] at h
  linarith

theorem moment_ratio (m : ℕ) : 8 * M 2 m * M 4 m ≤ 9 * M 3 m ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (fourth_linear_bound m) (M_nonneg 2 m)
  nlinarith only [h, sq_nonneg (3 * M 3 m - 2 * (m : ℤ) * M 2 m)]

theorem thirdEdgeEven (m : ℕ) (hm : 48 ≤ m) :
    (numB (2 * m)).coeff 2 * (numB (2 * m)).coeff 4 ≤
      (numB (2 * m)).coeff 3 ^ 2 := by
  have hscale := mul_le_mul_of_nonneg_right (show (48 : ℤ) ≤ m by omega) (M_nonneg 2 m)
  have hm3 : 24 * M 2 m ≤ M 3 m := by
    linarith only [hscale, half_mean m]
  have h3 : 5 * M 3 m ≤ 4 * (numB (2 * m)).coeff 3 := by
    linarith only [hm3, coeff_three_lower m]
  have hsq : 25 * M 3 m ^ 2 ≤ 16 * (numB (2 * m)).coeff 3 ^ 2 := by
    have hsum := add_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 4)
      (numB_nonneg (2 * m) 3)) (mul_nonneg (by norm_num : (0 : ℤ) ≤ 5) (M_nonneg 3 m))
    nlinarith only [mul_nonneg (sub_nonneg.mpr h3) hsum]
  have h8 : 8 * M 2 m ≤ M 3 m := by linarith only [hm3, M_nonneg 2 m]
  have hsmall : 64 * M 2 m ^ 2 ≤ M 3 m ^ 2 := by
    have hsum := add_nonneg (M_nonneg 3 m) (mul_nonneg (by norm_num : (0 : ℤ) ≤ 8) (M_nonneg 2 m))
    nlinarith only [mul_nonneg (sub_nonneg.mpr h8) hsum]
  have h4 := mul_le_mul_of_nonneg_left (coeff_four_upper m) (M_nonneg 2 m)
  rw [show (numB (2 * m)).coeff 2 = 2 * M 2 m by exact coeff_two_moment m]
  nlinarith only [hsq, hsmall, moment_ratio m, h4]

/-- Third internal coefficient inequality at every source parameter n at least 96. -/
theorem thirdEdgeLarge (n : ℕ) (hn : 96 ≤ n) :
    (numB n).coeff 2 * (numB n).coeff 4 ≤ (numB n).coeff 3 ^ 2 := by
  rw [numB_even_part n]
  exact thirdEdgeEven (n / 2) (by omega)

end Swarm.BBFM7.ThirdEdge
