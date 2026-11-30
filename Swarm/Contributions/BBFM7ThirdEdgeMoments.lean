import BBFM.Binary.SourceEdge
import BBFM.Binary.CorrectionBounds
import BBFM.Binary.AllUnimodal

open Polynomial Finset BinaryResearch
namespace Swarm.BBFM7.ThirdEdgeMoments

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

noncomputable def A (m k : ℕ) : ℤ := (numB (2 * m)).coeff k

lemma A_nonneg (m k : ℕ) : 0 ≤ A m k := numB_nonneg _ _

lemma half_count (j : ℕ) : b j = b (2 * (j / 2)) := by
  have h := congrArg (fun P : ℤ[X] => P.coeff 0) (numB_even_part j)
  simpa only [numB_coeff_zero] using h

lemma half_mass (j : ℕ) : (∑ i ∈ range (j / 2 + 1), b i) = b j := by
  rw [← b_even_sum, ← half_count j]

lemma half_weight (j : ℕ) (hj : 4 ≤ j) : 2 * b (j / 2) ≤ b j := by
  have h := b_even (j / 2 - 1)
  rw [show 2 * (j / 2 - 1) + 2 = 2 * (j / 2) by omega,
    show j / 2 - 1 + 1 = j / 2 by omega] at h
  have hm : b (j / 2) ≤ b (2 * (j / 2 - 1)) := b_mono (by omega)
  rw [half_count j, h]
  linarith

lemma previous_weight (j : ℕ) (hj : 4 ≤ j) : b j ≤ 2 * b (j - 1) := by
  have h := b_even (j / 2 - 1)
  rw [show 2 * (j / 2 - 1) + 2 = 2 * (j / 2) by omega,
    show j / 2 - 1 + 1 = j / 2 by omega] at h
  have h1 : b (j / 2) ≤ b (j - 1) := b_mono (by omega)
  have h2 : b (2 * (j / 2 - 1)) ≤ b (j - 1) := b_mono (by omega)
  rw [half_count j, h]
  linarith

lemma jump_three (m : ℕ) : (jump m).coeff 3 = 0 := by
  rw [jump_geometric, finsetSum_coeff]
  apply sum_eq_zero
  intro j _
  have hn : 2 * j ≠ 3 := by omega
  simp [coeff_X_pow, Ne.symm hn]

lemma choose_two (j : ℕ) (hj : 1 ≤ j) :
    ((2 * j).choose 2 : ℤ) = (j : ℤ) * (2 * (j : ℤ) - 1) := by
  have h : (2 * j).choose 2 = j * (2 * j - 1) := by
    rw [Nat.choose_two_right]
    rw [show 2 * j * (2 * j - 1) = 2 * (j * (2 * j - 1)) by ring]
    omega
  rw [h, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * j)]
  push_cast
  ring

lemma choose_three (j : ℕ) (hj : 1 ≤ j) :
    3 * ((2 * j).choose 3 : ℤ) =
      4 * (j : ℤ)^3 - 6 * (j : ℤ)^2 + 2 * (j : ℤ) := by
  have hn := Nat.choose_succ_right_eq (2 * j) 2
  have hz : ((2 * j).choose 3 : ℤ) * 3 =
      ((2 * j).choose 2 : ℤ) * ((2 * j - 2 : ℕ) : ℤ) := by exact_mod_cast hn
  rw [choose_two j hj, Nat.cast_sub (by omega : 2 ≤ 2 * j)] at hz
  push_cast at hz
  nlinarith only [hz]

lemma choose_four (j : ℕ) (hj : 2 ≤ j) :
    6 * ((2 * j).choose 4 : ℤ) =
      4 * (j : ℤ)^4 - 12 * (j : ℤ)^3 + 11 * (j : ℤ)^2 - 3 * (j : ℤ) := by
  have hn := Nat.choose_succ_right_eq (2 * j) 3
  have hz : ((2 * j).choose 4 : ℤ) * 4 =
      ((2 * j).choose 3 : ℤ) * ((2 * j - 3 : ℕ) : ℤ) := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 3 ≤ 2 * j)] at hz
  push_cast at hz
  have h := congrArg (fun x : ℤ => x * (2 * (j : ℤ) - 3)) (choose_three j (by omega))
  nlinarith only [hz, h]

lemma A2_step (m : ℕ) :
    A (m + 1) 2 - A m 2 = 2 * ((m : ℤ) + 1)^2 * b (m + 1) := by
  unfold A
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, coeff_two_even_simplified]
  ring

lemma A3_step (m : ℕ) :
    A (m + 1) 3 - A m 3 =
      A m 1 + ((2 * (m + 1)).choose 3 : ℤ) * b (m + 1) +
        (2 * ((m : ℤ) + 1)) * (numB (m + 1)).coeff 1 := by
  unfold A
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_three,
    comp_square_coeff, numB_coeff_zero]
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  ring

lemma A4_step (m : ℕ) :
    A (m + 1) 4 - A m 4 =
      A m 2 + (jump m).coeff 4 * b (2 * m) +
        ((2 * (m + 1)).choose 4 : ℤ) * b (m + 1) +
        ((2 * (m + 1)).choose 2 : ℤ) * (numB (m + 1)).coeff 1 +
        (numB (m + 1)).coeff 2 := by
  unfold A
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_three,
    comp_square_coeff, numB_coeff_zero]
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  ring

lemma coeff_two_bound (j : ℕ) :
    2 * (numB j).coeff 2 ≤ (j : ℤ)^2 * b j := by
  have hs : (∑ i ∈ range (j / 2 + 1), (i : ℤ)^2 * b i) ≤
      ((j / 2 : ℕ) : ℤ)^2 * b j := by
    rw [← half_mass j, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ j / 2 := by have := mem_range.mp hi; omega
    have hi2 : (i : ℤ)^2 ≤ ((j / 2 : ℕ) : ℤ)^2 := by
      have h : (i : ℤ) ≤ ((j / 2 : ℕ) : ℤ) := by exact_mod_cast hi'
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (i : ℤ) + ((j / 2 : ℕ) : ℤ) by positivity)]
    exact mul_le_mul_of_nonneg_right hi2 (b_nonneg i)
  have hr : 2 * ((j / 2 : ℕ) : ℤ) ≤ (j : ℤ) := by omega
  have hsq : 4 * ((j / 2 : ℕ) : ℤ)^2 ≤ (j : ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (j : ℤ) + 2 * ((j / 2 : ℕ) : ℤ) by positivity)]
  rw [numB_even_part j, coeff_two_moment]
  nlinarith only [hs, mul_le_mul_of_nonneg_right hsq (b_nonneg j)]

/-- Twice the cubic increment is controlled by a weighted sum on the previous range. -/
lemma cubic_increment (m : ℕ) :
    3 * (A (m + 1) 3 - A m 3) =
      (4 * ((m : ℤ) + 1)^3 + 2 * ((m : ℤ) + 1)) * b (m + 1) -
      6 * ∑ i ∈ range (m + 1), (((m : ℤ) + 1) - i) * b i := by
  rw [A3_step, A, coeff_one_moment]
  have hbal := first_balance (m + 1)
  push_cast at hbal
  have hbal' := congrArg (fun x : ℤ => 6 * ((m : ℤ) + 1) * x) hbal
  have hc := congrArg (fun x : ℤ => x * b (m + 1)) (choose_three (m + 1) (by omega))
  push_cast at hc
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  nlinarith only [hbal', hc]

def V (j i : ℕ) : ℤ := (i : ℤ)^2 + 2 * ((j : ℤ) - i)

lemma V_nonneg (j i : ℕ) (hi : i ≤ j) : 0 ≤ V j i := by
  unfold V
  have h : (i : ℤ) ≤ j := by exact_mod_cast hi
  nlinarith only [h, sq_nonneg (i : ℤ)]

lemma sumV_formula (j r : ℕ) :
    6 * (∑ i ∈ range r, V j i) =
      (r : ℤ) * ((r : ℤ) - 1) * (2 * (r : ℤ) - 1) +
        12 * (j : ℤ) * r - 6 * (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [sum_range_succ]
    simp only [V, Nat.cast_succ]
    nlinarith only [ih]

lemma sumV_half (j : ℕ) (hj : 6 ≤ j) :
    (j : ℤ)^2 + j ≤ ∑ i ∈ range (j / 2 + 1), V j i := by
  have h := sumV_formula j (j / 2 + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h
  have hr : (3 : ℤ) ≤ ((j / 2 : ℕ) : ℤ) := by omega
  rcases Nat.mod_two_eq_zero_or_one j with he | ho
  · have hjr : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) := by omega
    rw [hjr] at h ⊢
    have hp : 0 ≤ 2 * ((j / 2 : ℕ) : ℤ)^2 - 3 * ((j / 2 : ℕ) : ℤ) + 7 := by
      nlinarith only [mul_nonneg (show 0 ≤ ((j / 2 : ℕ) : ℤ) - 2 by omega)
        (show 0 ≤ 2 * ((j / 2 : ℕ) : ℤ) + 1 by omega)]
    have hmul := mul_nonneg (show 0 ≤ ((j / 2 : ℕ) : ℤ) by positivity) hp
    nlinarith only [h, hmul]
  · have hjr : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) + 1 := by omega
    rw [hjr] at h ⊢
    have hp : 0 ≤ 2 * ((j / 2 : ℕ) : ℤ) - 5 := by omega
    have hmul := mul_nonneg (show 0 ≤ ((j / 2 : ℕ) : ℤ) * (((j / 2 : ℕ) : ℤ) + 1) by positivity) hp
    nlinarith only [h, hmul]

lemma weighted_V_bound (j : ℕ) (hj : 6 ≤ j) :
    6 * (∑ i ∈ range j, V j i * b i) ≤
      (2 * (j : ℤ)^3 + 4 * (j : ℤ)) * b j := by
  have hhalf : (∑ i ∈ range (j / 2 + 1), V j i * b j) ≤
      ∑ i ∈ range (j / 2 + 1), 2 * (V j i * (b j - b i)) := by
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ j / 2 := by have := mem_range.mp hi; omega
    have hb := b_mono hi'
    have hb' := half_weight j (by omega)
    have h : b j ≤ 2 * (b j - b i) := by linarith
    have hh := mul_le_mul_of_nonneg_left h (V_nonneg j i (by omega))
    nlinarith only [hh]
  have hsub : (∑ i ∈ range (j / 2 + 1), 2 * (V j i * (b j - b i))) ≤
      ∑ i ∈ range j, 2 * (V j i * (b j - b i)) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro i hi _
    have hi' := mem_range.mp hi
    exact mul_nonneg (by norm_num) (mul_nonneg (V_nonneg j i (by omega))
      (sub_nonneg.mpr (b_mono (by omega))))
  have hh := hhalf.trans hsub
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul] at hh
  have hf := congrArg (fun x : ℤ => x * b j) (sumV_formula j j)
  have hs := mul_le_mul_of_nonneg_right (sumV_half j hj) (b_nonneg j)
  nlinarith only [hh, hf, hs]

lemma lower_increment (m : ℕ) (hm : 6 ≤ m) :
    ((m : ℤ) + 1) * (A (m + 1) 2 - A m 2) + A m 2 ≤
      2 * (A (m + 1) 3 - A m 3) := by
  have hv := weighted_V_bound (m + 1) (by omega)
  simp only [V, Nat.cast_add, Nat.cast_one, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum] at hv
  have hc := cubic_increment m
  have h2 := A2_step m
  have h2' := congrArg (fun x : ℤ => 3 * ((m : ℤ) + 1) * x) h2
  have ha : A m 2 = 2 * ∑ i ∈ range (m + 1), (i : ℤ)^2 * b i := coeff_two_moment m
  nlinarith only [hv, hc, h2', ha]

def W (j i : ℕ) : ℤ :=
  2 * (j : ℤ)^2 - 2 * (j : ℤ) - 2 - 4 * (i : ℤ)^2 + 2 * (j : ℤ) * i

lemma W_nonneg (j i : ℕ) (hj : 5 ≤ j) (hi : i < j) : 0 ≤ W j i := by
  unfold W
  have h := mul_nonneg (show 0 ≤ (j : ℤ) - 1 - (i : ℤ) by omega)
    (show 0 ≤ 4 * (i : ℤ) + 2 * (j : ℤ) - 4 by omega)
  have h' : 0 ≤ 4 * (j : ℤ) - 6 := by omega
  nlinarith only [h, h']

lemma W_half (j i : ℕ) (hi : i ≤ j / 2) :
    2 * (j : ℤ)^2 - 2 * (j : ℤ) - 2 ≤ W j i := by
  unfold W
  have h := mul_nonneg (show 0 ≤ 2 * (i : ℤ) by positivity)
    (show 0 ≤ (j : ℤ) - 2 * (i : ℤ) by omega)
  nlinarith only [h]

lemma weighted_W_bound (m : ℕ) (hm : 4 ≤ m) :
    (2 * ((m : ℤ) + 1)^2 - ((m : ℤ) + 1)) * b (m + 1) ≤
      ∑ i ∈ range (m + 1), W (m + 1) i * b i := by
  let j := m + 1
  have hj : 5 ≤ j := by dsimp [j]; omega
  have hhalf : (2 * (j : ℤ)^2 - 2 * (j : ℤ) - 2) * b j ≤
      ∑ i ∈ range (j / 2 + 1), W j i * b i := by
    rw [← half_mass j, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ j / 2 := by have := mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_right (W_half j i hi') (b_nonneg i)
  have hs : (∑ i ∈ range (j / 2 + 1), W j i * b i) ≤
      ∑ i ∈ range m, W j i * b i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [j]; omega))
    intro i hi _
    exact mul_nonneg (W_nonneg j i hj (by have := mem_range.mp hi; dsimp [j]; omega)) (b_nonneg i)
  have hlast : (2 * (j : ℤ) - 3) * b j ≤ W j m * b m := by
    have hb : b j ≤ 2 * b m := by
      simpa only [j, Nat.add_sub_cancel] using previous_weight j (by omega)
    have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (j : ℤ) - 3 by omega)
    dsimp [j] at h ⊢
    push_cast at h ⊢
    unfold W
    push_cast
    nlinarith only [h]
  have hh := hhalf.trans hs
  have hbudget := mul_le_mul_of_nonneg_right
    (show 2 * (j : ℤ)^2 - (j : ℤ) ≤ 2 * (j : ℤ)^2 - 5 by omega) (b_nonneg j)
  dsimp [j] at hh hlast hbudget
  push_cast at hh hlast hbudget
  rw [sum_range_succ]
  nlinarith only [hh, hlast, hbudget]

lemma upper_increment (m : ℕ) (hm : 4 ≤ m) :
    2 * (A (m + 1) 4 - A m 4) ≤
      ((m : ℤ) + 1) * (A (m + 1) 3 - A m 3) := by
  let j := m + 1
  have h3 := congrArg (fun x : ℤ => ((m : ℤ) + 1) * x) (cubic_increment m)
  have h4 := A4_step m
  have h2 := coeff_two_bound j
  have hb := first_balance j
  have hchoose2 := choose_two j (by dsimp [j]; omega)
  have hchoose4 := congrArg (fun x : ℤ => x * b j) (choose_four j (by dsimp [j]; omega))
  have hjump := mul_le_mul_of_nonneg_right (jump_coeff_bounded m 4).2 (b_nonneg (2 * m))
  rw [b_even_sum] at hjump
  have ha : A m 2 = 2 * ∑ i ∈ range (m + 1), (i : ℤ)^2 * b i := coeff_two_moment m
  have hw := weighted_W_bound m hm
  simp only [W, Nat.cast_add, Nat.cast_one, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib, mul_assoc, ← mul_sum] at hw
  dsimp [j] at h2 hb hchoose2 hchoose4
  push_cast at h2 hb hchoose2 hchoose4
  rw [hchoose2] at h4
  rw [b_even_sum] at h4
  have hb' := congrArg (fun x : ℤ => 6 * (((m : ℤ) + 1) * (2 * ((m : ℤ) + 1) - 1)) * x) hb
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at h3
  nlinarith only [h3, h4, h2, hchoose4, hb', hjump, ha, hw]

theorem ratios (m : ℕ) (hm : 4 ≤ m) :
    (m : ℤ) * A m 2 ≤ 2 * A m 3 ∧ 2 * A m 4 ≤ (m : ℤ) * A m 3 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hsmall : m ≤ 5
    · interval_cases m
      · unfold A
        rw [show 2 * (3 + 1) = 8 by omega, ← Bases.numerator008]
        simp only [listPoly_coeff]
        decide +kernel
      · unfold A
        rw [show 2 * (4 + 1) = 10 by omega, ← Bases.numerator010]
        simp only [listPoly_coeff]
        decide +kernel
      · unfold A
        rw [show 2 * (5 + 1) = 12 by omega, ← Bases.numerator012]
        simp only [listPoly_coeff]
        decide +kernel
    · have h := ih (by omega)
      have hl := lower_increment m (by omega)
      have hu := upper_increment m (by omega)
      have hp := A_nonneg m 3
      push_cast
      constructor <;> nlinarith only [h.1, h.2, hl, hu, hp]

theorem third_edge_even (m : ℕ) (hm : 3 ≤ m) :
    A m 2 * A m 4 ≤ (A m 3)^2 := by
  by_cases hs : m = 3
  · subst m
    unfold A
    rw [show 2 * 3 = 6 by omega, ← Bases.numerator006]
    simp only [listPoly_coeff]
    decide +kernel
  · have h := ratios m (by omega)
    have h1 := mul_le_mul_of_nonneg_left h.2 (A_nonneg m 2)
    have h2 := mul_le_mul_of_nonneg_right h.1 (A_nonneg m 3)
    nlinarith only [h1, h2]

theorem third_edge (n : ℕ) (hn : 6 ≤ n) :
    (numB n).coeff 2 * (numB n).coeff 4 ≤ ((numB n).coeff 3)^2 := by
  rw [numB_even_part n]
  exact third_edge_even (n / 2) (by omega)

end Swarm.BBFM7.ThirdEdgeMoments
