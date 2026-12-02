import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset
namespace Swarm.BBFM7.BinomialMoments

/-- A ratio of two binomial coefficients, interpreted in the rationals. -/
def tailRatio (M i k : ℕ) : ℚ :=
  (i.choose k : ℚ) / (M.choose k : ℚ)

lemma ratio_nonneg (M i k : ℕ) : 0 ≤ tailRatio M i k := by
  unfold tailRatio
  positivity

lemma ratio_zero (M i k : ℕ) (h : i < k) : tailRatio M i k = 0 := by
  simp [tailRatio, Nat.choose_eq_zero_of_lt h]

lemma choose_step_cast (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
      (n.choose k : ℚ) * ((n : ℚ) - k) := by
  have h := Nat.choose_succ_right_eq n k
  have h' : ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) =
      ((n.choose k * (n - k) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hk] at h'
  exact h'

lemma ratio_step (M i k : ℕ) (hk : k < M) (hi : k ≤ i) :
    ((M : ℚ) - k) * tailRatio M i (k + 1) =
      ((i : ℚ) - k) * tailRatio M i k := by
  have hM0 : (M.choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : k ≤ M)))
  have hM1 : (M.choose (k + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : k + 1 ≤ M)))
  have hM := choose_step_cast M k (by omega)
  have hI := choose_step_cast i k hi
  unfold tailRatio
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_eq_div_iff hM1 hM0).2
  calc
    _ = (i.choose (k + 1) : ℚ) * ((M.choose k : ℚ) * ((M : ℚ) - k)) := by ring
    _ = (i.choose (k + 1) : ℚ) * ((M.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) := by rw [← hM]
    _ = ((i.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * (M.choose (k + 1) : ℚ) := by ring
    _ = _ := by rw [hI]; ring

/-- Convexity of a tail ratio follows directly from its two adjacent recurrences. -/
lemma ratio_convex_algebra (u v a b c : ℚ)
    (hu : 1 < u) (hvu : v + 1 ≤ u) (ha : 0 ≤ a)
    (h1 : u * b = v * a) (h2 : (u - 1) * c = (v - 1) * b) :
    2 * b ≤ a + c := by
  have he : u * (u - 1) * (a + c - 2 * b) =
      a * (u - v) * (u - v - 1) := by
    calc
      _ = u * (u - 1) * a + u * ((u - 1) * c) - 2 * (u - 1) * (u * b) := by ring
      _ = u * (u - 1) * a + u * ((v - 1) * b) - 2 * (u - 1) * (v * a) := by rw [h1, h2]
      _ = u * (u - 1) * a + (v - 1) * (u * b) - 2 * (u - 1) * (v * a) := by ring
      _ = _ := by rw [h1]; ring
  have hp : 0 < u * (u - 1) := mul_pos (by linarith) (by linarith)
  have hn : 0 ≤ a * (u - v) * (u - v - 1) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  by_contra! h
  have hneg : u * (u - 1) * (a + c - 2 * b) < 0 :=
    mul_neg_of_pos_of_neg hp (by linarith)
  linarith only [he, hn, hneg]

/-- Choosing successive items from a smaller set gives a convex probability sequence. -/
theorem tailRatio_convex (M i k : ℕ) (hi : i < M) (hk : k + 2 ≤ M) :
    2 * tailRatio M i (k + 1) ≤ tailRatio M i k + tailRatio M i (k + 2) := by
  by_cases hik : k + 1 ≤ i
  · have hM : (k : ℚ) + 2 ≤ M := by exact_mod_cast hk
    have hI : (i : ℚ) + 1 ≤ M := by exact_mod_cast (show i + 1 ≤ M by omega)
    have h1 := ratio_step M i k (by omega) (by omega)
    have h2 := ratio_step M i (k + 1) (by omega) hik
    have h2' : ((M : ℚ) - k - 1) * tailRatio M i (k + 2) =
        ((i : ℚ) - k - 1) * tailRatio M i (k + 1) := by
      convert h2 using 1 <;> push_cast <;> ring
    exact ratio_convex_algebra ((M : ℚ) - k) ((i : ℚ) - k) _ _ _
      (by linarith) (by linarith) (ratio_nonneg M i k) h1 h2'
  · rw [ratio_zero M i (k + 1) (by omega), ratio_zero M i (k + 2) (by omega)]
    linarith [ratio_nonneg M i k]

lemma ratio_le_one (M i k : ℕ) (hi : i ≤ M) (hk : k ≤ M) :
    tailRatio M i k ≤ 1 := by
  induction k with
  | zero => simp [tailRatio]
  | succ k ih =>
    by_cases hik : k + 1 ≤ i
    · have hM : (k : ℚ) < M := by exact_mod_cast (show k < M by omega)
      have hI : (k : ℚ) ≤ i := by exact_mod_cast (show k ≤ i by omega)
      have hIM : (i : ℚ) ≤ M := by exact_mod_cast hi
      have hs := ratio_step M i k (by omega) (by omega)
      have hb := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ (i : ℚ) - k by linarith)
      by_contra! h
      have hp := mul_lt_mul_of_pos_left h (show 0 < (M : ℚ) - k by linarith)
      linarith only [hs, hb, hp, hIM]
    · rw [ratio_zero M i (k + 1) (by omega)]
      norm_num

/-- Positive mixtures of the complementary tail ratios. -/
def tailMixture (M : ℕ) (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ s, w i * (1 - tailRatio M i k)

theorem tailMixture_concave (M k : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hk : k + 2 ≤ M) (hi : ∀ i ∈ s, i < M) (hw : ∀ i ∈ s, 0 ≤ w i) :
    tailMixture M s w k + tailMixture M s w (k + 2) ≤
      2 * tailMixture M s w (k + 1) := by
  unfold tailMixture
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i his
  have h := tailRatio_convex M i k (hi i his) hk
  have hh : (1 - tailRatio M i k) + (1 - tailRatio M i (k + 2)) ≤
      2 * (1 - tailRatio M i (k + 1)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hh (hw i his)
  linarith only [hmul]

lemma tailMixture_nonneg (M k : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hk : k ≤ M) (hi : ∀ i ∈ s, i < M) (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ tailMixture M s w k := by
  unfold tailMixture
  apply Finset.sum_nonneg
  intro i his
  exact mul_nonneg (hw i his) (sub_nonneg.mpr (ratio_le_one M i k (by have := hi i his; omega) hk))

/-- Arithmetic concavity and nonnegative endpoints imply the Turan inequality. -/
lemma concave_lc (a b c : ℚ) (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a + c ≤ 2 * b) :
    a * c ≤ b ^ 2 := by
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * b + (a + c) by linarith)
  nlinarith only [hh, sq_nonneg (a - c)]

theorem tailMixture_logconcave (M k : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hk : k + 2 ≤ M) (hi : ∀ i ∈ s, i < M) (hw : ∀ i ∈ s, 0 ≤ w i) :
    tailMixture M s w k * tailMixture M s w (k + 2) ≤
      (tailMixture M s w (k + 1)) ^ 2 := by
  exact concave_lc _ _ _
    (tailMixture_nonneg M k s w (by omega) hi hw)
    (tailMixture_nonneg M (k + 2) s w hk hi hw)
    (tailMixture_concave M k s w hk hi hw)

end Swarm.BBFM7.BinomialMoments

#print axioms Swarm.BBFM7.BinomialMoments.tailMixture_logconcave
