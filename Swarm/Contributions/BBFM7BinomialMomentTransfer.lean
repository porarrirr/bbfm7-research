import Swarm.Contributions.BBFM7BinomialMoments
import BBFM.Binary.SourceEdge
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset
namespace Swarm.BBFM7.BinomialMoments

def chooseQ (n k : ℕ) : ℚ := n.choose k

def delta (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => w 0
  | i + 1 => w (i + 1) - w i

lemma delta_nonneg (w : ℕ → ℚ) (hw : Monotone w) (hw0 : 0 ≤ w 0) (i : ℕ) :
    0 ≤ delta w i := by
  cases i with
  | zero => exact hw0
  | succ i => exact sub_nonneg.mpr (hw (Nat.le_succ i))

lemma sum_delta (w : ℕ → ℚ) (m : ℕ) :
    (∑ i ∈ range (m + 1), delta w i) = w m := by
  induction m with
  | zero => simp [delta]
  | succ m ih =>
    rw [sum_range_succ, ih]
    simp only [delta]
    ring

lemma chooseQ_succ (n r : ℕ) :
    chooseQ (n + 1) (r + 1) = chooseQ n (r + 1) + chooseQ n r := by
  unfold chooseQ
  rw [Nat.choose_succ_succ, Nat.cast_add] <;> ring

def binomialMoment (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (m + 1), chooseQ j r * w j

def tailSum (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (m + 1), delta w i * (chooseQ (m + 1) (r + 1) - chooseQ i (r + 1))

/-- Discrete Abel summation with the binomial hockey-stick identity. -/
theorem tailSum_eq_moment (m r : ℕ) (w : ℕ → ℚ) :
    tailSum m r w = binomialMoment m r w := by
  induction m with
  | zero =>
    simp only [tailSum, binomialMoment, Nat.zero_add, sum_range_one, delta]
    rw [chooseQ_succ 0 r]
    ring
  | succ m ih =>
    unfold tailSum binomialMoment at ih ⊢
    rw [Finset.sum_range_succ (fun i => delta w i *
      (chooseQ (m + 1 + 1) (r + 1) - chooseQ i (r + 1))) (m + 1),
      Finset.sum_range_succ (fun j => chooseQ j r * w j) (m + 1)]
    have hchoose := chooseQ_succ (m + 1) r
    have he :
        (∑ i ∈ range (m + 1), delta w i *
          (chooseQ (m + 1 + 1) (r + 1) - chooseQ i (r + 1))) =
        (∑ i ∈ range (m + 1), delta w i *
          (chooseQ (m + 1) (r + 1) - chooseQ i (r + 1))) +
          chooseQ (m + 1) r * (∑ i ∈ range (m + 1), delta w i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hchoose]
      ring
    rw [he, ih, sum_delta, hchoose]
    simp only [delta]
    ring

def normalizedMoment (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  binomialMoment m r w / chooseQ (m + 1) (r + 1)

lemma normalized_eq_tailMixture (m r : ℕ) (w : ℕ → ℚ) (hr : r ≤ m) :
    normalizedMoment m r w =
      tailMixture (m + 1) (range (m + 1)) (delta w) (r + 1) := by
  unfold normalizedMoment
  rw [← tailSum_eq_moment]
  unfold tailSum tailMixture
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  unfold tailRatio chooseQ
  have hne : ((m + 1).choose (r + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : r + 1 ≤ m + 1)))
  field_simp [hne] <;> ring

/-- Normalized binomial moments of any nonnegative monotone weight are
arithmetically concave, a stronger statement than log-concavity. -/
theorem normalizedMoment_concave (m r : ℕ) (w : ℕ → ℚ)
    (hr : r + 2 ≤ m) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    normalizedMoment m r w + normalizedMoment m (r + 2) w ≤
      2 * normalizedMoment m (r + 1) w := by
  rw [normalized_eq_tailMixture m r w (by omega),
    normalized_eq_tailMixture m (r + 2) w (by omega),
    normalized_eq_tailMixture m (r + 1) w (by omega)]
  exact tailMixture_concave (m + 1) (r + 1) (range (m + 1)) (delta w)
    (by omega) (fun i hi => mem_range.mp hi)
    (fun i _ => delta_nonneg w hw hw0 i)

theorem normalizedMoment_logconcave (m r : ℕ) (w : ℕ → ℚ)
    (hr : r + 2 ≤ m) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    normalizedMoment m r w * normalizedMoment m (r + 2) w ≤
      normalizedMoment m (r + 1) w ^ 2 := by
  rw [normalized_eq_tailMixture m r w (by omega),
    normalized_eq_tailMixture m (r + 2) w (by omega),
    normalized_eq_tailMixture m (r + 1) w (by omega)]
  exact tailMixture_logconcave (m + 1) (r + 1) (range (m + 1)) (delta w)
    (by omega) (fun i hi => mem_range.mp hi)
    (fun i _ => delta_nonneg w hw hw0 i)

/-- The actual binary-partition counts satisfy the normalized moment result. -/
theorem normalizedBinaryMoment_logconcave (m r : ℕ) (hr : r + 2 ≤ m) :
    normalizedMoment m r (fun j => (BinaryResearch.b j : ℚ)) *
      normalizedMoment m (r + 2) (fun j => (BinaryResearch.b j : ℚ)) ≤
      normalizedMoment m (r + 1) (fun j => (BinaryResearch.b j : ℚ)) ^ 2 := by
  apply normalizedMoment_logconcave m r _ hr
  · intro i j hij
    change (BinaryResearch.b i : ℚ) ≤ (BinaryResearch.b j : ℚ)
    exact_mod_cast (BinaryResearch.b_mono hij)
  · change (0 : ℚ) ≤ (BinaryResearch.b 0 : ℚ)
    exact_mod_cast (BinaryResearch.b_nonneg 0)

end Swarm.BBFM7.BinomialMoments

#print axioms Swarm.BBFM7.BinomialMoments.normalizedBinaryMoment_logconcave
