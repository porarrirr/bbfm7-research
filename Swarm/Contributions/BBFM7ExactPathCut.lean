import BBFM.Binary.Results
import BBFM.Binary.PrefixBudget

/-!
# Exact arbitrary-depth source path cuts

The one-step factorization is the existing argument from PR #105
(BBFM7MarkedPairSource). The new part is the full arbitrary-depth
cut expansion, including the literal remaining prefix and the
positive core with its two unit factors removed. No prior-row
log-concavity or analytic estimate is assumed.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.ExactPathCut

noncomputable section

private lemma tail_two (m a : ℕ) (ha : a ≤ m) :
    tailFactor m a = (1 + X^2)^(m-a) *
      (tailFactor (m/2) (a/2)).comp (X^2) := by
  induction m, ha using Nat.le_induction with
  | base => simp [tailFactor_self]
  | succ m hm ih =>
      rw [tailFactor_top_step m a hm, ih,
        show m+1-a=m-a+1 by omega, pow_succ]
      rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
      · rw [hr, jump_even_index, show (2*r+1)/2=(2*r)/2 by omega]
        ring
      · rw [hr, jump_odd_index, show (2*r+1)/2=r by omega,
          show (2*r+1+1)/2=r+1 by omega,
          tailFactor_top_step r (a/2) (by omega), mul_comp]
        ring

private lemma block_two (m j : ℕ) (hj : j ≤ m) :
    sourceBlock m j =
      (1 + X)^(2*j) * (1 + X^2)^(m-j) *
        (prefixNumerator (m/2) (j/2)).comp (X^2) := by
  rw [sourceBlock, tail_two m j hj, prefixNumerator, mul_comp,
    ← numB_even_part j]
  ring

/-- A cut after d binary levels. Each nested summation selects exactly
one admissible prefix index; the leaf is the remaining coarse polynomial. -/
def expand (leaf : ℕ → ℕ → ℤ[X]) : ℕ → ℕ → ℕ → ℤ[X]
  | 0, m, a => leaf m a
  | d+1, m, a =>
      ∑ j ∈ range (a+1), (1 + X)^(2*j) * (1 + X^2)^(m-j) *
        (expand leaf d (m/2) (j/2)).comp (X^2)

/-- Every cut depth is an exact expansion of the actual source prefix,
not a surrogate product or a probabilistic approximation. -/
theorem expand_prefix (d m a : ℕ) (ha : a ≤ m) :
    expand prefixNumerator d m a = prefixNumerator m a := by
  induction d generalizing m a with
  | zero => rfl
  | succ d ih =>
      rw [expand, prefixNumerator_eq_blocks m a ha]
      apply sum_congr rfl
      intro j hj
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      rw [ih (m/2) (j/2) (by omega), block_two m j hjm]

/-- If the remaining parameter has vanished, the exact coarse suffix is
the constant 1. This permits a fully finite nested path sum. -/
theorem full_prefix (d m a : ℕ) (ha : a ≤ m) (hd : m < 2^d) :
    expand (fun _ _ => 1) d m a = prefixNumerator m a := by
  induction d generalizing m a with
  | zero =>
      have hm : m = 0 := by simp at hd; omega
      have haz : a = 0 := by omega
      subst m
      subst a
      simp [expand, prefixNumerator, tailFactor_self, numB_zero]
  | succ d ih =>
      have hm : m/2 < 2^d := by rw [pow_succ] at hd; omega
      rw [expand, prefixNumerator_eq_blocks m a ha]
      apply sum_congr rfl
      intro j hj
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      rw [ih (m/2) (j/2) (by omega) hm, block_two m j hjm]

theorem full_source (d m : ℕ) (hd : m < 2^d) :
    expand (fun _ _ => 1) d m m = numB (2*m) := by
  rw [full_prefix d m m le_rfl hd, prefixNumerator, tailFactor_self, one_mul]

/-- Omit the top j=0 path and delete exactly two unit factors in each
remaining path. The lower suffix is unchanged. -/
def coreCut (leaf : ℕ → ℕ → ℤ[X]) (d m : ℕ) : ℤ[X] :=
  ∑ j ∈ range m, (1 + X)^(2*j) * (1 + X^2)^(m-(j+1)) *
    (expand leaf d (m/2) ((j+1)/2)).comp (X^2)

theorem source_core_cut (d m : ℕ) :
    numB (2*m) = prefixNumerator m 0 +
      (1 + X)^2 * coreCut prefixNumerator d m := by
  have htail : (∑ j ∈ range m, sourceBlock m (j+1)) =
      (1 + X)^2 * coreCut prefixNumerator d m := by
    rw [coreCut, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
    rw [block_two m (j+1) hjm,
      expand_prefix d (m/2) ((j+1)/2) (by omega),
      show 2*(j+1)=2+2*j by omega, pow_add]
    ring
  rw [numB_unrolled, sum_range_succ', htail]
  simp [sourceBlock, prefixNumerator, numB_zero, add_comm]

theorem full_core_cut (d m : ℕ) (hd : m < 2^(d+1)) :
    numB (2*m) = prefixNumerator m 0 +
      (1 + X)^2 * coreCut (fun _ _ => 1) d m := by
  have hm : m/2 < 2^d := by rw [pow_succ] at hd; omega
  have he : coreCut (fun _ _ => 1) d m = coreCut prefixNumerator d m := by
    unfold coreCut
    apply sum_congr rfl
    intro j hj
    have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
    rw [full_prefix d (m/2) ((j+1)/2) (by omega) hm,
      expand_prefix d (m/2) ((j+1)/2) (by omega)]
  rw [he]
  exact source_core_cut d m

/-- A finite prefix normalizer in the lag coordinates. Restricting the
previous lag restricts only the next prefix index, never the ambient m. -/
def lagRatio (z : ℝ) : ℝ := (1+z^2)/(1+z)^2

def lagWeight : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _ => 1
  | d+1, m, a, z =>
      ∑ j ∈ range (a+1), lagRatio z^(m-j) *
        lagWeight d (m/2) (j/2) (z^2)

def referenceMass : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | d+1, m, z => (1+z)^(2*m)*referenceMass d (m/2) (z^2)

lemma ratio_pos (z : ℝ) (hz : 0 ≤ z) : 0 < lagRatio z := by
  unfold lagRatio
  positivity

lemma lagWeight_pos (d m a : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < lagWeight d m a z := by
  induction d generalizing m a z with
  | zero => norm_num [lagWeight]
  | succ d ih =>
      rw [lagWeight]
      have hp (j : ℕ) :
          0 < lagRatio z^(m-j)*lagWeight d (m/2) (j/2) (z^2) :=
        mul_pos (pow_pos (ratio_pos z hz) _) (ih _ _ _ (sq_nonneg z))
      exact lt_of_lt_of_le (hp 0)
        (Finset.single_le_sum (fun j _ => (hp j).le)
          (mem_range.mpr (by omega : 0 < a+1)))

lemma lagWeight_mono (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    Monotone (fun a => lagWeight d m a z) := by
  intro a b hab
  cases d with
  | zero => simp [lagWeight]
  | succ d =>
      simp only [lagWeight]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega))
        (fun j _ _ => mul_nonneg (pow_nonneg (ratio_pos z hz).le _)
          (lagWeight_pos d (m/2) (j/2) (z^2) (sq_nonneg z)).le)

/-- The exact shifted-tail inequality used in the conditional geometric
domination, for the true finite suffix normalizer. -/
theorem lagWeight_shift (d m a h : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (ha : a+h ≤ m) :
    lagWeight (d+1) m a z ≤ lagRatio z^h * lagWeight (d+1) m (a+h) z := by
  let r := lagRatio z
  let F : ℕ → ℝ := fun j => lagWeight d (m/2) (j/2) (z^2)
  let f : ℕ → ℝ := fun j => r^(m-j)*F j
  have hr : 0 ≤ r := (ratio_pos z hz).le
  have hF : Monotone F := by
    intro i j hij
    exact lagWeight_mono d (m/2) (z^2) (sq_nonneg z) (by omega)
  have hf (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (pow_nonneg hr _) (lagWeight_pos d (m/2) (j/2) (z^2) (sq_nonneg z)).le
  change (∑ j ∈ range (a+1), f j) ≤ r^h * ∑ j ∈ range (a+h+1), f j
  calc
    _ ≤ ∑ j ∈ range (a+1), r^h*f (h+j) := by
      apply sum_le_sum
      intro j hj
      have hja : j ≤ a := by have := mem_range.mp hj; omega
      calc
        f j = r^(m-j)*F j := rfl
        _ ≤ r^(m-j)*F (h+j) :=
          mul_le_mul_of_nonneg_left (hF (by omega)) (pow_nonneg hr _)
        _ = r^h*f (h+j) := by
          change _ = r^h*(r^(m-(h+j))*F (h+j))
          rw [show m-j=h+(m-(h+j)) by omega, pow_add]
          ring
    _ = r^h * ∑ j ∈ range (a+1), f (h+j) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      conv_rhs => rw [show a+h+1=h+(a+1) by omega, Finset.sum_range_add]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => hf j))

/-- The conditional excess tail for any finite suffix, in normalized form.
Here a+h is the original allowed prefix and a the prefix after losing h. -/
theorem conditional_lag_tail (d m a h : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (ha : a+h ≤ m) :
    lagWeight (d+1) m a z / lagWeight (d+1) m (a+h) z ≤ lagRatio z^h := by
  apply (div_le_iff₀ (lagWeight_pos (d+1) m (a+h) z hz)).2
  exact lagWeight_shift d m a h z hz ha

end

#print axioms expand_prefix
#print axioms full_source
#print axioms full_core_cut
#print axioms conditional_lag_tail

end Swarm.BBFM7.ExactPathCut
