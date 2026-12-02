import BBFM.Binary.PrefixBudget
import BBFM.Binary.Positivity

open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7.PositiveCore

noncomputable section

def CoeffLE (P Q : ℤ[X]) : Prop := ∀ k : ℕ, P.coeff k ≤ Q.coeff k
def NN (P : ℤ[X]) : Prop := ∀ k : ℕ, 0 ≤ P.coeff k

lemma nn_one : NN (1 : ℤ[X]) := by
  intro k
  simp only [coeff_one]
  split_ifs <;> norm_num

lemma nn_bin (d : ℕ) : NN ((1 + X : ℤ[X]) ^ d) :=
  binomial_coeff_nonneg d

lemma nn_sparse (d : ℕ) : NN (1 + X ^ d : ℤ[X]) := by
  intro k
  simp only [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> norm_num

lemma coeffLE_mul {P Q R S : ℤ[X]} (hp : CoeffLE P Q)
    (hr : CoeffLE R S) (hnP : NN P) (hnR : NN R) :
    CoeffLE (P * R) (Q * S) := by
  intro k
  rw [coeff_mul, coeff_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul (hp _) (hr _) (hnR _) ((hnP _).trans (hp _))

lemma coeffLE_pow {P Q : ℤ[X]} (h : CoeffLE P Q) (hn : NN P) (r : ℕ) :
    CoeffLE (P ^ r) (Q ^ r) := by
  induction r with
  | zero => intro k; simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact coeffLE_mul ih h (nonneg_coeff_pow P hn r) hn

lemma nn_prod (s : Finset ℕ) (F : ℕ → ℤ[X])
    (h : ∀ i ∈ s, NN (F i)) : NN (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nn_one
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact nonneg_coeff_mul _ _ (h _ (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

lemma coeffLE_prod (s : Finset ℕ) (F G : ℕ → ℤ[X])
    (hn : ∀ i ∈ s, NN (F i))
    (h : ∀ i ∈ s, CoeffLE (F i) (G i)) :
    CoeffLE (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact coeffLE_mul (h _ (mem_insert_self _ _))
      (ih (fun i hi => hn i (mem_insert_of_mem hi))
        (fun i hi => h i (mem_insert_of_mem hi)))
      (hn _ (mem_insert_self _ _))
      (nn_prod s F (fun i hi => hn i (mem_insert_of_mem hi)))

lemma sparse_le_units (d : ℕ) (hd : 0 < d) :
    CoeffLE (1 + X ^ d : ℤ[X]) ((1 + X) ^ d) := by
  intro k
  by_cases hk : k = 0
  · subst k
    have hd0 : (0 : ℕ) ≠ d := by omega
    simp [coeff_add, coeff_one, coeff_X_pow, coeff_one_add_X_pow, hd0]
  · by_cases he : k = d
    · subst k
      have hd0 : (d : ℕ) ≠ 0 := by omega
      simp [coeff_add, coeff_one, coeff_X_pow, coeff_one_add_X_pow, hd0]
    · have hl : (1 + X ^ d : ℤ[X]).coeff k = 0 := by
        simp [coeff_add, coeff_one, coeff_X_pow, hk, he]
      rw [hl]
      exact binomial_coeff_nonneg d k

lemma prod_unit_powers (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ j ∈ s, (1 + X : ℤ[X]) ^ f j) =
      (1 + X) ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, pow_add]

/-- The all-ones partition's polynomial: every high capacity slot is free. -/
def zeroBlock (n : ℕ) : ℤ[X] :=
  ∏ j ∈ range n, (1 + X ^ (2 ^ (j + 1))) ^ (n / 2 ^ (j + 1))

def removed (n : ℕ) (p : Part n) : ℤ[X] :=
  ∏ j ∈ range n, (1 + X ^ (2 ^ (j + 1))) ^ p.val.parts.count (2 ^ (j + 1))

def retained (n : ℕ) (p : Part n) : ℤ[X] :=
  ∏ j ∈ range n, (1 + X ^ (2 ^ (j + 1))) ^
    (n / 2 ^ (j + 1) - p.val.parts.count (2 ^ (j + 1)))

lemma zeroBlock_nn (n : ℕ) : NN (zeroBlock n) := by
  unfold zeroBlock
  exact nn_prod _ _ (fun j _ => nonneg_coeff_pow _ (nn_sparse _) _)

lemma removed_nn (n : ℕ) (p : Part n) : NN (removed n p) := by
  unfold removed
  exact nn_prod _ _ (fun j _ => nonneg_coeff_pow _ (nn_sparse _) _)

lemma retained_nn (n : ℕ) (p : Part n) : NN (retained n p) := by
  unfold retained
  exact nn_prod _ _ (fun j _ => nonneg_coeff_pow _ (nn_sparse _) _)

lemma capacity_split (n : ℕ) (p : Part n) :
    zeroBlock n = removed n p * retained n p := by
  unfold zeroBlock removed retained
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← pow_add]
  have h := multiplicity_bound n p.val (j + 1)
  congr 1
  omega

lemma summand_split (n : ℕ) (p : Part n) :
    hBPartition n p.val =
      (1 + X) ^ (n - p.val.parts.count 1) * retained n p := by
  unfold hBPartition retained
  rw [prod_range_succ']
  simp only [pow_zero, Nat.div_one, pow_one]
  ring

lemma removed_weight (n : ℕ) (p : Part n) :
    (∑ j ∈ range n, 2 ^ (j + 1) * p.val.parts.count (2 ^ (j + 1))) =
      n - p.val.parts.count 1 := by
  have h := binary_weight_sum n p
  rw [sum_range_succ'] at h
  simp only [pow_zero, mul_one] at h
  have he :
      (∑ j ∈ range n, 2 ^ (j + 1) * p.val.parts.count (2 ^ (j + 1))) =
      ∑ j ∈ range n, p.val.parts.count (2 ^ (j + 1)) * 2 ^ (j + 1) := by
    apply sum_congr rfl
    intro j hj
    exact Nat.mul_comm _ _
  rw [he]
  omega

lemma removed_le_units (n : ℕ) (p : Part n) :
    CoeffLE (removed n p) ((1 + X) ^ (n - p.val.parts.count 1)) := by
  have h :
      CoeffLE (removed n p)
        (∏ j ∈ range n, ((1 + X : ℤ[X]) ^ (2 ^ (j + 1))) ^
          p.val.parts.count (2 ^ (j + 1))) := by
    unfold removed
    apply coeffLE_prod
    · intro j hj
      exact nonneg_coeff_pow _ (nn_sparse _) _
    · intro j hj
      exact coeffLE_pow (sparse_le_units _ (by positivity)) (nn_sparse _) _
  simp_rw [← pow_mul] at h
  rw [prod_unit_powers, removed_weight] at h
  exact h

/-- Each true partition summand dominates the entire all-ones summand,
coefficientwise, not merely in total mass. -/
theorem zeroBlock_le_summand (n : ℕ) (p : Part n) :
    CoeffLE (zeroBlock n) (hBPartition n p.val) := by
  rw [capacity_split n p, summand_split n p]
  exact coeffLE_mul (removed_le_units n p) (fun k => le_rfl)
    (removed_nn n p) (retained_nn n p)

/-- Uniform pointwise suppression by the actual binary-partition count. -/
theorem count_dominates_zeroBlock (n k : ℕ) :
    b n * (zeroBlock n).coeff k ≤ (numB n).coeff k := by
  rw [numerator_eq_sum, finsetSum_coeff]
  calc
    _ = ∑ p : Part n, (zeroBlock n).coeff k := by
      simp [b]
    _ ≤ _ := sum_le_sum (fun p _ => zeroBlock_le_summand n p k)

lemma zeroBlock_allOnes (n : ℕ) :
    zeroBlock n = hBPartition n (allOnes n).val := by
  rw [summand_split]
  have h1 : (allOnes n).val.parts.count 1 = n := by simp [allOnes]
  rw [h1, Nat.sub_self, pow_zero, one_mul]
  unfold zeroBlock retained
  apply prod_congr rfl
  intro j hj
  have hn : (2 : ℕ) ^ (j + 1) ≠ 1 :=
    ne_of_gt (Nat.one_lt_pow (by omega) (by omega))
  have hz : (allOnes n).val.parts.count (2 ^ (j + 1)) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hm
    have he := (Multiset.mem_replicate.mp hm).2
    exact hn he
  rw [hz, Nat.sub_zero]

lemma append_allOnes (n : ℕ) : appendOne (allOnes n) = allOnes (n + 1) := by
  apply Subtype.ext
  apply Nat.Partition.ext
  simp [appendOne, allOnes, Multiset.replicate_succ]

lemma zeroBlock_step (m : ℕ) :
    zeroBlock (2 * m + 2) = jump m * zeroBlock (2 * m) := by
  rw [zeroBlock_allOnes (2 * m + 2), zeroBlock_allOnes (2 * m)]
  have he : appendOne (appendOne (allOnes (2 * m))) = allOnes (2 * m + 2) := by
    rw [append_allOnes, append_allOnes]
  rw [← he]
  exact summand_appendTwo m (allOnes (2 * m))

/-- Delete the all-ones partition, and remove two Bernoulli factors.
All terms of the resulting exact recurrence are nonnegative. -/
def core : ℕ → ℤ[X]
  | 0 => 0
  | m + 1 => jump m * core m + (1 + X) ^ (2 * m) * (numB (m + 1)).comp (X ^ 2)

theorem core_identity (m : ℕ) :
    numB (2 * m) = zeroBlock (2 * m) + (1 + X) ^ 2 * core m := by
  induction m with
  | zero => simp [numB_zero, zeroBlock, core]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, numB_even_recurrence, ih,
      zeroBlock_step, core]
    rw [show 2 * m + 2 = 2 + 2 * m by omega, pow_add]
    ring

theorem core_nn (m : ℕ) : NN (core m) := by
  induction m with
  | zero => intro k; simp [core]
  | succ m ih =>
    intro k
    rw [core, coeff_add]
    exact add_nonneg
      (coeff_mul_nonneg _ _ (fun i => (jump_coeff_bounded m i).1) ih k)
      (coeff_mul_nonneg _ _ (nn_bin _)
        (nonneg_comp_X_pow _ 2 (by omega) (numB_nonneg _)) k)

/-- A polynomial lower bound of arbitrary fixed degree on the partition count
follows from the exact counting recurrence. -/
lemma b_tail_lower (m : ℕ) : ∀ r : ℕ, r ≤ m →
    ((m - r + 1 : ℕ) : ℤ) * b r ≤ b (2 * m) := by
  induction m with
  | zero =>
    intro r hr
    have he : r = 0 := by omega
    subst r
    simp [b_zero]
  | succ m ih =>
    intro r hr
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, b_even]
    by_cases h : r ≤ m
    · have he : m + 1 - r + 1 = m - r + 1 + 1 := by omega
      rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add (ih r h) (b_mono hr)
    · have he : r = m + 1 := by omega
      subst r
      simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, one_mul]
      linarith only [b_nonneg (2 * m)]

lemma b_quarter_lower (n : ℕ) :
    ((n / 4 + 1 : ℕ) : ℤ) * b (n / 4) ≤ b n := by
  have he : b n = b (2 * (n / 2)) := by
    rw [← numB_coeff_zero n, ← numB_coeff_zero (2 * (n / 2)), numB_even_part n]
  rw [he]
  apply le_trans _ (b_tail_lower (n / 2) (n / 4) (by omega))
  exact mul_le_mul_of_nonneg_right (by omega) (b_nonneg _)

theorem b_arbitrary_degree (d n q : ℕ) (h : 4 ^ d * q ≤ n) :
    ((q : ℤ) + 1) ^ d ≤ b n := by
  induction d generalizing n with
  | zero =>
    simpa using (show 1 ≤ b n by have := b_pos n; omega)
  | succ d ih =>
    have hdiv : 4 ^ d * q ≤ n / 4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      calc
        4 ^ d * q * 4 = 4 ^ (d + 1) * q := by rw [pow_succ]; ring
        _ ≤ n := h
    have hp : 1 ≤ (4 : ℕ) ^ d := by
      have : 0 < (4 : ℕ) ^ d := by positivity
      omega
    have hq : q ≤ n / 4 := by
      exact (Nat.le_mul_of_pos_left q hp).trans
        (by simpa [Nat.mul_comm] using hdiv)
    have hqc : (q : ℤ) + 1 ≤ ((n / 4 + 1 : ℕ) : ℤ) := by omega
    calc
      ((q : ℤ) + 1) ^ (d + 1) =
          ((q : ℤ) + 1) * ((q : ℤ) + 1) ^ d := by rw [pow_succ]; ring
      _ ≤ ((n / 4 + 1 : ℕ) : ℤ) * b (n / 4) :=
        mul_le_mul hqc (ih (n / 4) hdiv) (by positivity) (by positivity)
      _ ≤ b n := b_quarter_lower n

/-- Coefficientwise polynomial-strength suppression, uniform in the index. -/
theorem polynomial_dominates_zeroBlock (d n q k : ℕ) (h : 4 ^ d * q ≤ n) :
    ((q : ℤ) + 1) ^ d * (zeroBlock n).coeff k ≤ (numB n).coeff k :=
  (mul_le_mul_of_nonneg_right (b_arbitrary_degree d n q h)
    (zeroBlock_nn n k)).trans (count_dominates_zeroBlock n k)

end
end Swarm.BBFM7.PositiveCore
