import BBFM.Binary.Results

open Polynomial
open scoped BigOperators

namespace BBFM7PaperAudit

/-- Binary partitions, using the paper's unrestricted powers-of-two condition. -/
def IsPaperBinaryPartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ i ∈ p.parts, ∃ j : ℕ, i = 2 ^ j

noncomputable def paperBinaryPartitions (n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter IsPaperBinaryPartition

/-- The numerator of arXiv:2605.10512v2, §4, using its product cutoff. -/
noncomputable def paperNumerator (n : ℕ) : ℤ[X] :=
  ∑ p ∈ paperBinaryPartitions n,
    ∏ i ∈ Finset.range (Nat.log 2 n + 1),
      (1 + X ^ (2 ^ i)) ^ (n / (2 ^ i) - p.parts.count (2 ^ i))

private theorem paperBinaryPartitions_eq (n : ℕ) :
    paperBinaryPartitions n = binaryPartitions n := by
  classical
  ext p
  simp only [paperBinaryPartitions, binaryPartitions, Finset.mem_filter, Finset.mem_univ,
    true_and, IsPaperBinaryPartition, IsBinaryPartition, powersOfTwoUpTo]
  constructor
  · intro hp i hi
    obtain ⟨j, rfl⟩ := hp i hi
    have hj : 2 ^ j ≤ n := Nat.Partition.le_of_mem_parts hi
    have jn : j ≤ Nat.log 2 n := by
      by_contra! hn
      have hpow : 2 ^ (Nat.log 2 n).succ ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_le_of_gt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
        (hpow.trans hj)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by
      have := Nat.log_le_self 2 n
      omega), rfl⟩
  · intro hp i hi
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (hp i hi)
    exact ⟨j, he.symm⟩

theorem paperNumerator_eq_numB (n : ℕ) : paperNumerator n = numB n := by
  classical
  unfold paperNumerator numB
  rw [paperBinaryPartitions_eq]
  apply Finset.sum_congr rfl
  intro p _
  unfold hBPartition
  apply Finset.prod_subset (Finset.range_mono (by
    have := Nat.log_le_self 2 n
    omega))
  intro i _ hi
  have hl : (Nat.log 2 n).succ ≤ i := by
    rw [Finset.mem_range] at hi
    omega
  have hpow : n < 2 ^ i :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) hl)
  rw [Nat.div_eq_of_lt hpow, Nat.zero_sub, pow_zero]

/-- Conjecture 7 using the interior indices of the paper's coefficient list. -/
def PaperConjecture7 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ k : ℕ, 1 ≤ k → k < (paperNumerator n).natDegree →
    (paperNumerator n).coeff (k - 1) * (paperNumerator n).coeff (k + 1) ≤
      (paperNumerator n).coeff k ^ 2

theorem paperConjecture7_iff_registered : PaperConjecture7 ↔ BBFM.RevisedConjecture7 := by
  constructor
  · intro h n hn k hk
    by_cases hdeg : k < (numB n).natDegree
    · simpa only [paperNumerator_eq_numB] using
        h n hn k hk (by simpa only [paperNumerator_eq_numB] using hdeg)
    · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt
        (p := numB n) (n := k + 1) (by omega)
      rw [hz, mul_zero]
      positivity
  · intro h n hn k hk _
    simpa only [paperNumerator_eq_numB] using h n hn k hk

#print axioms paperNumerator_eq_numB
#print axioms paperConjecture7_iff_registered

end BBFM7PaperAudit
