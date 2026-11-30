import Swarm.Contributions.BBFM7ComplementRows

open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7ComplementRows

/-- Separate the capacity of the unit parts from the dyadically scaled
higher capacity. This makes the two-one decomposition subtraction-free
even when the occupied weight exceeds the original capacity. -/
noncomputable def splitSummand (c h : ℕ) {a : ℕ} (p : BinaryResearch.Part a) : ℤ[X] := by
  classical
  exact if p.val.parts.count 1 ≤ c ∧
      (∀ j : ℕ, p.val.parts.count (2 ^ (j + 1)) ≤ h / 2 ^ j) then
    (1 + X) ^ (c - p.val.parts.count 1) *
      ∏ j ∈ range (h + 1), (1 + X ^ (2 ^ (j + 1))) ^
        (h / 2 ^ j - p.val.parts.count (2 ^ (j + 1)))
  else 0

noncomputable def splitRow (c h a : ℕ) : ℤ[X] :=
  ∑ p : BinaryResearch.Part a, splitSummand c h p

theorem capacitySummand_split (n a : ℕ) (p : BinaryResearch.Part a) :
    capacitySummand n p = splitSummand n (n / 2) p := by
  classical
  have hd (j : ℕ) : n / 2 ^ (j + 1) = (n / 2) / 2 ^ j := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have hc : (∀ j : ℕ, p.val.parts.count (2 ^ j) ≤ n / 2 ^ j) ↔
      (p.val.parts.count 1 ≤ n ∧
        ∀ j : ℕ, p.val.parts.count (2 ^ (j + 1)) ≤ (n / 2) / 2 ^ j) := by
    constructor
    · intro H
      refine ⟨by simpa using H 0, ?_⟩
      intro j
      rw [← hd]
      exact H (j + 1)
    · rintro ⟨H₀, H₁⟩ j
      cases j with
      | zero => simpa using H₀
      | succ j => rw [hd]; exact H₁ j
  unfold capacitySummand splitSummand
  rw [hc]
  split_ifs
  · rw [prod_range_succ']
    simp only [pow_zero, pow_one, Nat.div_one]
    simp_rw [hd]
    have he :
        (∏ j ∈ range (n / 2 + 1), (1 + X ^ (2 ^ (j + 1)) : ℤ[X]) ^
          ((n / 2) / 2 ^ j - p.val.parts.count (2 ^ (j + 1)))) =
        ∏ j ∈ range n, (1 + X ^ (2 ^ (j + 1)) : ℤ[X]) ^
          ((n / 2) / 2 ^ j - p.val.parts.count (2 ^ (j + 1))) := by
      by_cases hn : n = 0
      · subst n
        simp
      · apply prod_subset (range_mono (by omega))
        intro j hj hjn
        have hj' : n / 2 < j := by
          simp only [mem_range] at hjn
          omega
        have hz : (n / 2) / 2 ^ j = 0 :=
          Nat.div_eq_of_lt (lt_trans hj' j.lt_two_pow_self)
        simp [hz]
    rw [he, mul_comm]
  · rfl

theorem capacityRow_split (n a : ℕ) :
    capacityRow n a = splitRow n (n / 2) a := by
  unfold capacityRow splitRow
  apply sum_congr rfl
  intro p hp
  exact capacitySummand_split n a p

lemma splitSummand_appendOne (c h a : ℕ) (p : BinaryResearch.Part a) :
    splitSummand (c + 1) h (appendOne p) = splitSummand c h p := by
  classical
  have h₀ : (appendOne p).val.parts.count 1 = p.val.parts.count 1 + 1 := by
    simp [appendOne, Nat.add_comm]
  have h₁ (j : ℕ) : (appendOne p).val.parts.count (2 ^ (j + 1)) =
      p.val.parts.count (2 ^ (j + 1)) := by
    simp [appendOne]
  unfold splitSummand
  simp_rw [h₀, h₁]
  simp

lemma splitSummand_doublePart (c h a : ℕ) (p : BinaryResearch.Part a) :
    splitSummand c h (doublePart p) =
      (1 + X) ^ c * (capacitySummand h p).comp (X ^ 2) := by
  classical
  have h₀ : (doublePart p).val.parts.count 1 = 0 :=
    Multiset.count_eq_zero.mpr (doublePart_no_one p)
  unfold splitSummand capacitySummand
  simp_rw [h₀, count_doublePart]
  simp only [zero_le, true_and, Nat.sub_zero]
  split_ifs
  · simp only [Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [← pow_mul, ← pow_succ']
  · simp

/-- The exact even recurrence at arbitrary separated capacities.
No sign estimate, central correction, or restriction to the diagonal is used. -/
theorem splitRow_even_step (c h a : ℕ) :
    splitRow (c + 2) h (2 * a + 2) =
      splitRow c h (2 * a) +
        (1 + X) ^ (c + 2) * (capacityRow h (a + 1)).comp (X ^ 2) := by
  unfold splitRow capacityRow
  rw [sum_even_split]
  simp_rw [splitSummand_appendOne, splitSummand_doublePart]
  rw [← Finset.mul_sum, ← Polynomial.sum_comp]

theorem splitRow_odd_step (c h a : ℕ) :
    splitRow (c + 1) h (2 * a + 1) = splitRow c h (2 * a) := by
  unfold splitRow
  symm
  apply Fintype.sum_equiv (oddEquiv a)
  intro p
  exact (splitSummand_appendOne c h (2 * a) p).symm

end Swarm.BBFM7ComplementRows
