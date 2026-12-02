import Swarm.Contributions.BBFM7UniformSourceBound
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.UniformEdge

/-- A scaled form of the coefficient product bound. -/
theorem scaled_mul_bound (P Q : ℤ[X]) (t u : ℕ) (B : ℤ)
    (hP : PowBound P t) (hB : 0 ≤ B)
    (hQ0 : ∀ k, 0 ≤ Q.coeff k)
    (hQ : ∀ k, Q.coeff k ≤ B * (u : ℤ)^k) (k : ℕ) :
    (P * Q).coeff k ≤ B * ((t + u : ℕ) : ℤ)^k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_add]
  calc
    (∑ i ∈ range (k + 1), P.coeff i * Q.coeff (k-i))
        ≤ ∑ i ∈ range (k + 1), B * ((t : ℤ)^i * (u : ℤ)^(k-i)) := by
          apply sum_le_sum
          intro i hi
          have h := mul_le_mul (hP i).2 (hQ (k-i)) (hQ0 _) (by positivity)
          calc
            _ ≤ (t : ℤ)^i * (B * (u : ℤ)^(k-i)) := h
            _ = _ := by ring
    _ = B * (∑ i ∈ range (k + 1), (t : ℤ)^i * (u : ℤ)^(k-i)) := by
          rw [mul_sum]
    _ ≤ B * ((t : ℤ) + (u : ℤ))^k := by
          apply mul_le_mul_of_nonneg_left _ hB
          calc
            (∑ i ∈ range (k+1), (t : ℤ)^i * (u : ℤ)^(k-i))
                ≤ ∑ i ∈ range (k+1), (t : ℤ)^i * (u : ℤ)^(k-i) * (k.choose i : ℤ) := by
                  apply sum_le_sum
                  intro i hi
                  have hci : 1 ≤ (k.choose i : ℤ) := by
                    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
                  have h := mul_le_mul_of_nonneg_left hci
                    (show 0 ≤ (t : ℤ)^i * (u : ℤ)^(k-i) by positivity)
                  simpa only [mul_one] using h
            _ = _ := by
              simpa only [mul_comm, mul_left_comm, mul_assoc] using
                (add_pow (t : ℤ) (u : ℤ) k).symm

noncomputable def tailHalf (m j : ℕ) : ℤ[X] :=
  ∏ i ∈ Ico j m, uniform (jumpLength i)

lemma uniform_bound (L : ℕ) : PowBound (uniform L) 1 := by
  intro k
  rw [uniform_coeff]
  simp only [Nat.cast_one, one_pow]
  split_ifs <;> norm_num

theorem tailHalf_bound (m j : ℕ) :
    PowBound (tailHalf m j) (m-j) := by
  unfold tailHalf
  have h := powBound_prod (Ico j m) (fun i => uniform (jumpLength i))
    (fun _ => 1) (fun i _ => uniform_bound (jumpLength i))
  simpa [Nat.card_Ico] using h

lemma tailHalf_comp (m j : ℕ) :
    (tailHalf m j).comp (X^2) = tailFactor m j := by
  unfold tailHalf tailFactor
  rw [Polynomial.prod_comp]
  apply prod_congr rfl
  intro i hi
  rw [jump_geometric]
  simp only [uniform, Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]

/-- The dyadic part of a source block has coefficient growth controlled by 2m. -/
theorem halfBlock_bound (m j : ℕ) (hj : j ≤ m) (k : ℕ) :
    (tailHalf m j * numB j).coeff k ≤ b j * ((2*m : ℕ) : ℤ)^k := by
  have h := scaled_mul_bound (tailHalf m j) (numB j) (m-j) (2*j) (b j)
    (tailHalf_bound m j) (b_nonneg j) (numB_nonneg j) (source_coeff_bound j) k
  have htu : m-j+2*j ≤ 2*m := by omega
  have hp : (((m-j+2*j : ℕ) : ℤ)^k) ≤ ((2*m : ℕ) : ℤ)^k := by
    gcongr <;> positivity
  exact h.trans (mul_le_mul_of_nonneg_left hp (b_nonneg j))

lemma sourceBlock_half (m j : ℕ) :
    sourceBlock m j =
      ((tailHalf m j * numB j).comp (X^2)) * (1+X)^(2*j) := by
  rw [sourceBlock, Polynomial.mul_comp, tailHalf_comp]
  ring

/-- Explicit all-index source-block majorant, with odd dyadic terms zero. -/
theorem sourceBlock_bound (m j k : ℕ) (hj : j ≤ m) :
    (sourceBlock m j).coeff k ≤
      ∑ i ∈ range (k+1),
        if 2 ∣ i then b j * ((2*m : ℕ) : ℤ)^(i/2) *
          ((2*j).choose (k-i) : ℤ) else 0 := by
  rw [sourceBlock_half, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_le_sum
  intro i hi
  rw [comp_square_coeff, coeff_one_add_X_pow]
  by_cases hd : 2 ∣ i
  · simp only [if_pos hd]
    exact mul_le_mul_of_nonneg_right (halfBlock_bound m j hj (i/2)) (by positivity)
  · simp [hd]

/-- The binomial leading contribution of a source block is a lower bound. -/
theorem sourceBlock_lower (m j k : ℕ) (hj : j ≤ m) :
    b j * ((2*j).choose k : ℤ) ≤ (sourceBlock m j).coeff k := by
  rw [sourceBlock_half, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h0 : (tailHalf m j).coeff 0 = 1 := by
    unfold tailHalf
    rw [coeff_zero_eq_eval_zero, eval_prod]
    apply prod_eq_one
    intro i hi
    rw [← coeff_zero_eq_eval_zero, uniform_coeff, if_pos (jumpLength_pos i)]
  have hc : ((tailHalf m j * numB j).comp (X^2)).coeff 0 = b j := by
    rw [comp_square_coeff]
    simp [mul_coeff_zero, h0, numB_coeff_zero]
  calc
    _ = ((tailHalf m j * numB j).comp (X^2)).coeff 0 *
          (((1+X : ℤ[X])^(2*j)).coeff (k-0)) := by
            rw [hc, Nat.sub_zero, coeff_one_add_X_pow]
    _ ≤ _ := by
      apply Finset.single_le_sum (f := fun i => ((tailHalf m j * numB j).comp (X^2)).coeff i *
        (((1+X : ℤ[X])^(2*j)).coeff (k-i)))
      · intro i hi
        rw [comp_square_coeff, coeff_one_add_X_pow]
        split_ifs
        · exact mul_nonneg
            (coeff_mul_nonneg _ _ (fun z => (tailHalf_bound m j z).1) (numB_nonneg j) _) (by positivity)
        · simp
      · simp

end Swarm.BBFM7.UniformEdge

#print axioms Swarm.BBFM7.UniformEdge.sourceBlock_bound
