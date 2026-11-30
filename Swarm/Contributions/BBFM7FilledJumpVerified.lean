import BBFM.Binary.BlockMonotonicity
import BBFM.Binary.UniformProducts
import BBFM.Binary.Results

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.FilledJumpVerified

noncomputable section

/-- Factor out the first sparse binary factor of each jump. -/
def jumpHalf (j : ℕ) : ℤ[X] :=
  if j % 2 = 0 then 1 else (jump (j / 2)).comp (X ^ 2)

lemma jumpHalf_even (r : ℕ) : jumpHalf (2 * r) = 1 := by
  simp [jumpHalf, show (2 * r) % 2 = 0 by omega]

lemma jumpHalf_odd (r : ℕ) :
    jumpHalf (2 * r + 1) = (jump r).comp (X ^ 2) := by
  simp [jumpHalf, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * r + 1) / 2 = r by omega]

lemma jump_half_factor (j : ℕ) : jump j = (1 + X ^ 2) * jumpHalf j := by
  rcases Nat.even_or_odd' j with ⟨r, hr | hr⟩
  · rw [hr, jump_even_index, jumpHalf_even, mul_one]
  · rw [hr, jump_odd_index, jumpHalf_odd]

def coreBlock (t j : ℕ) : ℤ[X] :=
  tailFactor t (j + 1) * (1 + X) ^ (2 * j) *
    jumpHalf j * (numB j).comp (X ^ 2)

lemma coreBlock_factor (t j : ℕ) (hj : j < t) :
    (1 + X ^ 2) * coreBlock t j = sourceBlock t j := by
  rw [coreBlock, sourceBlock, tailFactor_step t j hj, jump_half_factor j]
  ring

/-- Each block advance contains a definite positive fill term. -/
lemma blockAdvance_minus_nonneg (j k : ℕ) :
    0 ≤ (blockAdvance j - 2 * X * jumpHalf j * (numB j).comp (X ^ 2)).coeff k := by
  rcases Nat.even_or_odd' j with ⟨r, hr | hr⟩
  · simp [hr, blockAdvance_even, jumpHalf_even]
  · rw [hr, blockAdvance_odd, jumpHalf_odd, numB_odd]
    have he :
        2 * X * (jump r).comp (X ^ 2) * (numB (2 * r)).comp (X ^ 2) +
          (1 + X) ^ 2 * (1 + X ^ 2) ^ (2 * r + 2) * (numB (r + 1)).comp (X ^ 4) -
          2 * X * (jump r).comp (X ^ 2) * (numB (2 * r)).comp (X ^ 2) =
          (1 + X) ^ 2 * (1 + X ^ 2) ^ (2 * r + 2) * (numB (r + 1)).comp (X ^ 4) := by
      ring
    rw [he]
    apply coeff_mul_nonneg
    · apply coeff_mul_nonneg
      · exact binomial_coeff_nonneg 2
      · have h := nonneg_comp_X_pow ((1 + X : ℤ[X]) ^ (2 * r + 2)) 2
            (by decide) (binomial_coeff_nonneg _)
        simpa only [pow_comp, add_comp, one_comp, X_comp] using h
    · exact nonneg_comp_X_pow _ 4 (by decide) (numB_nonneg _)

lemma increment_minus_nonneg (t j k : ℕ) (hj : j < t) :
    0 ≤ (sourceBlock t (j + 1) - sourceBlock t j - 2 * X * coreBlock t j).coeff k := by
  have he : sourceBlock t (j + 1) - sourceBlock t j - 2 * X * coreBlock t j =
      tailFactor t (j + 1) * (1 + X) ^ (2 * j) *
        (blockAdvance j - 2 * X * jumpHalf j * (numB j).comp (X ^ 2)) := by
    rw [sourceBlock, sourceBlock, tailFactor_step t j hj, coreBlock, blockAdvance,
      show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    ring
  rw [he]
  exact coeff_mul_nonneg _ _
    (coeff_mul_nonneg _ _ (tailFactor_nonneg t (j + 1)) (binomial_coeff_nonneg _))
    (blockAdvance_minus_nonneg j) k

lemma core_sum (t : ℕ) (ht : 1 ≤ t) :
    (∑ j ∈ range t, coreBlock t j) = jumpHalf (t - 1) * numB (2 * (t - 1)) := by
  have hne : (1 + X ^ 2 : ℤ[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) h
    norm_num [coeff_add, coeff_X_pow] at h0
  apply mul_left_cancel₀ hne
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range t, sourceBlock t j := by
      apply sum_congr rfl
      intro j hj
      exact coreBlock_factor _ _ (mem_range.mp hj)
    _ = tailFactor t (t - 1) * numB (2 * (t - 1)) := by
      have h := sourceBlock_prefix t (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at h
      exact h
    _ = _ := by
      rw [tailFactor_step t (t - 1) (by omega), show t - 1 + 1 = t by omega,
        tailFactor_self, mul_one, jump_half_factor]
      ring

lemma prefix_nonneg (t r k : ℕ) (hr : r ≤ t) :
    0 ≤ (sourceBlock t r - sourceBlock t 0 -
      2 * X * (∑ j ∈ range r, coreBlock t j)).coeff k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp := ih (by omega)
    have hn := increment_minus_nonneg t r k (by omega)
    rw [sum_range_succ]
    have he : sourceBlock t (r + 1) - sourceBlock t 0 -
        2 * X * ((∑ j ∈ range r, coreBlock t j) + coreBlock t r) =
        (sourceBlock t r - sourceBlock t 0 -
          2 * X * (∑ j ∈ range r, coreBlock t j)) +
          (sourceBlock t (r + 1) - sourceBlock t r - 2 * X * coreBlock t r) := by
      ring
    rw [he, coeff_add]
    exact add_nonneg hp hn

def firstRemainder (m : ℕ) : ℤ[X] :=
  (1 + X) ^ (2 * m + 2) * (numB (m + 1)).comp (X ^ 2) -
    2 * X * jumpHalf m * numB (2 * m)

/-- All-n nonnegativity of the remainder after filling the first binary factor. -/
theorem first_remainder_nonneg (m k : ℕ) :
    0 ≤ (firstRemainder m).coeff k := by
  have hp := prefix_nonneg (m + 1) (m + 1) k le_rfl
  rw [core_sum (m + 1) (by omega), Nat.add_sub_cancel] at hp
  have h0 := sourceBlock_nonneg (m + 1) 0 k
  have he : firstRemainder m =
      (sourceBlock (m + 1) (m + 1) - sourceBlock (m + 1) 0 -
        2 * X * (jumpHalf m * numB (2 * m))) + sourceBlock (m + 1) 0 := by
    rw [firstRemainder, sourceBlock, tailFactor_self, one_mul,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    ring
  rw [he, coeff_add]
  exact add_nonneg hp h0

theorem first_filled_identity (m : ℕ) :
    numB (2 * m + 2) = (1 + X) ^ 2 * jumpHalf m * numB (2 * m) +
      firstRemainder m := by
  rw [numB_even_recurrence, jump_half_factor, firstRemainder]
  ring

/-- Fill all gaps, keeping the support and the center unchanged. -/
def filledGeom (m : ℕ) : ℤ[X] := uniform (2 * jumpLength m - 1) * numB (2 * m)

def filledRemainder (m : ℕ) : ℤ[X] := numB (2 * m + 2) - filledGeom m

lemma filledGeom_lc (m : ℕ) (hm : 1 ≤ m) (h : CoeffLogConcave (numB (2 * m))) :
    CoeffLogConcave (filledGeom m) := by
  intro k hk
  exact BinaryLC.logconcave_uniform_mul (numB (2 * m)) (2 * center (2 * m))
    (2 * jumpLength m - 1) (numB_support _) (numB_coeff_pos _ (by omega)) h k hk

def MixedLC (P Q : ℤ[X]) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    P.coeff (k - 1) * Q.coeff (k + 1) + Q.coeff (k - 1) * P.coeff (k + 1) ≤
      2 * P.coeff k * Q.coeff k

lemma add_lc (P Q : ℤ[X]) (hP : CoeffLogConcave P) (hQ : CoeffLogConcave Q)
    (hMix : MixedLC P Q) : CoeffLogConcave (P + Q) := by
  intro k hk
  rw [coeff_add, coeff_add, coeff_add]
  nlinarith only [hP k hk, hQ k hk, hMix k hk]

theorem filled_step (m : ℕ) (hm : 1 ≤ m) (h : CoeffLogConcave (numB (2 * m)))
    (hR : CoeffLogConcave (filledRemainder m))
    (hMix : MixedLC (filledGeom m) (filledRemainder m)) :
    CoeffLogConcave (numB (2 * m + 2)) := by
  have he : numB (2 * m + 2) = filledGeom m + filledRemainder m := by
    unfold filledRemainder
    ring
  rw [he]
  exact add_lc _ _ (filledGeom_lc m hm h) hR hMix

/-- Conditional reduction: no geometric residual LC invariant is required. -/
theorem target_of_filled_remainder
    (hbase : ∀ m : ℕ, 3 ≤ m → m ≤ 49 → CoeffLogConcave (numB (2 * m)))
    (hrem : ∀ m : ℕ, 49 ≤ m → CoeffLogConcave (numB (2 * m)) →
      CoeffLogConcave (filledRemainder m) ∧ MixedLC (filledGeom m) (filledRemainder m)) :
    BBFM.RevisedConjecture7 := by
  have h : ∀ m : ℕ, 3 ≤ m → CoeffLogConcave (numB (2 * m)) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases hb : m + 1 ≤ 49
      · exact hbase (m + 1) hm hb
      · have hp := ih (by omega)
        have hr := hrem m (by omega) hp
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        exact filled_step m (by omega) hp hr.1 hr.2
  intro n hn k hk
  rw [numB_even_part n]
  exact h (n / 2) (by omega) k hk

end
end Swarm.BBFM7.FilledJumpVerified
