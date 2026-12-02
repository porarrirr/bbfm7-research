import Swarm.Contributions.BBFM7PositiveCoreTerminal
import Swarm.Contributions.BBFM7PairedBlockGrowth

/-!
# Exact positive-core perturbation budget

The uniform relative margin is convenient but stronger than necessary.  Since
`zeroBlock` is even, odd output positions need only the exact three-term
perturbation budget, while even output positions need only ordinary
log-concavity of the positive core after its two Bernoulli factors.
-/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreExactBudget

lemma zeroBlock_comp_square (n : ℕ) :
    zeroBlock n =
      (∏ j ∈ range n, (1 + X ^ (2 ^ j) : ℤ[X]) ^ (n / 2 ^ (j + 1))).comp (X ^ 2) := by
  unfold zeroBlock
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro j hj
  rw [pow_comp, add_comp, one_comp, pow_comp, X_comp, ← pow_mul]
  congr 1
  ring

lemma zeroBlock_odd_coeff (n u : ℕ) :
    (zeroBlock n).coeff (2*u+1) = 0 := by
  rw [zeroBlock_comp_square]
  exact Swarm.BBFM7.PairedBlockGrowth.comp_square_odd_coeff _ _

/-- The exact remaining positive-core budget.  At even positions only ordinary
LC of `(1+X)^2 core` is required.  At odd positions the exact three-term
zero-block perturbation must be paid by the Turan gap. -/
def ExactBudgetObstruction : Prop :=
  (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ, 1 ≤ u →
    (((1 + X)^2 * core m : ℤ[X]).coeff (2*u-1)) *
      (((1 + X)^2 * core m).coeff (2*u+1)) ≤
    (((1 + X)^2 * core m).coeff (2*u))^2) ∧
  (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ,
    let F : ℤ[X] := (1 + X)^2 * core m
    let T : ℤ[X] := zeroBlock (2*m)
    F.coeff (2*u) * T.coeff (2*u+2) +
      F.coeff (2*u+2) * T.coeff (2*u) +
      T.coeff (2*u) * T.coeff (2*u+2) ≤
    F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2))

theorem correctedBinaryLogConcavity_of_exactBudget
    (hcore : ExactBudgetObstruction) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm k hk
  by_cases hsmall : m ≤ 49
  · exact Swarm.BBFM7DoublePC.numB_logConcave_le99 (2*m) (by omega) (by omega) k hk
  · have hm50 : 50 ≤ m := by omega
    let F : ℤ[X] := (1 + X)^2 * core m
    let T : ℤ[X] := zeroBlock (2*m)
    have hFnn : ∀ j, 0 ≤ F.coeff j := by
      intro j
      dsimp [F]
      exact coeff_mul_nonneg _ _ (nn_bin _) (core_nn m) j
    have hTnn : ∀ j, 0 ≤ T.coeff j := by
      intro j
      dsimp [T]
      exact zeroBlock_nn _ _
    rw [show numB (2*m) = F + T by
      dsimp [F,T]
      rw [core_identity]
      ring]
    simp only [coeff_add]
    by_cases hke : 2 ∣ k
    · obtain ⟨u, rfl⟩ := hke
      have hu : 1 ≤ u := by omega
      have hodd1 : T.coeff (2*u-1) = 0 := by
        have hz := zeroBlock_odd_coeff (2*m) (u-1)
        have hi : 2*(u-1)+1 = 2*u-1 := by omega
        dsimp [T]
        rwa [← hi]
      have hodd2 : T.coeff (2*u+1) = 0 := by
        dsimp [T]
        exact zeroBlock_odd_coeff _ _
      rw [hodd1, hodd2, add_zero, add_zero]
      have hlc := hcore.1 m hm50 u hu
      have hnon : 0 ≤ 2 * F.coeff (2*u) * T.coeff (2*u) + T.coeff (2*u)^2 := by
        have hf := hFnn (2*u)
        have ht := hTnn (2*u)
        nlinarith only [mul_nonneg hf ht, sq_nonneg (T.coeff (2*u))]
      nlinarith only [hlc, hnon]
    · have hkodd : ∃ u, k = 2*u+1 := by
        use k/2
        omega
      obtain ⟨u, rfl⟩ := hkodd
      have hcenterzero : T.coeff (2*u+1) = 0 := by
        dsimp [T]
        exact zeroBlock_odd_coeff _ _
      have hlm : 2*u+1-1 = 2*u := by omega
      have hkp : 2*u+1+1 = 2*u+2 := by omega
      rw [hlm, hkp, hcenterzero, add_zero]
      have hbudget := hcore.2 m hm50 u
      dsimp only [] at hbudget
      nlinarith only [hbudget]

#print axioms correctedBinaryLogConcavity_of_exactBudget

end Swarm.BBFM7.PositiveCoreExactBudget
