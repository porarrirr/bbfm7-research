import Swarm.Contributions.BBFM7ResidualEdgePC
import Swarm.Contributions.BBFM7InductiveResidualReduction

/-!
# Induction-aware middle reverse reduction

The verified cubic-edge residual PC theorem discharges the low edge directly.
Consequently the induction-aware negative-variation hypothesis is needed only in
the complementary middle region.
-/

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.InductiveMiddleReduction

/-- Negative second-variation control only in the cubic middle region, with the
preceding even numerator's double-PC invariant available. -/
def InductiveMiddleNegativeVariationObstruction : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    PowerConcave (4 * ((m - 1 : ℕ) : ℤ) - 1) (numB (2 * (m - 1))) →
    ∀ k : ℕ, 1 ≤ k →
      2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
      m - 1 < 32 * (k + 2) ^ 3 →
      Swarm.BBFM7.VariationBoundary.negVariation
        (Swarm.BBFM7.ReverseBernoulli.polyGap (4 * (m : ℤ) - 2)
          ((1 + X) * residual (2 * (m - 1)))) k ≤
        Swarm.BBFM7.ReverseBernoulli.polyGap (4 * (m : ℤ) - 2)
          ((1 + X) * residual (2 * (m - 1))) k

/-- Middle negative variation, the cubic edge theorem, and the boundary case
together imply the reverse residual transfer. -/
theorem reverseResidualTransfer_of_inductiveMiddleNegativeVariation
    (hv : InductiveMiddleNegativeVariationObstruction) :
    Swarm.BBFM7.InductiveResidualReduction.ReverseResidualTransfer := by
  intro m hm hprev
  let r := m - 1
  have hr49 : 49 ≤ r := by dsimp [r]; omega
  have hmain := Swarm.BBFM7.ResidualEdgePC.residual_pc_of_middle r hr49 (by
    intro k hk1 hklower hmiddle
    let R := residual (2 * r)
    have hr24 : 24 ≤ r := by omega
    have hshape : HasShape R (2 * center (2 * r) - 1) :=
      (strong_even r hr24).residualShape
    have hcorr (j : ℕ) : ((1 + X) * R).coeff j =
        intCoeff R j + intCoeff R ((j : ℤ) - 1) := by
      rw [← intCoeff_nat, intCoeff_one_add_X_mul]
    have hxpos : 0 < ((1 + X) * R).coeff k := by
      rw [hcorr, intCoeff_nat]
      exact add_pos_of_pos_of_nonneg
        (residual_coeff_pos_even r (by omega) k (by omega))
        (intCoeff_nonneg R hshape.nonneg _)
    have hypos : 0 ≤ ((1 + X) * R).coeff (k + 1) := by
      rw [hcorr, intCoeff_nat]
      exact add_nonneg (hshape.nonneg _) (intCoeff_nonneg R hshape.nonneg _)
    have p_eq : 4 * (r : ℤ) + 2 = 4 * (m : ℤ) - 2 := by dsimp [r]; omega
    have hvk : Swarm.BBFM7.ReverseBernoulli.VariationBudget (4 * (r : ℤ) + 2)
        ((1 + X) * R) k := by
      rw [p_eq]
      exact (Swarm.BBFM7.VariationBoundary.variationBudget_iff_negVariation _ _ _).mpr
        (hv m hm hprev k hk1 (by dsimp [r] at hklower ⊢; omega) (by dsimp [r] at hmiddle ⊢; omega))
    have hpc := Swarm.BBFM7.ReverseBernoulli.polynomial_quotient_pc_at
      (4 * (r : ℤ) + 2) ((1 + X) * R) R rfl k (by omega) hxpos hypos hvk
    rwa [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, intCoeff_nat,
      intCoeff_nat, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
      intCoeff_nat] at hpc)
  have hr : 4 * (r : ℤ) + 2 = 4 * (m : ℤ) - 2 := by dsimp [r]; omega
  rwa [hr, show 2 * r = 2 * (m - 1) by rfl] at hmain

/-- Terminal reduction with negative variation required only in the cubic
middle region. The slope obstruction is unchanged. -/
theorem correctedBinaryLogConcavity_of_inductiveMiddleNegativeVariation_and_slope
    (hv : InductiveMiddleNegativeVariationObstruction)
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    CorrectedBinaryLogConcavity := by
  exact Swarm.BBFM7.InductiveResidualReduction.correctedBinaryLogConcavity_of_reverseTransfer_and_slope
    (reverseResidualTransfer_of_inductiveMiddleNegativeVariation hv) hslope

#print axioms reverseResidualTransfer_of_inductiveMiddleNegativeVariation
#print axioms correctedBinaryLogConcavity_of_inductiveMiddleNegativeVariation_and_slope

end Swarm.BBFM7.InductiveMiddleReduction
