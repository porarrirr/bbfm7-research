import Swarm.Contributions.BBFM7VariationBoundary

/-!
# Induction-aware reverse residual reduction

The double-power-concavity induction already proves the preceding even numerator
`numB (2*(m-1))` before the step to `numB (2*m)`.  This module exposes that
invariant explicitly instead of treating first-residual power-concavity as an
external all-index assumption.

The remaining reverse problem is formulated as negative second variation of the
corrected-source reverse-Bernoulli gap, optionally using the preceding double-PC
invariant.  The boundary index `k=0` is already discharged by
`BBFM7VariationBoundary`.
-/

open Polynomial BinaryShape BinaryResearch BinaryCertificate

namespace Swarm.BBFM7.InductiveResidualReduction

/-- The reverse residual transfer, stated at the exact strength available from
the strong induction hypothesis for the preceding even numerator. -/
def ReverseResidualTransfer : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    PowerConcave (4 * ((m - 1 : ℕ) : ℤ) - 1) (numB (2 * (m - 1))) →
      PowerConcave (4 * (m : ℤ) - 2) (residual (2 * (m - 1)))

/-- Double-PC induction exposing the preceding even numerator explicitly.
Unlike the external-residualPC reduction, the geometric input here is produced
from the immediately preceding induction hypothesis through `hreverse`. -/
theorem correctedBinaryLogConcavity_of_reverseTransfer_and_slope
    (hreverse : ReverseResidualTransfer)
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7DoublePC.doublePC_implies_correctedBinaryLogConcavity
  apply Swarm.BBFM7DoublePC.evenDoublePC_suffices
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hsmall : m ≤ 49
    · exact Swarm.BBFM7DoublePC.numB_doublePC_even_le98 m hm hsmall
    · have hm50 : 50 ≤ m := by omega
      have hrec : numB (2 * m) =
          jump (m - 1) * numB (2 * (m - 1)) +
          (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2) := by
        have hr := numB_even_recurrence (m - 1)
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
          show m - 1 + 1 = m by omega] using hr
      rw [hrec]
      have hshape_summands := source_recurrence_summands_shape (m - 1) (by omega)
      have hAsh : HasShape (jump (m - 1) * numB (2 * (m - 1))) (2 * center (2 * m)) := by
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega] using hshape_summands.1
      have hBsh : HasShape ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) (2 * center (2 * m)) := by
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
          show m - 1 + 1 = m by omega] using hshape_summands.2
      have hA0 : 0 < (jump (m - 1) * numB (2 * (m - 1))).coeff 0 := by
        rw [Polynomial.mul_coeff_zero, jump_coeff_zero, one_mul]
        exact numB_coeff_pos (2 * (m - 1)) (by omega) 0 (by omega)
      have hB0 : 0 < ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 0 := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, add_zero, one_pow, one_mul,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact numB_coeff_pos m (by omega) 0 (by omega)
      have hhalf : PowerConcave (2 * (m : ℤ) - 1) (numB m) :=
        Swarm.BBFM7DoublePC.half_doublePC_of_even m (by omega)
          (ih (m / 2) (by omega) (by omega))
      have hprev : PowerConcave (4 * ((m - 1 : ℕ) : ℤ) - 1) (numB (2 * (m - 1))) :=
        ih (m - 1) (by omega) (by omega)
      have hgeom : PowerConcave (4 * (m : ℤ) - 1)
          (jump (m - 1) * numB (2 * (m - 1))) :=
        Swarm.BBFM7.GeometricPower.doublePC_geometric_of_residual m hm50
          (hreverse m hm50 hprev)
      exact Swarm.BBFM7DoublePC.powerConcave_add_of_double_slack m (center (2 * m)) (by omega) _ _
        hAsh hBsh hA0 hB0 hgeom
        (Swarm.BBFM7DoublePC.smoothing_doublePC m (by omega) hhalf)
        (hslope m hm50)

#print axioms correctedBinaryLogConcavity_of_reverseTransfer_and_slope

/-- Induction-aware negative-variation input: for each terminal step, the
preceding even numerator's double-PC invariant is available and may be used to
control negative second variation of the corrected-source gap. -/
def InductiveNegativeVariationObstruction : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    PowerConcave (4 * ((m - 1 : ℕ) : ℤ) - 1) (numB (2 * (m - 1))) →
    ∀ k : ℕ, 1 ≤ k →
      2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
      Swarm.BBFM7.VariationBoundary.negVariation
        (Swarm.BBFM7.ReverseBernoulli.polyGap (4 * (m : ℤ) - 2)
          ((1 + X) * residual (2 * (m - 1)))) k ≤
        Swarm.BBFM7.ReverseBernoulli.polyGap (4 * (m : ℤ) - 2)
          ((1 + X) * residual (2 * (m - 1))) k

/-- The induction-aware negative-variation input implies reverse residual
transfer.  The boundary index is already discharged unconditionally. -/
theorem reverseResidualTransfer_of_inductiveNegativeVariation
    (hv : InductiveNegativeVariationObstruction) : ReverseResidualTransfer := by
  intro m hm hprev
  have ht : 5 ≤ m - 1 := by omega
  have hp : 2 < 4 * (m : ℤ) - 2 := by omega
  apply Swarm.BBFM7.VariationSlopeReduction.residual_pc_of_corrected_variation
    (m - 1) ht (4 * (m : ℤ) - 2) hp
  intro k hk
  by_cases hk0 : k=0
  · subst k
    exact Swarm.BBFM7.VariationBoundary.terminal_variation_budget_zero m hm
  · exact (Swarm.BBFM7.VariationBoundary.variationBudget_iff_negVariation _ _ _).mpr
      (hv m hm hprev k (by omega) hk)

theorem correctedBinaryLogConcavity_of_inductiveNegativeVariation_and_slope
    (hv : InductiveNegativeVariationObstruction)
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    CorrectedBinaryLogConcavity := by
  exact correctedBinaryLogConcavity_of_reverseTransfer_and_slope
    (reverseResidualTransfer_of_inductiveNegativeVariation hv) hslope

#print axioms reverseResidualTransfer_of_inductiveNegativeVariation
#print axioms correctedBinaryLogConcavity_of_inductiveNegativeVariation_and_slope

end Swarm.BBFM7.InductiveResidualReduction
