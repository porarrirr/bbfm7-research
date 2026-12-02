import Swarm.Contributions.BBFM7InductiveMiddleReduction
import Swarm.Contributions.BBFM7SourceEdgeAssembly

/-!
# Edge-aware middle reduction

The marked-pair construction proves the mixed slope inequality in the growing
edge region.  Consequently the remaining slope obstruction is needed only in
the complementary middle region.
-/

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.EdgeAwareMiddleReduction

/-- The growing edge region already discharged by the marked-pair and
coefficient-envelope argument. -/
def GrowingEdgeRegion (m k : ℕ) : Prop :=
  128 * (k + 2) ≤ 2 * m ∧ 512 * (k + 2) ^ 3 ≤ (2 * m) ^ 2

/-- Mixed-slope proximity is required only outside the growing edge region. -/
def MiddleSlopeObstruction : Prop :=
  ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
    ¬ GrowingEdgeRegion m k →
    let A := jump (m - 1) * numB (2 * (m - 1))
    let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
    2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
        (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
      (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))

/-- Terminal reduction after the verified growing-edge slope theorem.
The two remaining independent inputs are middle negative variation and
middle-region mixed-slope proximity. -/
theorem correctedBinaryLogConcavity_of_middle_obstructions
    (hv : Swarm.BBFM7.InductiveMiddleReduction.InductiveMiddleNegativeVariationObstruction)
    (hslope : MiddleSlopeObstruction) :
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
      have hpcAll : ∀ i : ℕ, 6 ≤ i → i ≤ m →
          PowerConcave (2 * (i : ℤ) - 1) (numB i) := by
        intro i hi6 him
        exact Swarm.BBFM7DoublePC.half_doublePC_of_even i hi6
          (ih (i / 2) (by omega) (by omega))
      have hslopeFull : ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
          let A := jump (m - 1) * numB (2 * (m - 1))
          let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
          2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
              (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
            (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1)) := by
        intro k hk1 hkc
        by_cases hedge : GrowingEdgeRegion m k
        · exact Swarm.BBFM7.SourceEdgeAssembly.source_slope_region
            m k hm50 hk1 hkc hedge.1 hedge.2 hpcAll
        · exact hslope m hm50 k hk1 hkc hedge
      have hreverse :=
        Swarm.BBFM7.InductiveMiddleReduction.reverseResidualTransfer_of_inductiveMiddleNegativeVariation hv
      have hgeom : PowerConcave (4 * (m : ℤ) - 1)
          (jump (m - 1) * numB (2 * (m - 1))) :=
        Swarm.BBFM7.GeometricPower.doublePC_geometric_of_residual m hm50
          (hreverse m hm50 hprev)
      exact Swarm.BBFM7DoublePC.powerConcave_add_of_double_slack m (center (2 * m)) (by omega) _ _
        hAsh hBsh hA0 hB0 hgeom
        (Swarm.BBFM7DoublePC.smoothing_doublePC m (by omega) hhalf)
        hslopeFull

#print axioms correctedBinaryLogConcavity_of_middle_obstructions

end Swarm.BBFM7.EdgeAwareMiddleReduction
