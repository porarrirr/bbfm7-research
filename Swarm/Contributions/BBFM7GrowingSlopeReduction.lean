import Swarm.Contributions.BBFM7SlopeRatioAssembly
import Swarm.Contributions.BBFM7DoublePC
import Swarm.Contributions.BBFM7CentralAndGeomPC

/-!
# Terminal reduction using the verified growing slope envelope

This module threads the growing-envelope slope theorem through the same strong
induction as the double-PC mixture route.  The remaining inputs are geometric
power-concavity and slope proximity only on the explicit complement region.
-/

open Polynomial BinaryShape BinaryResearch BinaryCertificate
open Swarm.BBFM7DoublePC Swarm.BBFM7.SlopeRatioAssembly

namespace Swarm.BBFM7.GrowingSlopeReduction

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem correctedBinaryLogConcavity_of_geometric_and_growingSlopeComplement
    (hgeom : ∀ m : ℕ, 50 ≤ m →
      PowerConcave (4 * (m : ℤ) - 1) (jump (m - 1) * numB (2 * (m - 1))))
    (hcomp : GrowingSlopeComplement) :
    CorrectedBinaryLogConcavity := by
  apply doublePC_implies_correctedBinaryLogConcavity
  apply evenDoublePC_suffices
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hsmall : m ≤ 49
    · exact numB_doublePC_even_le98 m hm hsmall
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
      have hpcfam : ∀ i : ℕ, 6 ≤ i → i ≤ m →
          PowerConcave (2*(i : ℤ)-1) (numB i) := by
        intro i hi him
        exact half_doublePC_of_even i hi (ih (i / 2) (by omega) (by omega))
      have hhalf : PowerConcave (2 * (m : ℤ) - 1) (numB m) :=
        hpcfam m (by omega) le_rfl
      have hslopefull := slopeProximity_of_growing_complement m
        hpcfam hcomp
      exact powerConcave_add_of_double_slack m (center (2 * m)) (by omega) _ _
        hAsh hBsh hA0 hB0 (hgeom m hm50) (smoothing_doublePC m (by omega) hhalf)
        (fun k hk hkc => by
          have hh := hslopefull k hm50 hk hkc
          exact hh)


/-- Residual PC is sufficient for the geometric input through the proved
arbitrary-parameter geometric transfer, leaving residual power-concavity and
the explicit slope complement as the two terminal inputs. -/
theorem correctedBinaryLogConcavity_of_residualPC_and_growingSlopeComplement
    (hres : ∀ m : ℕ, 50 ≤ m →
      PowerConcave (4*(m : ℤ)-2) (residual (2*(m-1))))
    (hcomp : GrowingSlopeComplement) :
    CorrectedBinaryLogConcavity := by
  apply correctedBinaryLogConcavity_of_geometric_and_growingSlopeComplement _ hcomp
  intro m hm
  have hg := Swarm.BBFM7CentralAndGeomPC.geometric_source_powerConcave (m-1) (by omega)
    (4*(m : ℤ)-2) (by omega) (hres m hm)
  have hparam : (4*(m : ℤ)-2)+1 = 4*(m : ℤ)-1 := by ring
  rw [hparam] at hg
  simpa only [show 2*(m-1) = 2*(m-1) by rfl] using hg

#print axioms correctedBinaryLogConcavity_of_residualPC_and_growingSlopeComplement

#print axioms correctedBinaryLogConcavity_of_geometric_and_growingSlopeComplement

end Swarm.BBFM7.GrowingSlopeReduction
