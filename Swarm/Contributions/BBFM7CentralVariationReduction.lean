import Swarm.Contributions.BBFM7VariationSlopeReduction
import Swarm.Contributions.BBFM7ResidualCentral
import Swarm.Contributions.BBFM7InductiveResidualReduction
import Swarm.Contributions.BBFM7TerminalObstructionReduction

open Polynomial BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralVariationReduction
open Swarm.BBFM7.ReverseBernoulli Swarm.BBFM7.ResidualCentral
open Swarm.BBFM7.VariationBoundary

/-- Central band or corrected variation gives residual PC. -/
theorem residual_pc_of_central_or_variation (r : ℕ) (hr : 5 ≤ r)
    (p : ℤ) (hp : 2 < p)
    (hv : ∀ k : ℕ, 2 * k ≤ 2 * center (2 * r) - 1 →
      (r < 1024 ∨ center (2*r)-1-k = 0 ∨
        r < 64*((center (2*r)-1-k)+1)^2) →
      VariationBudget p ((1 + X) * residual (2 * r)) k) :
    PowerConcave p (residual (2 * r)) := by
  let R := residual (2 * r)
  let D := 2 * center (2 * r) - 1
  have hshape : HasShape R D := by
    by_cases hsmall : r ≤ 48
    · exact BinaryCertificate.residual_shape_even_le96 r hr hsmall
    · exact (strong_even r (by omega)).residualShape
  have hc : 0 < center (2 * r) := by rw [center_double]; omega
  apply pc_of_lower_symmetric p R D (residual_support _)
    (fun k hk => residual_symmetry _ k hc hk)
  intro k hk
  by_cases hr1024 : 1024 ≤ r
  · by_cases hu : 1 ≤ center (2*r)-1-k
    · by_cases hb : 64*((center (2*r)-1-k)+1)^2 ≤ r
      · exact residual_central_pc_at_index r k p hr1024 (by omega) hu hb
      · have hcorr (j : ℕ) : ((1 + X) * R).coeff j =
            intCoeff R j + intCoeff R ((j : ℤ) - 1) := by
          rw [← intCoeff_nat, intCoeff_one_add_X_mul]
        have hxpos : 0 < ((1 + X) * R).coeff k := by
          rw [hcorr, intCoeff_nat]
          exact add_pos_of_pos_of_nonneg
            (residual_coeff_pos_even r hr k (by omega))
            (intCoeff_nonneg R hshape.nonneg _)
        have hypos : 0 ≤ ((1 + X) * R).coeff (k + 1) := by
          rw [hcorr, intCoeff_nat]
          exact add_nonneg (hshape.nonneg _) (intCoeff_nonneg R hshape.nonneg _)
        exact polynomial_quotient_pc_at p ((1 + X) * R) R rfl k hp hxpos hypos
          (hv k hk (Or.inr (Or.inr (Nat.lt_of_not_ge hb))))
    · have hcorr (j : ℕ) : ((1 + X) * R).coeff j =
          intCoeff R j + intCoeff R ((j : ℤ) - 1) := by
        rw [← intCoeff_nat, intCoeff_one_add_X_mul]
      have hxpos : 0 < ((1 + X) * R).coeff k := by
        rw [hcorr, intCoeff_nat]
        exact add_pos_of_pos_of_nonneg
          (residual_coeff_pos_even r hr k (by omega))
          (intCoeff_nonneg R hshape.nonneg _)
      have hypos : 0 ≤ ((1 + X) * R).coeff (k + 1) := by
        rw [hcorr, intCoeff_nat]
        exact add_nonneg (hshape.nonneg _) (intCoeff_nonneg R hshape.nonneg _)
      have hu0 : center (2*r)-1-k = 0 := by omega
      exact polynomial_quotient_pc_at p ((1 + X) * R) R rfl k hp hxpos hypos
        (hv k hk (Or.inr (Or.inl hu0)))
  · have hcorr (j : ℕ) : ((1 + X) * R).coeff j =
        intCoeff R j + intCoeff R ((j : ℤ) - 1) := by
      rw [← intCoeff_nat, intCoeff_one_add_X_mul]
    have hxpos : 0 < ((1 + X) * R).coeff k := by
      rw [hcorr, intCoeff_nat]
      exact add_pos_of_pos_of_nonneg
        (residual_coeff_pos_even r hr k (by omega))
        (intCoeff_nonneg R hshape.nonneg _)
    have hypos : 0 ≤ ((1 + X) * R).coeff (k + 1) := by
      rw [hcorr, intCoeff_nat]
      exact add_nonneg (hshape.nonneg _) (intCoeff_nonneg R hshape.nonneg _)
    exact polynomial_quotient_pc_at p ((1 + X) * R) R rfl k hp hxpos hypos
      (hv k hk (Or.inl (Nat.lt_of_not_ge hr1024)))

#print axioms residual_pc_of_central_or_variation
/-- Interior negative variation is needed only outside the proved central
residual band.  The preceding even numerator double-PC invariant remains
available as a hypothesis for the remaining transport argument. -/
def OutsideCentralNegativeVariationObstruction : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    PowerConcave (4 * ((m - 1 : ℕ) : ℤ) - 1) (numB (2 * (m - 1))) →
    ∀ k : ℕ, 1 ≤ k →
      2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
      ((m-1) < 1024 ∨ center (2*(m-1))-1-k = 0 ∨
        (m-1) < 64*((center (2*(m-1))-1-k)+1)^2) →
      negVariation (polyGap (4 * (m : ℤ) - 2)
        ((1 + X) * residual (2 * (m - 1)))) k ≤
        polyGap (4 * (m : ℤ) - 2) ((1 + X) * residual (2 * (m - 1))) k

theorem reverseResidualTransfer_of_outsideCentralNegativeVariation
    (hv : OutsideCentralNegativeVariationObstruction) :
    Swarm.BBFM7.InductiveResidualReduction.ReverseResidualTransfer := by
  intro m hm hprev
  have ht : 5 ≤ m - 1 := by omega
  have hp : 2 < 4 * (m : ℤ) - 2 := by omega
  apply residual_pc_of_central_or_variation (m - 1) ht (4 * (m : ℤ) - 2) hp
  intro k hk houtside
  by_cases hk0 : k=0
  · subst k
    exact terminal_variation_budget_zero m hm
  · exact (variationBudget_iff_negVariation _ _ _).mpr
      (hv m hm hprev k (by omega) hk houtside)

#print axioms reverseResidualTransfer_of_outsideCentralNegativeVariation

/-- The current exact terminal reduction: negative variation is required only
outside the unconditional central residual band, together with the explicit
growing-slope complement. -/
theorem correctedBinaryLogConcavity_of_outsideCentralNegativeVariation_and_growingSlopeComplement
    (hv : OutsideCentralNegativeVariationObstruction)
    (hcomp : Swarm.BBFM7.SlopeRatioAssembly.GrowingSlopeComplement) :
    CorrectedBinaryLogConcavity := by
  exact Swarm.BBFM7.TerminalObstructionReduction.correctedBinaryLogConcavity_of_reverseTransfer_and_growingSlopeComplement
    (reverseResidualTransfer_of_outsideCentralNegativeVariation hv) hcomp

#print axioms correctedBinaryLogConcavity_of_outsideCentralNegativeVariation_and_growingSlopeComplement


end Swarm.BBFM7.CentralVariationReduction
