import Swarm.Contributions.BBFM7ResidualSlopeReduction
import Swarm.Contributions.BBFM7ReverseBernoulli

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.VariationSlopeReduction
open Swarm.BBFM7.ReverseBernoulli

/-- Reverse-Bernoulli variation control of the corrected source suffices for
power-concavity of the first residual itself. -/
theorem residual_pc_of_corrected_variation (m : ℕ) (hm : 5 ≤ m)
    (p : ℤ) (hp : 2 < p)
    (hv : ∀ k : ℕ, 2 * k ≤ 2 * center (2 * m) - 1 →
      VariationBudget p ((1 + X) * residual (2 * m)) k) :
    PowerConcave p (residual (2 * m)) := by
  let R := residual (2 * m)
  let D := 2 * center (2 * m) - 1
  have hshape : HasShape R D := by
    by_cases hsmall : m ≤ 48
    · exact BinaryCertificate.residual_shape_even_le96 m hm hsmall
    · exact (strong_even m (by omega)).residualShape
  have hc : 0 < center (2 * m) := by rw [center_double]; omega
  apply pc_of_lower_symmetric p R D (residual_support _)
    (fun k hk => residual_symmetry _ k hc hk)
  intro k hk
  have hcorr (j : ℕ) : ((1 + X) * R).coeff j =
      intCoeff R j + intCoeff R ((j : ℤ) - 1) := by
    rw [← intCoeff_nat, intCoeff_one_add_X_mul]
  have hxpos : 0 < ((1 + X) * R).coeff k := by
    rw [hcorr, intCoeff_nat]
    exact add_pos_of_pos_of_nonneg
      (residual_coeff_pos_even m hm k (by omega))
      (intCoeff_nonneg R hshape.nonneg _)
  have hypos : 0 ≤ ((1 + X) * R).coeff (k + 1) := by
    rw [hcorr, intCoeff_nat]
    exact add_nonneg (hshape.nonneg _) (intCoeff_nonneg R hshape.nonneg _)
  exact polynomial_quotient_pc_at p ((1 + X) * R) R rfl k hp hxpos hypos (hv k hk)

/-- The two remaining quantitative obstructions after the doubled-PC,
geometric-transfer, and reverse-Bernoulli reductions. -/
def VariationAndSlopeObstructions : Prop :=
  (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
    VariationBudget (4 * (m : ℤ) - 2) ((1 + X) * residual (2 * (m - 1))) k) ∧
  (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
    let A := jump (m - 1) * numB (2 * (m - 1))
    let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
    2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
        (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
      (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1)))

/-- The fixed conjecture follows from corrected-source variation control and
the relative slope-proximity inequality.  This is a reduction, not a terminal
proof. -/
theorem revisedConjecture7_of_variation_and_slope
    (h : VariationAndSlopeObstructions) : BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.ResidualSlopeReduction.revisedConjecture7_of_residualPC_and_slope
  · intro m hm
    have ht : 5 ≤ m - 1 := by omega
    have hp : 2 < 4 * (m : ℤ) - 2 := by omega
    have hresize := residual_pc_of_corrected_variation (m - 1) ht
      (4 * (m : ℤ) - 2) hp (by
        intro k hk
        exact h.1 m hm k (by omega))
    rwa [show 2 * (m - 1) = 2 * (m - 1) by rfl] at hresize
  · exact h.2

#print axioms residual_pc_of_corrected_variation
#print axioms revisedConjecture7_of_variation_and_slope

end Swarm.BBFM7.VariationSlopeReduction
