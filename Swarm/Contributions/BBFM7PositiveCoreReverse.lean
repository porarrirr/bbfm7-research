import Swarm.Contributions.BBFM7PositiveCoreSymmetry
import Swarm.Contributions.BBFM7ReverseBernoulli

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore Swarm.BBFM7.PositiveCoreUniform
open Swarm.BBFM7.PositiveCoreSymmetry Swarm.BBFM7.ReverseBernoulli

namespace Swarm.BBFM7.PositiveCoreReverse

noncomputable section

theorem core_coeff_pos (m k : ℕ) (hm : 2 ≤ m)
    (hk : k ≤ 2 * center (2 * m) - 2) :
    0 < (core m).coeff k := by
  have hc := core_interval m hm
  have hcpos : 0 < center (2 * m) := by rw [center_double]; omega
  have hp : 0 < intCoeff (core m) (k : ℤ) := by
    apply (hc.2.2 (k : ℤ)).mpr
    constructor <;> omega
  rwa [intCoeff_nat] at hp

theorem rawCore_coeff_pos_lower (m k : ℕ) (hm : 2 ≤ m)
    (hk : k ≤ center (2 * m)) :
    0 < (rawCore m).coeff k := by
  have hcpos : 0 < center (2 * m) := by rw [center_double]; omega
  have hc2 : 2 ≤ center (2 * m) := by rw [center_double]; omega
  have hp : 0 < (core m).coeff k := core_coeff_pos m k hm (by omega)
  have hnn0 : 0 ≤ intCoeff (core m) ((k : ℤ) - 1) :=
    intCoeff_nonneg _ (core_nn m) _
  have hnn1 : 0 ≤ intCoeff (core m) ((k : ℤ) - 2) :=
    intCoeff_nonneg _ (core_nn m) _
  have hmain : (intCoeff (core m) (k : ℤ) : ℤ) = (core m).coeff k := by
    rw [intCoeff_nat]
  dsimp [rawCore]
  rw [← intCoeff_nat, double_coeff]
  omega

/-- Reverse Bernoulli transfer for the positive core: the usual variation
budget on `rawCore` gives power-concavity of `halfCore`.  No signed central
residual occurs in this quotient. -/
theorem halfCore_powerConcave_of_variation (m : ℕ) (hm : 2 ≤ m) (p : ℤ)
    (hp : 2 < p)
    (hv : ∀ k : ℕ, 2 * k ≤ 2 * center (2 * m) - 1 →
      VariationBudget p (rawCore m) k) :
    PowerConcave p (halfCore m) := by
  apply pc_of_lower_symmetric p (halfCore m) (2 * center (2 * m) - 1)
    (fun k hk => halfCore_support m k hm hk)
    (fun k hk => halfCore_symmetry m k hm hk)
  intro k hk
  have hcpos : 0 < center (2 * m) := by rw [center_double]; omega
  have hklt : k < center (2 * m) := by omega
  exact polynomial_quotient_pc_at p (rawCore m) (halfCore m)
    (halfCore_mul m) k hp
    (rawCore_coeff_pos_lower m k hm hklt.le)
    (rawCore_coeff_pos_lower m (k + 1) hm (Nat.succ_le_of_lt hklt)).le
    (hv k hk)

/-- The exact asymptotic reverse input at the scale suggested by the
double-power-concavity induction. -/
def PositiveReverseVariationObstruction : Prop :=
  ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 2 * k ≤ 2 * center (2 * m) - 1 →
    VariationBudget (4 * (m : ℤ) - 2) (rawCore m) k

theorem halfCore_doublePC_of_positiveReverseVariation
    (hv : PositiveReverseVariationObstruction) (m : ℕ) (hm : 50 ≤ m) :
    PowerConcave (4 * (m : ℤ) - 2) (halfCore m) :=
  halfCore_powerConcave_of_variation m (by omega) _ (by omega) (hv m hm)

#print axioms halfCore_powerConcave_of_variation
#print axioms halfCore_doublePC_of_positiveReverseVariation

end
end Swarm.BBFM7.PositiveCoreReverse
