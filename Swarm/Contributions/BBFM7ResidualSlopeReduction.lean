import Swarm.Contributions.BBFM7DoublePC
import Swarm.Contributions.BBFM7GeometricPower
import BBFM.Binary.Results

open Polynomial BinaryResearch

namespace Swarm.BBFM7.ResidualSlopeReduction

/-- The doubled-power-concavity route with its geometric summand supplied by
power-concavity of the preceding first residual.  This isolates the two
remaining all-index obstructions without any terminal claim. -/
theorem revisedConjecture7_of_residualPC_and_slope
    (hres : ∀ m : ℕ, 50 ≤ m →
      PowerConcave (4 * (m : ℤ) - 2) (residual (2 * (m - 1))))
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7DoublePC.correctedBinaryLogConcavity_of_geometric_and_slope
  · intro m hm
    exact Swarm.BBFM7.GeometricPower.doublePC_geometric_of_residual m hm (hres m hm)
  · exact hslope

#print axioms revisedConjecture7_of_residualPC_and_slope

end Swarm.BBFM7.ResidualSlopeReduction
