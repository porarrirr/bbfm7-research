import Swarm.Contributions.BBFM7PositiveCoreShape
import Swarm.Contributions.BBFM7PositiveCoreReverse
import BBFM.Binary.LogConcavity.UniformPowerPolynomial
import BBFM.Binary.UniformProducts

open Polynomial Finset BinaryResearch BinaryShape BinaryUniformPower
open Swarm.BBFM7.PositiveCore Swarm.BBFM7.PositiveCoreUniform
open Swarm.BBFM7.PositiveCoreShape Swarm.BBFM7.PositiveCoreReverse

namespace Swarm.BBFM7.PositiveCoreGeometric

noncomputable section

theorem halfCore_coeff_zero_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < (halfCore m).coeff 0 := by
  rw [halfCore, Polynomial.mul_coeff_zero]
  simp only [coeff_add, coeff_one, coeff_X]
  norm_num
  exact core_coeff_pos m 0 hm (by omega)

/-- The geometric half of the raw positive-core recurrence is an ordinary
uniform convolution.  Once the positive reverse-variation obstruction is
proved, its power-concavity follows immediately from the now-unconditional
positive-core shape. -/
theorem geometric_uniform_powerConcave_of_positiveReverseVariation
    (hv : PositiveReverseVariationObstruction) (m : ℕ) (hm : 50 ≤ m) :
    PowerConcave (4 * (m : ℤ) - 1)
      (uniform (2 * jumpLength m) * halfCore m) := by
  have hpc0 := halfCore_doublePC_of_positiveReverseVariation hv m hm
  have hpc := uniform_preserves_powerConcave (halfCore m)
    (2 * center (2 * m) - 1) (2 * jumpLength m) (4 * (m : ℤ) - 2)
    (by omega) (by have := jumpLength_pos m; omega)
    (halfCore_shape m (by omega)) (halfCore_coeff_zero_pos m (by omega)) hpc0
  rw [mul_comm (uniform (2 * jumpLength m)) (halfCore m)]
  have hp : 4 * (m : ℤ) - 2 + 1 = 4 * (m : ℤ) - 1 := by ring
  rw [← hp]
  exact hpc

/-- Shape of the same geometric uniform summand at the exact degree of
`rawCore (m+1)`.  This is unconditional. -/
theorem geometric_uniform_shape (m : ℕ) (hm : 2 ≤ m) :
    HasShape (uniform (2 * jumpLength m) * halfCore m)
      (2 * center (2 * (m + 1))) := by
  have h := uniform_product_shape (halfCore m) (2 * center (2 * m) - 1)
    (2 * jumpLength m) (by have := jumpLength_pos m; omega)
    (halfCore_shape m (by omega)) (halfCore_coeff_zero_pos m hm)
  rw [mul_comm] at h
  have hc0 := center_step m
  have hc : center (2 * (m + 1)) + 1 = center (2 * m) + jumpLength m := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    exact hc0
  have hcpos : 0 < center (2 * m) := by rw [center_double]; omega
  have hj := jumpLength_pos m
  have hdeg : 2 * center (2 * m) - 1 + 2 * jumpLength m - 1 =
      2 * center (2 * (m + 1)) := by omega
  rw [hdeg] at h
  exact h

#print axioms geometric_uniform_shape
#print axioms geometric_uniform_powerConcave_of_positiveReverseVariation

end
end Swarm.BBFM7.PositiveCoreGeometric
