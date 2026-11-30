import Swarm.Contributions.BBFM7PositiveCoreInterior

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreUniform

noncomputable section

/-- The raw positive residual before removing the two Bernoulli factors. -/
def rawCore (m : ℕ) : ℤ[X] := (1 + X) ^ 2 * core m

/-- The singly smoothed positive core.  This is the input to the ordinary
uniform convolution in the raw positive-core recurrence. -/
def halfCore (m : ℕ) : ℤ[X] := (1 + X) * core m

theorem rawCore_identity (m : ℕ) :
    numB (2 * m) = zeroBlock (2 * m) + rawCore m := by
  rw [rawCore, core_identity]

/-- At the raw residual level, the dilated jump combines with one Bernoulli
factor of the previous raw residual.  The geometric summand is therefore an
ordinary uniform convolution of `halfCore`, not a sparse/dilated convolution. -/
theorem rawCore_recurrence (m : ℕ) :
    rawCore (m + 1) =
      uniform (2 * jumpLength m) * halfCore m +
        (1 + X) ^ (2 * m + 2) * (numB (m + 1)).comp (X ^ 2) := by
  have hu : (1 + X) * jump m = uniform (2 * jumpLength m) := by
    rw [jump_geometric]
    have hgeom : (∑ r ∈ range (jumpLength m), (X : ℤ[X]) ^ (2 * r)) =
        (uniform (jumpLength m)).comp (X ^ 2) := by
      simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
    rw [hgeom, uniform_double]
  dsimp only [rawCore, halfCore]
  rw [core]
  have hfactor : jump m * (1 + X)^2 * core m =
      uniform (2 * jumpLength m) * ((1 + X) * core m) := by
    calc
      jump m * (1 + X)^2 * core m
          = (jump m * (1 + X)) * ((1 + X) * core m) := by ring
      _ = uniform (2 * jumpLength m) * ((1 + X) * core m) := by
        rw [mul_comm (jump m) (1 + X), hu]
  calc
    (1 + X)^2 * (jump m * core m +
        (1 + X)^(2*m) * (numB (m+1)).comp (X^2))
        = jump m * (1 + X)^2 * core m +
          (1 + X)^(2*m+2) * (numB (m+1)).comp (X^2) := by ring
    _ = uniform (2 * jumpLength m) * ((1 + X) * core m) +
          (1 + X)^(2*m+2) * (numB (m+1)).comp (X^2) := by
      rw [hfactor]

#print axioms rawCore_recurrence

end
end Swarm.BBFM7.PositiveCoreUniform
