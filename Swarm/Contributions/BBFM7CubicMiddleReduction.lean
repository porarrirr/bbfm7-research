import Swarm.Contributions.BBFM7StructuralReduction
import Swarm.Contributions.BBFM7CubicEdge

namespace Swarm.BBFM7.CubicMiddleReduction

open Swarm.BBFM7Structural

/-- Interior indices outside the proved cubic edge region. For fixed `k`,
this is only a finite range of even source parameters; asymptotically it is
the middle region `k` larger than order `n^(1/3)`. -/
def CubicMiddleInteriorLC : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    2 * m < 16 * (k + 2)^3 →
    CoefficientLC (numB (2 * m)) k

/-- The cubic edge theorem discharges every strict-interior index outside the
middle region above. -/
theorem interiorEvenLowerHalfLC_of_cubicMiddle (h : CubicMiddleInteriorLC) :
    InteriorEvenLowerHalfLC := by
  intro m hm k hk hkc
  by_cases hcubic : 16 * (k + 2)^3 ≤ 2 * m
  · exact le_of_lt (Swarm.BBFM7.UniformEdge.cubic_edge (2 * m) k (by omega) hcubic)
  · exact h m hm k hk hkc (by omega)

/-- The registered conjecture is reduced to the finite-index/middle region
complement of the uniform cubic edge theorem. -/
theorem revisedConjecture7_of_cubicMiddleInteriorLC
    (h : CubicMiddleInteriorLC) : BinaryResearch.CorrectedBinaryLogConcavity :=
  revisedConjecture7_of_interiorEvenLowerHalfLC
    (interiorEvenLowerHalfLC_of_cubicMiddle h)

end Swarm.BBFM7.CubicMiddleReduction
