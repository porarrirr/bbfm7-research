import Swarm.Contributions.BBFM7EdgeReduction
import Swarm.Contributions.BBFM7CubicEdge
import Swarm.Contributions.BBFM7CentralAndGeomPC
import BBFM.Binary.Results

namespace Swarm.BBFM7.SharpenedMiddleReduction

open Swarm.BBFM7Structural

/-- The remaining diagonal middle obstruction after the proved fourth edge,
the uniform cubic edge region, the center, and the two positions beside the
center are removed.  The final inequality is the complement of the cubic
edge range, so this is genuinely a middle-index hypothesis. -/
def SharpenedCubicMiddleLC : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 4 ≤ k →
    k + 2 < BinaryResearch.center (2 * m) →
    2 * m < 16 * (k + 2)^3 →
    CoefficientLC (numB (2 * m)) k

/-- The verified edge, cubic-edge, first central, and second-central results
reduce the fourth-index interior obstruction to the sharpened middle range. -/
theorem interiorEvenLowerHalfLC4_of_sharpenedCubicMiddle
    (h : SharpenedCubicMiddleLC) :
    Swarm.BBFM7.EdgeReduction.InteriorEvenLowerHalfLC4 := by
  intro m hm k hk hkc
  by_cases hcubic : 16 * (k + 2)^3 ≤ 2 * m
  · exact le_of_lt (Swarm.BBFM7.UniformEdge.cubic_edge (2 * m) k (by omega) hcubic)
  · have hm6 : 6 ≤ 2 * m := by omega
    by_cases hsecond : k + 2 = BinaryResearch.center (2 * m)
    · have hsec := (Swarm.BBFM7CentralAndGeomPC.binaryLogConcavitySecondBesideCenter
        (2 * m) hm6).1
      have hkEq : k = BinaryResearch.center (2 * m) - 2 := by omega
      rw [hkEq]
      unfold CoefficientLC
      have hlm : BinaryResearch.center (2 * m) - 2 - 1 =
          BinaryResearch.center (2 * m) - 3 := by omega
      have hlp : BinaryResearch.center (2 * m) - 2 + 1 =
          BinaryResearch.center (2 * m) - 1 := by omega
      rw [hlm, hlp]
      exact hsec
    · exact h m hm k hk (by omega) (by omega)

/-- The fixed conjecture is reduced to strict-interior indices at least four,
at least two positions below the center, and outside the uniform cubic edge
region.  This is a conditional compression, not a terminal claim. -/
theorem revisedConjecture7_of_sharpenedCubicMiddle
    (h : SharpenedCubicMiddleLC) : BBFM.RevisedConjecture7 :=
  Swarm.BBFM7.EdgeReduction.revisedConjecture7_of_interiorEvenLowerHalfLC4
    (interiorEvenLowerHalfLC4_of_sharpenedCubicMiddle h)

#print axioms revisedConjecture7_of_sharpenedCubicMiddle

end Swarm.BBFM7.SharpenedMiddleReduction
