import Swarm.Contributions.BBFM7StructuralReduction
import Swarm.Contributions.BBFM7SecondEdgePrefix
import Swarm.Contributions.BBFM7ThirdEdgeMoments

open Polynomial

namespace Swarm.BBFM7.EdgeReduction

open Swarm.BBFM7Structural

/-- The interior obstruction after the first three coefficient edges, the
center, and the coefficient adjacent to the center are removed. -/
def InteriorEvenLowerHalfLC4 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 4 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    CoefficientLC (numB (2 * m)) k

/-- The full even lower half follows once local log-concavity is known from
the fourth interior index onward. -/
theorem evenLowerHalfLC_of_interior4 (h : InteriorEvenLowerHalfLC4) :
    EvenLowerHalfLC := by
  intro m hm k hk hklo
  let c := BinaryResearch.center (2 * m)
  have hcge : m ≤ c := by
    dsimp [c]
    rw [BinaryResearch.center_double]
    omega
  have hc1 : 1 ≤ c := by omega
  by_cases hk1 : k = 1
  · subst k
    exact BinaryResearch.numB_first_edge (2 * m)
  · by_cases hk2 : k = 2
    · subst k
      exact Swarm.BBFM7.SecondEdgePrefix.second_edge (2 * m)
    · by_cases hk3 : k = 3
      · subst k
        exact Swarm.BBFM7.ThirdEdgeMoments.third_edge (2 * m) (by omega)
      · by_cases hkc : k = c
        · subst k
          exact coefficientLC_center_of_shape (numB (2 * m)) c hc1
            (BinaryResearch.numB_shape (2 * m) (by omega))
        · by_cases hknext : k + 1 = c
          · have hadj := (BinaryResearch.source_adjacent_to_center_logconcavity_all (2 * m) (by omega)).1
            have hkeq : k = c - 1 := by omega
            rw [hkeq]
            unfold CoefficientLC
            have hlm : c - 1 - 1 = c - 2 := by omega
            have hlp : c - 1 + 1 = c := by omega
            rw [hlm, hlp]
            exact hadj
          · exact h m hm k (by omega) (by omega)

/-- The registered conjecture is reduced to local log-concavity for interior
indices at least four and strictly away from the center. -/
theorem revisedConjecture7_of_interiorEvenLowerHalfLC4
    (h : InteriorEvenLowerHalfLC4) : BinaryResearch.CorrectedBinaryLogConcavity :=
  revisedConjecture7_of_evenLowerHalfLC (evenLowerHalfLC_of_interior4 h)

end Swarm.BBFM7.EdgeReduction
