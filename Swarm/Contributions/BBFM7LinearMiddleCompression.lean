import Swarm.Contributions.BBFM7CentralChordInduction
import Swarm.Contributions.BBFM7CubicEdge
import Swarm.Contributions.BBFM7StructuralReduction

open Polynomial
namespace Swarm.BBFM7.LinearMiddleCompression

open Swarm.BBFM7Structural

/-- Interior cubic-middle indices not already discharged by the linear-width
midpoint chord band. Small even parameters are retained explicitly because
that band starts only when the dyadic exponent is at least four. -/
def RemainingCubicMiddleLC : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    2 * m < 16 * (k + 2)^3 →
    (m < 16 ∨ k + 2^(Nat.log 2 m) < BinaryResearch.center (2 * m)) →
    CoefficientLC (numB (2 * m)) k

/-- The cubic edge and the verified linear central band jointly discharge every
strict-interior lower-half index outside `RemainingCubicMiddleLC`. -/
theorem interiorEvenLowerHalfLC_of_remainingCubicMiddle
    (h : RemainingCubicMiddleLC) : InteriorEvenLowerHalfLC := by
  intro m hm k hk hkc
  by_cases hcubic : 16 * (k + 2)^3 ≤ 2 * m
  · exact le_of_lt (Swarm.BBFM7.UniformEdge.cubic_edge (2 * m) k (by omega) hcubic)
  · by_cases hsmall : m < 16
    · exact h m hm k hk hkc (by omega) (Or.inl hsmall)
    · let r : ℕ := Nat.log 2 m
      have hr : 4 ≤ r := by
        dsimp [r]
        apply Nat.le_log_of_pow_le (by decide : 1 < 2)
        norm_num
        omega
      by_cases houtside : k + 2^r < BinaryResearch.center (2 * m)
      · exact h m hm k hk hkc (by omega) (Or.inr houtside)
      · have hm0 : m ≠ 0 := by omega
        have hdiv : (2 * m) / 2 = m := by omega
        have hlo0 := Nat.pow_log_le_self 2 hm0
        have hhi0 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
        have hlo : 2^r ≤ (2 * m) / 2 := by
          dsimp [r]
          rwa [hdiv]
        have hhi : (2 * m) / 2 < 2^(r + 1) := by
          dsimp [r]
          rwa [hdiv]
        exact Swarm.BBFM7.CentralChord.linear_band_lc (2 * m) r k hr hlo hhi
          (by omega) (by omega) (by omega)

/-- The registered conjecture is compressed to the cubic middle after removing
both the uniform cubic edge and the linear-width central band. -/
theorem revisedConjecture7_of_remainingCubicMiddle
    (h : RemainingCubicMiddleLC) : BinaryResearch.CorrectedBinaryLogConcavity :=
  revisedConjecture7_of_interiorEvenLowerHalfLC
    (interiorEvenLowerHalfLC_of_remainingCubicMiddle h)

#print axioms revisedConjecture7_of_remainingCubicMiddle

end Swarm.BBFM7.LinearMiddleCompression
