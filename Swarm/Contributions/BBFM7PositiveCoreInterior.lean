import Swarm.Contributions.BBFM7PositiveCoreBoundary

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreInterior

/-- Minimal positive-core interior obstruction.  Cubic-edge positions are
covered unconditionally for both parities; the first two odd edge positions are
also covered unconditionally.  For even centers only the local positive-core LC
inequality remains.  For odd centers only the exact zero-block budget remains. -/
def InteriorObstruction : Prop :=
  (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ, 1 ≤ u → m < 8 * (2*u + 2)^3 →
    (((1 + X)^2 * core m : ℤ[X]).coeff (2*u-1)) *
      (((1 + X)^2 * core m).coeff (2*u+1)) ≤
    (((1 + X)^2 * core m).coeff (2*u))^2) ∧
  (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ, 2 ≤ u → m < 8 * (2*u + 3)^3 →
    let F : ℤ[X] := (1 + X)^2 * core m
    let T : ℤ[X] := zeroBlock (2*m)
    F.coeff (2*u) * T.coeff (2*u+2) +
      F.coeff (2*u+2) * T.coeff (2*u) +
      T.coeff (2*u) * T.coeff (2*u+2) ≤
    F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2))

theorem correctedBinaryLogConcavity_of_interiorObstruction
    (hcore : InteriorObstruction) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm k hk
  by_cases hsmall : m ≤ 49
  · exact Swarm.BBFM7DoublePC.numB_logConcave_le99 (2*m) (by omega) (by omega) k hk
  · have hm50 : 50 ≤ m := by omega
    by_cases hcubic : 16 * (k+2)^3 ≤ 2*m
    · exact (Swarm.BBFM7.UniformEdge.cubic_edge (2*m) k hk hcubic).le
    · let F : ℤ[X] := (1 + X)^2 * core m
      let T : ℤ[X] := zeroBlock (2*m)
      have hFnn : ∀ j, 0 ≤ F.coeff j := by
        intro j
        dsimp [F]
        exact coeff_mul_nonneg _ _ (nn_bin _) (core_nn m) j
      have hTnn : ∀ j, 0 ≤ T.coeff j := by
        intro j
        dsimp [T]
        exact zeroBlock_nn _ _
      by_cases hke : 2 ∣ k
      · obtain ⟨u, rfl⟩ := hke
        have hu : 1 ≤ u := by omega
        have hint : m < 8 * (2*u + 2)^3 := by omega
        rw [show numB (2*m) = F + T by
          dsimp [F,T]
          rw [core_identity]
          ring]
        simp only [coeff_add]
        have hodd1 : T.coeff (2*u-1) = 0 := by
          have hz := Swarm.BBFM7.PositiveCoreExactBudget.zeroBlock_odd_coeff (2*m) (u-1)
          have hi : 2*(u-1)+1 = 2*u-1 := by omega
          dsimp [T]
          rwa [← hi]
        have hodd2 : T.coeff (2*u+1) = 0 := by
          dsimp [T]
          exact Swarm.BBFM7.PositiveCoreExactBudget.zeroBlock_odd_coeff _ _
        rw [hodd1, hodd2, add_zero, add_zero]
        have hlc := hcore.1 m hm50 u hu hint
        have hnon : 0 ≤ 2 * F.coeff (2*u) * T.coeff (2*u) + T.coeff (2*u)^2 := by
          have hf := hFnn (2*u)
          have ht := hTnn (2*u)
          nlinarith only [mul_nonneg hf ht, sq_nonneg (T.coeff (2*u))]
        nlinarith only [hlc, hnon]
      · have hkodd : ∃ u, k = 2*u+1 := by
          use k/2
          omega
        obtain ⟨u, rfl⟩ := hkodd
        by_cases hu2 : u < 2
        · interval_cases u
          · exact numB_first_edge (2*m)
          · exact Swarm.BBFM7.ThirdEdgeMoments.third_edge (2*m) (by omega)
        · have hu : 2 ≤ u := by omega
          have hcubic' : ¬ 16 * (2*u+3)^3 ≤ 2*m := by
            rw [show 2*u+3 = 2*u+1+2 by omega]
            exact hcubic
          have hint : m < 8 * (2*u + 3)^3 := by omega
          rw [show numB (2*m) = F + T by
            dsimp [F,T]
            rw [core_identity]
            ring]
          simp only [coeff_add]
          have hcenterzero : T.coeff (2*u+1) = 0 := by
            dsimp [T]
            exact Swarm.BBFM7.PositiveCoreExactBudget.zeroBlock_odd_coeff _ _
          have hlm : 2*u+1-1 = 2*u := by omega
          have hkp : 2*u+1+1 = 2*u+2 := by omega
          rw [hlm, hkp, hcenterzero, add_zero]
          have hbudget := hcore.2 m hm50 u hu hint
          dsimp only [] at hbudget
          nlinarith only [hbudget]

#print axioms correctedBinaryLogConcavity_of_interiorObstruction

end Swarm.BBFM7.PositiveCoreInterior
