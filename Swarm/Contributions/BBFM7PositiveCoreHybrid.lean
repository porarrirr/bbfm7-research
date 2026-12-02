import Swarm.Contributions.BBFM7PositiveCoreConvolution
import Swarm.Contributions.BBFM7CubicEdge

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreHybrid

/-- In the unconditional cubic edge region, the exact odd-position positive-core
budget is literally a rearrangement of ordinary source LC. -/
theorem oddBudget_of_cubic_edge (m u : ℕ)
    (hm : 8 * (2*u + 3)^3 ≤ m) :
    let F : ℤ[X] := (1 + X)^2 * core m
    let T : ℤ[X] := zeroBlock (2*m)
    F.coeff (2*u) * T.coeff (2*u+2) +
      F.coeff (2*u+2) * T.coeff (2*u) +
      T.coeff (2*u) * T.coeff (2*u+2) ≤
    F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2) := by
  let F : ℤ[X] := (1 + X)^2 * core m
  let T : ℤ[X] := zeroBlock (2*m)
  have hn : 16 * ((2*u + 1) + 2)^3 ≤ 2*m := by
    rw [show 2*u+1+2 = 2*u+3 by omega]
    omega
  have hlt := Swarm.BBFM7.UniformEdge.cubic_edge (2*m) (2*u+1) (by omega) hn
  have hlm : 2*u+1-1 = 2*u := by omega
  have hkp : 2*u+1+1 = 2*u+2 := by omega
  rw [hlm, hkp] at hlt
  have hid := core_identity m
  have hl : (numB (2*m)).coeff (2*u) = T.coeff (2*u) + F.coeff (2*u) := by
    rw [hid]
    simp [F, T, coeff_add, add_comm]
  have hr : (numB (2*m)).coeff (2*u+2) = T.coeff (2*u+2) + F.coeff (2*u+2) := by
    rw [hid]
    simp [F, T, coeff_add, add_comm]
  have hc : (numB (2*m)).coeff (2*u+1) = F.coeff (2*u+1) := by
    rw [hid]
    have hz : T.coeff (2*u+1) = 0 := by
      dsimp [T]
      exact Swarm.BBFM7.PositiveCoreExactBudget.zeroBlock_odd_coeff _ _
    simp [F, T, coeff_add, hz]
  rw [hl, hr, hc] at hlt
  dsimp [F, T] at hlt ⊢
  nlinarith only [hlt.le]

/-- Remaining positive-core problem after the cubic edge is removed:
ordinary core LC plus the exact odd budget only in the cubic-interior region. -/
def CoreLCAndInteriorOddBudgetObstruction : Prop :=
  (∀ m : ℕ, 50 ≤ m → CoeffLogConcave (core m)) ∧
    (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ, m < 8 * (2*u + 3)^3 →
      let F : ℤ[X] := (1 + X)^2 * core m
      let T : ℤ[X] := zeroBlock (2*m)
      F.coeff (2*u) * T.coeff (2*u+2) +
        F.coeff (2*u+2) * T.coeff (2*u) +
        T.coeff (2*u) * T.coeff (2*u+2) ≤
      F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2))

theorem correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudget
    (hcore : CoreLCAndInteriorOddBudgetObstruction) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7.PositiveCoreConvolution.correctedBinaryLogConcavity_of_coreLC_and_oddBudget
  constructor
  · exact hcore.1
  · intro m hm u
    by_cases hcube : 8 * (2*u + 3)^3 ≤ m
    · exact oddBudget_of_cubic_edge m u hcube
    · exact hcore.2 m hm u (by omega)

#print axioms correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudget

end Swarm.BBFM7.PositiveCoreHybrid
