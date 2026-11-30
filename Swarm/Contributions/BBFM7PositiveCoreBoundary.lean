import Swarm.Contributions.BBFM7PositiveCoreHybrid
import Swarm.Contributions.BBFM7ThirdEdgeMoments
import BBFM.Binary.SourceEdge

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreBoundary

/-- At an odd output position, source LC is exactly the positive-core
zero-block budget. -/
theorem oddBudget_of_source_lc (m u : ℕ)
    (h : (numB (2*m)).coeff (2*u) * (numB (2*m)).coeff (2*u+2) ≤
      ((numB (2*m)).coeff (2*u+1))^2) :
    let F : ℤ[X] := (1 + X)^2 * core m
    let T : ℤ[X] := zeroBlock (2*m)
    F.coeff (2*u) * T.coeff (2*u+2) +
      F.coeff (2*u+2) * T.coeff (2*u) +
      T.coeff (2*u) * T.coeff (2*u+2) ≤
    F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2) := by
  let F : ℤ[X] := (1 + X)^2 * core m
  let T : ℤ[X] := zeroBlock (2*m)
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
  rw [hl, hr, hc] at h
  dsimp [F, T] at h ⊢
  nlinarith only [h]

/-- The first two odd edge positions are already unconditional at the terminal
threshold: `k=1` is the first edge and `k=3` is the proved third edge. -/
theorem oddBudget_first_two_edges (m u : ℕ) (hm : 50 ≤ m) (hu : u < 2) :
    let F : ℤ[X] := (1 + X)^2 * core m
    let T : ℤ[X] := zeroBlock (2*m)
    F.coeff (2*u) * T.coeff (2*u+2) +
      F.coeff (2*u+2) * T.coeff (2*u) +
      T.coeff (2*u) * T.coeff (2*u+2) ≤
    F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2) := by
  interval_cases u
  · apply oddBudget_of_source_lc
    exact numB_first_edge (2*m)
  · apply oddBudget_of_source_lc
    exact Swarm.BBFM7.ThirdEdgeMoments.third_edge (2*m) (by omega)

/-- Remaining positive-core problem after the first two odd edges and the whole
cubic edge are removed. -/
def CoreLCAndInteriorOddBudgetFromFiveObstruction : Prop :=
  (∀ m : ℕ, 50 ≤ m → CoeffLogConcave (core m)) ∧
    (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ, 2 ≤ u → m < 8 * (2*u + 3)^3 →
      let F : ℤ[X] := (1 + X)^2 * core m
      let T : ℤ[X] := zeroBlock (2*m)
      F.coeff (2*u) * T.coeff (2*u+2) +
        F.coeff (2*u+2) * T.coeff (2*u) +
        T.coeff (2*u) * T.coeff (2*u+2) ≤
      F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2))

theorem correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudgetFromFive
    (hcore : CoreLCAndInteriorOddBudgetFromFiveObstruction) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7.PositiveCoreHybrid.correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudget
  constructor
  · exact hcore.1
  · intro m hm u hinterior
    by_cases hu : u < 2
    · exact oddBudget_first_two_edges m u hm hu
    · exact hcore.2 m hm u (by omega) hinterior

#print axioms correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudgetFromFive

end Swarm.BBFM7.PositiveCoreBoundary
