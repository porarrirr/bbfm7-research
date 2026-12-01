import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Finite pilot metadata for the concrete packed replay. The corresponding
closed kernel decision was attempted locally, but even one dense homogeneous
mass group pushed the single-process kernel recheck beyond the memory available
on the worker. This module therefore records only the exact pilot task data;
no acceptance of the group is asserted. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

def tilt4096 : ℕ × List Task := (4096, [(256,0)])

def pilotGroups : List (ℕ × List Task) := [tilt4096]

/-- The singleton pilot task list and witness-numerator label are exact. -/
theorem pilot_coverage :
    pilotGroups.flatMap Prod.snd = [(256,0)] ∧
    (pilotGroups.all fun g => g.2.all fun t => decide (taskTilt t = g.1)) = true := by
  constructor
  · rfl
  · decide +kernel

end Swarm.BBFM7.CentralPackedKernelReplay

#print axioms Swarm.BBFM7.CentralPackedKernelReplay.pilot_coverage
