import Swarm.Contributions.BBFM7CentralPackedKernelBlock00
import Swarm.Contributions.BBFM7CentralPackedKernelBlock01
import Swarm.Contributions.BBFM7CentralPackedKernelBlock02
import Swarm.Contributions.BBFM7CentralPackedKernelBlock03
import Swarm.Contributions.BBFM7CentralPackedKernelBlock04
import Swarm.Contributions.BBFM7CentralPackedKernelBlock05
import Swarm.Contributions.BBFM7CentralPackedKernelBlock06
import Swarm.Contributions.BBFM7CentralPackedKernelBlock07
import Swarm.Contributions.BBFM7CentralPackedKernelBlock08
import Swarm.Contributions.BBFM7CentralPackedKernelBlock09
import Swarm.Contributions.BBFM7CentralPackedKernelBlock10
import Swarm.Contributions.BBFM7CentralPackedKernelBlock11
import Swarm.Contributions.BBFM7CentralPackedKernelBlock12
import Swarm.Contributions.BBFM7CentralPackedKernelBlock13
import Swarm.Contributions.BBFM7CentralPackedKernelBlock14
import Swarm.Contributions.BBFM7CentralPackedKernelBlock15
import Swarm.Contributions.BBFM7CentralPackedKernelBlock16
import Swarm.Contributions.BBFM7CentralPackedKernelBlock17
import Swarm.Contributions.BBFM7CentralPackedKernelBlock18
import Swarm.Contributions.BBFM7CentralPackedKernelBlock19
import Swarm.Contributions.BBFM7CentralPackedKernelBlock20
import Swarm.Contributions.BBFM7CentralPackedKernelBlock21
import Swarm.Contributions.BBFM7CentralPackedKernelBlock22
import Swarm.Contributions.BBFM7CentralPackedKernelBlock23
import Swarm.Contributions.BBFM7CentralPackedKernelBlock24
import Swarm.Contributions.BBFM7CentralPackedKernelBlock25
import Swarm.Contributions.BBFM7CentralPackedKernelBlock26
import Swarm.Contributions.BBFM7CentralPackedKernelBlock27
import Swarm.Contributions.BBFM7CentralPackedKernelBlock28
import Swarm.Contributions.BBFM7CentralPackedKernelBlock29
import Swarm.Contributions.BBFM7CentralPackedKernelBlock30
import Swarm.Contributions.BBFM7CentralPackedKernelBlock31
import Swarm.Contributions.BBFM7CentralPackedReference

/-!
All concrete finite packed guard checks are partitioned into separate
declarations. The schedule equality is checked independently of the
coefficient arithmetic, so none of the literal witnesses can be omitted.
The source/guard soundness contract remains a separate theorem obligation.
-/

open Swarm.BBFM7.CentralPackedEngine
open Swarm.BBFM7.CentralConcreteBand

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def concreteSchedule : List (ℕ × List Task) :=
  block00 ++
  block01 ++
  block02 ++
  block03 ++
  block04 ++
  block05 ++
  block06 ++
  block07 ++
  block08 ++
  block09 ++
  block10 ++
  block11 ++
  block12 ++
  block13 ++
  block14 ++
  block15 ++
  block16 ++
  block17 ++
  block18 ++
  block19 ++
  block20 ++
  block21 ++
  block22 ++
  block23 ++
  block24 ++
  block25 ++
  block26 ++
  block27 ++
  block28 ++
  block29 ++
  block30 ++
  block31

/-- This is a finite equality of row and witness indices, not a numerical
curvature computation. It certifies exactly the partition of #362. -/
theorem schedule_eq : schedule 13 0 allTasks = concreteSchedule := by
  decide +kernel

/-- If all the separate kernel computations pass, this declaration proves
the finite packed acceptance without invoking the reference scan. -/
theorem packedFull_true : packedFull = true := by
  unfold packedFull
  rw [schedule_eq]
  simp only [concreteSchedule, List.all_append, block00_accepted, block01_accepted, block02_accepted, block03_accepted, block04_accepted, block05_accepted, block06_accepted, block07_accepted, block08_accepted, block09_accepted, block10_accepted, block11_accepted, block12_accepted, block13_accepted, block14_accepted, block15_accepted, block16_accepted, block17_accepted, block18_accepted, block19_accepted, block20_accepted, block21_accepted, block22_accepted, block23_accepted, block24_accepted, block25_accepted, block26_accepted, block27_accepted, block28_accepted, block29_accepted, block30_accepted, block31_accepted, Bool.true_and]

theorem reference_full_of_sound (hSound : ReplaySound) : fullReplay = true :=
  fullReplay_of_packed hSound packedFull_true

end Swarm.BBFM7.CentralPackedKernelReplay

#print axioms Swarm.BBFM7.CentralPackedKernelReplay.packedFull_true
#print axioms Swarm.BBFM7.CentralPackedKernelReplay.reference_full_of_sound
