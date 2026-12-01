import Swarm.Contributions.BBFM7DyadicRetilt

/-!
First closed kernel-replay candidate: the final prefix for every tilt
of the actual first coarse row. Resource behavior requires CI testing.
The full row and the global acceptance are not asserted here.
-/

open Swarm.BBFM7.DyadicRetilt
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralSourceEnvelope

namespace Swarm.BBFM7.DyadicRetilt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem prefix256_last_closed :
    prefixBlock 256 32 (concreteRow 256) = true := by
  decide +kernel

theorem reference256_last_closed (w : Swarm.BBFM7.CentralWitnessData.Witness)
    (hw : w ∈ concreteRow 256) :
    referenceCheck 256 0 w.n w.B w.R2 (w.modeAt 32) = true :=
  prefixBlock_sound 256 32 _ prefix256_last_closed w hw

end Swarm.BBFM7.DyadicRetilt

#print axioms Swarm.BBFM7.DyadicRetilt.reference256_last_closed
