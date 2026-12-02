import Swarm.Contributions.BBFM7DyadicRetilt

/-!
Conditional endpoint for the final prefix of the first coarse row.
The full Boolean computation is not asserted: kernel reduction exceeds
the configured memory budget, so no closed pilot bit is claimed here.
-/

open Swarm.BBFM7.DyadicRetilt
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralSourceEnvelope

namespace Swarm.BBFM7.DyadicRetilt

theorem reference256_last_closed (w : Swarm.BBFM7.CentralWitnessData.Witness)
    (hw : w ∈ concreteRow 256)
    (h : prefixBlock 256 32 (concreteRow 256) = true) :
    referenceCheck 256 0 w.n w.B w.R2 (w.modeAt 32) = true :=
  prefixBlock_sound 256 32 _ h w hw

end Swarm.BBFM7.DyadicRetilt

#print axioms Swarm.BBFM7.DyadicRetilt.reference256_last_closed
