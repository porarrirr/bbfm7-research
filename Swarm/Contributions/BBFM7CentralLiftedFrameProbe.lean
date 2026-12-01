import Swarm.Contributions.BBFM7CentralLiftedFrames

/-! Pinned actual terminal witness of coarse row 256 from #362/#367.
This is a closed decision on the lifted table, not an external result.
The module is deliberately separate from the algebraic recurrence.
Its success is to be determined by Research verification. -/

open Swarm.BBFM7.CentralLiftedFrames

namespace Swarm.BBFM7.CentralLiftedFrameProbe

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem row256_last_accepted :
    liftedPrefixChecks 256 2445 543 39659290845
      [361, 361, 362, 363, 364, 364, 365, 366, 367, 367, 368,
       369, 370, 370, 371, 372, 373, 373, 374, 375, 376, 376,
       377, 378, 379, 379, 380, 381, 382, 382, 383, 383, 385] = true := by
  decide +kernel

#print axioms row256_last_accepted

end Swarm.BBFM7.CentralLiftedFrameProbe
