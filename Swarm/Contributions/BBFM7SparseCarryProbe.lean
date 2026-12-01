import Swarm.Contributions.BBFM7SparseCarry

namespace Swarm.BBFM7.SparseCarry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Actual pinned #362/#367 terminal witness for row 256.
The proof is a closed ordinary-kernel decision, not a supplied result. -/
theorem row256_last_sparse : prefixChecks 256 2445 543 39659290845
    [361,361,362,363,364,364,365,366,367,367,368,369,370,370,371,372,
     373,373,374,375,376,376,377,378,379,379,380,381,382,382,383,383,385]
      = true := by
  decide +kernel

#print axioms row256_last_sparse

end Swarm.BBFM7.SparseCarry
