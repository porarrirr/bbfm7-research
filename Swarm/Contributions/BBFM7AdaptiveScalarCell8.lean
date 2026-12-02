import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalarGuard

set_option maxHeartbeats 1000000 in
theorem accepted8 : Accepted (cell 8) := by
  constructor <;> norm_num [cell, reserveLower, ref4, ref6]

#print axioms accepted8
end Swarm.BBFM7.AdaptiveScalarGuard
