import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalarGuard

set_option maxHeartbeats 1000000 in
theorem accepted6 : Accepted (cell 6) := by
  constructor <;> norm_num [cell, reserveLower, ref4, ref6]

#print axioms accepted6
end Swarm.BBFM7.AdaptiveScalarGuard
