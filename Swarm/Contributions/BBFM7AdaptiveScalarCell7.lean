import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalarGuard

set_option maxHeartbeats 1000000 in
theorem accepted7 : Accepted (cell 7) := by
  constructor <;> norm_num [cell, reserveLower, ref4, ref6]

#print axioms accepted7
end Swarm.BBFM7.AdaptiveScalarGuard
