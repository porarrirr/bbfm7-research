import Swarm.Contributions.BBFM7LazyCarryCutReplay

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem cutWindow527 : rangeBelow finiteCut 511 527 2108 1346 10 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
