import Swarm.Contributions.BBFM7LazyCarryCutWindows.M747

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem cutWindow751 : rangeBelow finiteCut 747 751 3004 2268 10 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
