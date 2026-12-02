import Swarm.Contributions.BBFM7LazyCarryCutWindows.M687

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem cutWindow703 : rangeBelow finiteCut 687 703 2812 2060 10 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
