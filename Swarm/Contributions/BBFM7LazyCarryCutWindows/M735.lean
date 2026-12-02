import Swarm.Contributions.BBFM7LazyCarryCutWindows.M727

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem cutWindow735 : rangeBelow finiteCut 727 735 2940 2199 10 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
