import Swarm.Contributions.BBFM7LazyCarryCutWindows.M703

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem cutWindow719 : rangeBelow finiteCut 703 719 2876 2130 10 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
