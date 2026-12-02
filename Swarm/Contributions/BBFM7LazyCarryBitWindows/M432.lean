import Swarm.Contributions.BBFM7LazyCarryBitWindows.M424

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window432 : rangeBits 424 432 1728 3602 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
