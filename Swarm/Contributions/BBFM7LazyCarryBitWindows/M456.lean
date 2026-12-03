import Swarm.Contributions.BBFM7LazyCarryBitWindows.M448

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window456 : rangeBits 448 456 1824 3810 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
