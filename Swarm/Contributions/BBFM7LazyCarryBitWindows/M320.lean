import Swarm.Contributions.BBFM7LazyCarryBitWindows.M304

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window320 : rangeBits 304 320 1280 2754 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
