import Swarm.Contributions.BBFM7LazyCarryBitWindows.M408

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window416 : rangeBits 408 416 1664 3522 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
