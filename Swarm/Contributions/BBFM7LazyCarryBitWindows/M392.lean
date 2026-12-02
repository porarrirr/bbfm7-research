import Swarm.Contributions.BBFM7LazyCarryBitWindows.M384

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window392 : rangeBits 384 392 1568 3362 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
