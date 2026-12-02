import Swarm.Contributions.BBFM7LazyCarryBitWindows.M240

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window256 : rangeBits 240 256 1024 2306 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
