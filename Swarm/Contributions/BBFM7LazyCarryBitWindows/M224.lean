import Swarm.Contributions.BBFM7LazyCarryBitWindows.M208

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window224 : rangeBits 208 224 1024 2306 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
