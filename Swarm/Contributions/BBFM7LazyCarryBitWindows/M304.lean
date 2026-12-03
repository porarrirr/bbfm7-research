import Swarm.Contributions.BBFM7LazyCarryBitWindows.M288

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window304 : rangeBits 288 304 1216 2578 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
