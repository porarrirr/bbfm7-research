import Swarm.Contributions.BBFM7LazyCarryBitWindows.M224

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window240 : rangeBits 224 240 1024 2306 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
