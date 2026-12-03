import Swarm.Contributions.BBFM7LazyCarryBitWindows.M472

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window480 : rangeBits 472 480 1920 3970 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
