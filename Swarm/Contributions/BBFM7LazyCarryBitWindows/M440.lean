import Swarm.Contributions.BBFM7LazyCarryBitWindows.M432

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window440 : rangeBits 432 440 1760 3634 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
