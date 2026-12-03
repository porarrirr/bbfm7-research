import Swarm.Contributions.BBFM7LazyCarryBitWindows.M392

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window400 : rangeBits 392 400 1600 3410 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
