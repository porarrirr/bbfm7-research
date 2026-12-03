import Swarm.Contributions.BBFM7LazyCarryBitWindows.M440

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window448 : rangeBits 440 448 1792 3778 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
