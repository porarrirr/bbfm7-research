import Swarm.Contributions.BBFM7LazyCarryBitWindows.M480

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window488 : rangeBits 480 488 1952 4002 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
