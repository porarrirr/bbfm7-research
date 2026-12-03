import Swarm.Contributions.BBFM7LazyCarryBitWindows.M368

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window384 : rangeBits 368 384 1536 3330 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
