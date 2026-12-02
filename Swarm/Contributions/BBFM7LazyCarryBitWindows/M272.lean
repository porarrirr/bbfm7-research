import Swarm.Contributions.BBFM7LazyCarryBitReplay

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window272 : rangeBits 256 272 1088 2386 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
