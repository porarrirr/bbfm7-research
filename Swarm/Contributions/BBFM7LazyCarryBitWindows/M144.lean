import Swarm.Contributions.BBFM7LazyCarryBitReplay

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window144 : rangeBits 128 144 1024 2306 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
