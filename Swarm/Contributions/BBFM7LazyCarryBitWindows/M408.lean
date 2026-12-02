import Swarm.Contributions.BBFM7LazyCarryBitWindows.M400

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window408 : rangeBits 400 408 1632 3442 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
