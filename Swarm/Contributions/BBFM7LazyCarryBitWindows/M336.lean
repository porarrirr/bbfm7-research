import Swarm.Contributions.BBFM7LazyCarryBitWindows.M320

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window336 : rangeBits 320 336 1344 2834 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
