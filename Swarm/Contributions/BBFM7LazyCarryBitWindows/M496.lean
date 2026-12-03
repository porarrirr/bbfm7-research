import Swarm.Contributions.BBFM7LazyCarryBitWindows.M488

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem window496 : rangeBits 488 496 1984 4050 9 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay
