import BBFM7Projected1921To2046Data2032

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert2046 : replayBelow finiteCut 8174 9013 14 2032
    p1921To2046ProjectedState2032.mass p1921To2046ProjectedState2032.value = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
