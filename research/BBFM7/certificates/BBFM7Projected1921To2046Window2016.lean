import BBFM7Projected1921To2046Data2000
import BBFM7Projected1921To2046Data2016

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert2016 : replayBelow finiteCut 8174 9013 16 2000
    p1921To2046ProjectedState2000.mass p1921To2046ProjectedState2000.value = true := by
  decide +kernel

theorem p1921To2046ProjectedEdge2016 :
    sameState (next 8174 9013 16 2000 p1921To2046ProjectedState2000) p1921To2046ProjectedState2016 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
