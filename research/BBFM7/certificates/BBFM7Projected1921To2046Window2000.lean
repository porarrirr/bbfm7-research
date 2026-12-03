import BBFM7Projected1921To2046Data1984
import BBFM7Projected1921To2046Data2000

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert2000 : replayBelow finiteCut 8174 9013 16 1984
    p1921To2046ProjectedState1984.mass p1921To2046ProjectedState1984.value = true := by
  decide +kernel

theorem p1921To2046ProjectedEdge2000 :
    sameState (next 8174 9013 16 1984 p1921To2046ProjectedState1984) p1921To2046ProjectedState2000 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
