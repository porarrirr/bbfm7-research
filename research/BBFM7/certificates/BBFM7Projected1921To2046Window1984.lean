import BBFM7Projected1921To2046Data1968
import BBFM7Projected1921To2046Data1984

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert1984 : replayBelow finiteCut 8174 9013 16 1968
    p1921To2046ProjectedState1968.mass p1921To2046ProjectedState1968.value = true := by
  decide +kernel

theorem p1921To2046ProjectedEdge1984 :
    sameState (next 8174 9013 16 1968 p1921To2046ProjectedState1968) p1921To2046ProjectedState1984 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
