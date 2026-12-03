import BBFM7Projected1921To2046Data1952
import BBFM7Projected1921To2046Data1968

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert1968 : replayBelow finiteCut 8174 9013 16 1952
    p1921To2046ProjectedState1952.mass p1921To2046ProjectedState1952.value = true := by
  decide +kernel

theorem p1921To2046ProjectedEdge1968 :
    sameState (next 8174 9013 16 1952 p1921To2046ProjectedState1952) p1921To2046ProjectedState1968 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
