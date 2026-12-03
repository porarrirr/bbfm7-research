import BBFM7Projected1921To2046Data1936
import BBFM7Projected1921To2046Data1952

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert1952 : replayBelow finiteCut 8174 9013 16 1936
    p1921To2046ProjectedState1936.mass p1921To2046ProjectedState1936.value = true := by
  decide +kernel

theorem p1921To2046ProjectedEdge1952 :
    sameState (next 8174 9013 16 1936 p1921To2046ProjectedState1936) p1921To2046ProjectedState1952 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
