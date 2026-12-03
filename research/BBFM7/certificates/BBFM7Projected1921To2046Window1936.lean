import BBFM7Projected1921To2046Data1920
import BBFM7Projected1921To2046Data1936

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedCert1936 : replayBelow finiteCut 8174 9013 16 1920
    p1921To2046ProjectedState1920.mass p1921To2046ProjectedState1920.value = true := by
  decide +kernel

theorem p1921To2046ProjectedEdge1936 :
    sameState (next 8174 9013 16 1920 p1921To2046ProjectedState1920) p1921To2046ProjectedState1936 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
