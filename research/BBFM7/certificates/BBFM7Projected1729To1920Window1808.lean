import BBFM7Projected1729To1920Data1792
import BBFM7Projected1729To1920Data1808

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCert1808 : replayBelow finiteCut 8174 8312 16 1792
    p1729To1920ProjectedState1792.mass p1729To1920ProjectedState1792.value = true := by
  decide +kernel

theorem p1729To1920ProjectedEdge1808 :
    sameState (next 8174 8312 16 1792 p1729To1920ProjectedState1792) p1729To1920ProjectedState1808 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
