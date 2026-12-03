import BBFM7Projected1729To1920Data1744
import BBFM7Projected1729To1920Data1760

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCert1760 : replayBelow finiteCut 8174 8312 16 1744
    p1729To1920ProjectedState1744.mass p1729To1920ProjectedState1744.value = true := by
  decide +kernel

theorem p1729To1920ProjectedEdge1760 :
    sameState (next 8174 8312 16 1744 p1729To1920ProjectedState1744) p1729To1920ProjectedState1760 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
