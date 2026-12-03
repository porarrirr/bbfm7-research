import BBFM7Projected1729To1920Data1728
import BBFM7Projected1729To1920Data1744

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCert1744 : replayBelow finiteCut 8174 8312 16 1728
    p1729To1920ProjectedState1728.mass p1729To1920ProjectedState1728.value = true := by
  decide +kernel

theorem p1729To1920ProjectedEdge1744 :
    sameState (next 8174 8312 16 1728 p1729To1920ProjectedState1728) p1729To1920ProjectedState1744 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
