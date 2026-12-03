import BBFM7Projected1729To1920Data1760
import BBFM7Projected1729To1920Data1776

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCert1776 : replayBelow finiteCut 8174 8312 16 1760
    p1729To1920ProjectedState1760.mass p1729To1920ProjectedState1760.value = true := by
  decide +kernel

theorem p1729To1920ProjectedEdge1776 :
    sameState (next 8174 8312 16 1760 p1729To1920ProjectedState1760) p1729To1920ProjectedState1776 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
