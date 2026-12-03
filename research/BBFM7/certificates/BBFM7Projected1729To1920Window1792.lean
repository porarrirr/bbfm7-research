import BBFM7Projected1729To1920Data1776
import BBFM7Projected1729To1920Data1792

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCert1792 : replayBelow finiteCut 8174 8312 16 1776
    p1729To1920ProjectedState1776.mass p1729To1920ProjectedState1776.value = true := by
  decide +kernel

theorem p1729To1920ProjectedEdge1792 :
    sameState (next 8174 8312 16 1776 p1729To1920ProjectedState1776) p1729To1920ProjectedState1792 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
