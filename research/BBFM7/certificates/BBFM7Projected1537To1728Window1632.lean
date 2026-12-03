import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1616
import BBFM7Projected1537To1728Data1632

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1632 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1632 16 1616
      p1537To1728ProjectedState1616.mass p1537To1728ProjectedState1616.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1632 : replayBelow finiteCut 8174 7226 16 1616
    p1537To1728ProjectedState1616.mass p1537To1728ProjectedState1616.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1616) p1537To1728ProjectedCheckedLink1632).1

theorem p1537To1728ProjectedEdge1632 :
    sameState (next 8174 7226 16 1616 p1537To1728ProjectedState1616) p1537To1728ProjectedState1632 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1616) p1537To1728ProjectedCheckedLink1632).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
