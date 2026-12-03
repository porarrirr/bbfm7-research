import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1552
import BBFM7Projected1537To1728Data1568

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1568 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1568 16 1552
      p1537To1728ProjectedState1552.mass p1537To1728ProjectedState1552.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1568 : replayBelow finiteCut 8174 7226 16 1552
    p1537To1728ProjectedState1552.mass p1537To1728ProjectedState1552.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1552) p1537To1728ProjectedCheckedLink1568).1

theorem p1537To1728ProjectedEdge1568 :
    sameState (next 8174 7226 16 1552 p1537To1728ProjectedState1552) p1537To1728ProjectedState1568 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1552) p1537To1728ProjectedCheckedLink1568).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
