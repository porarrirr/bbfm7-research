import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1632
import BBFM7Projected1537To1728Data1648

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1648 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1648 16 1632
      p1537To1728ProjectedState1632.mass p1537To1728ProjectedState1632.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1648 : replayBelow finiteCut 8174 7226 16 1632
    p1537To1728ProjectedState1632.mass p1537To1728ProjectedState1632.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1632) p1537To1728ProjectedCheckedLink1648).1

theorem p1537To1728ProjectedEdge1648 :
    sameState (next 8174 7226 16 1632 p1537To1728ProjectedState1632) p1537To1728ProjectedState1648 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1632) p1537To1728ProjectedCheckedLink1648).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
