import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1600
import BBFM7Projected1537To1728Data1616

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1616 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1616 16 1600
      p1537To1728ProjectedState1600.mass p1537To1728ProjectedState1600.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1616 : replayBelow finiteCut 8174 7226 16 1600
    p1537To1728ProjectedState1600.mass p1537To1728ProjectedState1600.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1600) p1537To1728ProjectedCheckedLink1616).1

theorem p1537To1728ProjectedEdge1616 :
    sameState (next 8174 7226 16 1600 p1537To1728ProjectedState1600) p1537To1728ProjectedState1616 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1600) p1537To1728ProjectedCheckedLink1616).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
