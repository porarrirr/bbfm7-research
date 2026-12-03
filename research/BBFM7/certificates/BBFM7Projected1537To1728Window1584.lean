import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1568
import BBFM7Projected1537To1728Data1584

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1584 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1584 16 1568
      p1537To1728ProjectedState1568.mass p1537To1728ProjectedState1568.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1584 : replayBelow finiteCut 8174 7226 16 1568
    p1537To1728ProjectedState1568.mass p1537To1728ProjectedState1568.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1568) p1537To1728ProjectedCheckedLink1584).1

theorem p1537To1728ProjectedEdge1584 :
    sameState (next 8174 7226 16 1568 p1537To1728ProjectedState1568) p1537To1728ProjectedState1584 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1568) p1537To1728ProjectedCheckedLink1584).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
