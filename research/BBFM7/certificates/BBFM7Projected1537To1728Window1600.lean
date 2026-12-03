import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1584
import BBFM7Projected1537To1728Data1600

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1600 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1600 16 1584
      p1537To1728ProjectedState1584.mass p1537To1728ProjectedState1584.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1600 : replayBelow finiteCut 8174 7226 16 1584
    p1537To1728ProjectedState1584.mass p1537To1728ProjectedState1584.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1584) p1537To1728ProjectedCheckedLink1600).1

theorem p1537To1728ProjectedEdge1600 :
    sameState (next 8174 7226 16 1584 p1537To1728ProjectedState1584) p1537To1728ProjectedState1600 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1584) p1537To1728ProjectedCheckedLink1600).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
