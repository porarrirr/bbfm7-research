import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1696
import BBFM7Projected1537To1728Data1712

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1712 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1712 16 1696
      p1537To1728ProjectedState1696.mass p1537To1728ProjectedState1696.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1712 : replayBelow finiteCut 8174 7226 16 1696
    p1537To1728ProjectedState1696.mass p1537To1728ProjectedState1696.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1696) p1537To1728ProjectedCheckedLink1712).1

theorem p1537To1728ProjectedEdge1712 :
    sameState (next 8174 7226 16 1696 p1537To1728ProjectedState1696) p1537To1728ProjectedState1712 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1696) p1537To1728ProjectedCheckedLink1712).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
