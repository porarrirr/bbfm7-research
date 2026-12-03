import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1536
import BBFM7Projected1537To1728Data1552

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1552 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1552 16 1536
      p1537To1728ProjectedState1536.mass p1537To1728ProjectedState1536.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1552 : replayBelow finiteCut 8174 7226 16 1536
    p1537To1728ProjectedState1536.mass p1537To1728ProjectedState1536.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1536) p1537To1728ProjectedCheckedLink1552).1

theorem p1537To1728ProjectedEdge1552 :
    sameState (next 8174 7226 16 1536 p1537To1728ProjectedState1536) p1537To1728ProjectedState1552 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1536) p1537To1728ProjectedCheckedLink1552).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
