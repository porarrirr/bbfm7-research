import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1680
import BBFM7Projected1537To1728Data1696

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1696 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1696 16 1680
      p1537To1728ProjectedState1680.mass p1537To1728ProjectedState1680.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1696 : replayBelow finiteCut 8174 7226 16 1680
    p1537To1728ProjectedState1680.mass p1537To1728ProjectedState1680.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1680) p1537To1728ProjectedCheckedLink1696).1

theorem p1537To1728ProjectedEdge1696 :
    sameState (next 8174 7226 16 1680 p1537To1728ProjectedState1680) p1537To1728ProjectedState1696 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1680) p1537To1728ProjectedCheckedLink1696).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
