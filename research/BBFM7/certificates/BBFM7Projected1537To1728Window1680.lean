import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1537To1728Data1664
import BBFM7Projected1537To1728Data1680

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedCheckedLink1680 :
    checkedLink finiteCut 8174 7226 p1537To1728ProjectedState1680 16 1664
      p1537To1728ProjectedState1664.mass p1537To1728ProjectedState1664.value = true := by
  decide +kernel

theorem p1537To1728ProjectedCert1680 : replayBelow finiteCut 8174 7226 16 1664
    p1537To1728ProjectedState1664.mass p1537To1728ProjectedState1664.value = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1664) p1537To1728ProjectedCheckedLink1680).1

theorem p1537To1728ProjectedEdge1680 :
    sameState (next 8174 7226 16 1664 p1537To1728ProjectedState1664) p1537To1728ProjectedState1680 = true :=
  (checkedLink_parts (s := p1537To1728ProjectedState1664) p1537To1728ProjectedCheckedLink1680).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
