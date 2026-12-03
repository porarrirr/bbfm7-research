import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1729To1920Data1824
import BBFM7Projected1729To1920Data1840

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCheckedLink1840 :
    checkedLink finiteCut 8174 8312 p1729To1920ProjectedState1840 16 1824
      p1729To1920ProjectedState1824.mass p1729To1920ProjectedState1824.value = true := by
  decide +kernel

theorem p1729To1920ProjectedCert1840 : replayBelow finiteCut 8174 8312 16 1824
    p1729To1920ProjectedState1824.mass p1729To1920ProjectedState1824.value = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1824) p1729To1920ProjectedCheckedLink1840).1

theorem p1729To1920ProjectedEdge1840 :
    sameState (next 8174 8312 16 1824 p1729To1920ProjectedState1824) p1729To1920ProjectedState1840 = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1824) p1729To1920ProjectedCheckedLink1840).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
