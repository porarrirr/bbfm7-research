import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1729To1920Data1840
import BBFM7Projected1729To1920Data1856

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCheckedLink1856 :
    checkedLink finiteCut 8174 8312 p1729To1920ProjectedState1856 16 1840
      p1729To1920ProjectedState1840.mass p1729To1920ProjectedState1840.value = true := by
  decide +kernel

theorem p1729To1920ProjectedCert1856 : replayBelow finiteCut 8174 8312 16 1840
    p1729To1920ProjectedState1840.mass p1729To1920ProjectedState1840.value = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1840) p1729To1920ProjectedCheckedLink1856).1

theorem p1729To1920ProjectedEdge1856 :
    sameState (next 8174 8312 16 1840 p1729To1920ProjectedState1840) p1729To1920ProjectedState1856 = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1840) p1729To1920ProjectedCheckedLink1856).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
