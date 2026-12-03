import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1729To1920Data1888
import BBFM7Projected1729To1920Data1904

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCheckedLink1904 :
    checkedLink finiteCut 8174 8312 p1729To1920ProjectedState1904 16 1888
      p1729To1920ProjectedState1888.mass p1729To1920ProjectedState1888.value = true := by
  decide +kernel

theorem p1729To1920ProjectedCert1904 : replayBelow finiteCut 8174 8312 16 1888
    p1729To1920ProjectedState1888.mass p1729To1920ProjectedState1888.value = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1888) p1729To1920ProjectedCheckedLink1904).1

theorem p1729To1920ProjectedEdge1904 :
    sameState (next 8174 8312 16 1888 p1729To1920ProjectedState1888) p1729To1920ProjectedState1904 = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1888) p1729To1920ProjectedCheckedLink1904).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
