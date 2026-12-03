import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1729To1920Data1872
import BBFM7Projected1729To1920Data1888

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCheckedLink1888 :
    checkedLink finiteCut 8174 8312 p1729To1920ProjectedState1888 16 1872
      p1729To1920ProjectedState1872.mass p1729To1920ProjectedState1872.value = true := by
  decide +kernel

theorem p1729To1920ProjectedCert1888 : replayBelow finiteCut 8174 8312 16 1872
    p1729To1920ProjectedState1872.mass p1729To1920ProjectedState1872.value = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1872) p1729To1920ProjectedCheckedLink1888).1

theorem p1729To1920ProjectedEdge1888 :
    sameState (next 8174 8312 16 1872 p1729To1920ProjectedState1872) p1729To1920ProjectedState1888 = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1872) p1729To1920ProjectedCheckedLink1888).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
