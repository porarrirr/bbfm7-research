import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1729To1920Data1856
import BBFM7Projected1729To1920Data1872

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCheckedLink1872 :
    checkedLink finiteCut 8174 8312 p1729To1920ProjectedState1872 16 1856
      p1729To1920ProjectedState1856.mass p1729To1920ProjectedState1856.value = true := by
  decide +kernel

theorem p1729To1920ProjectedCert1872 : replayBelow finiteCut 8174 8312 16 1856
    p1729To1920ProjectedState1856.mass p1729To1920ProjectedState1856.value = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1856) p1729To1920ProjectedCheckedLink1872).1

theorem p1729To1920ProjectedEdge1872 :
    sameState (next 8174 8312 16 1856 p1729To1920ProjectedState1856) p1729To1920ProjectedState1872 = true :=
  (checkedLink_parts (s := p1729To1920ProjectedState1856) p1729To1920ProjectedCheckedLink1872).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
