import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1440
import BBFM7Projected1345To1536Data1456

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1456 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1456 16 1440
      p1345To1536ProjectedState1440.mass p1345To1536ProjectedState1440.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1456 : replayBelow finiteCut 8174 6170 16 1440
    p1345To1536ProjectedState1440.mass p1345To1536ProjectedState1440.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1440) p1345To1536ProjectedCheckedLink1456).1

theorem p1345To1536ProjectedEdge1456 :
    sameState (next 8174 6170 16 1440 p1345To1536ProjectedState1440) p1345To1536ProjectedState1456 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1440) p1345To1536ProjectedCheckedLink1456).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
