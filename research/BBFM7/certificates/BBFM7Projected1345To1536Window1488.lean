import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1472
import BBFM7Projected1345To1536Data1488

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1488 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1488 16 1472
      p1345To1536ProjectedState1472.mass p1345To1536ProjectedState1472.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1488 : replayBelow finiteCut 8174 6170 16 1472
    p1345To1536ProjectedState1472.mass p1345To1536ProjectedState1472.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1472) p1345To1536ProjectedCheckedLink1488).1

theorem p1345To1536ProjectedEdge1488 :
    sameState (next 8174 6170 16 1472 p1345To1536ProjectedState1472) p1345To1536ProjectedState1488 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1472) p1345To1536ProjectedCheckedLink1488).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
