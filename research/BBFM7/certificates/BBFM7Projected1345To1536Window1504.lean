import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1488
import BBFM7Projected1345To1536Data1504

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1504 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1504 16 1488
      p1345To1536ProjectedState1488.mass p1345To1536ProjectedState1488.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1504 : replayBelow finiteCut 8174 6170 16 1488
    p1345To1536ProjectedState1488.mass p1345To1536ProjectedState1488.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1488) p1345To1536ProjectedCheckedLink1504).1

theorem p1345To1536ProjectedEdge1504 :
    sameState (next 8174 6170 16 1488 p1345To1536ProjectedState1488) p1345To1536ProjectedState1504 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1488) p1345To1536ProjectedCheckedLink1504).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
