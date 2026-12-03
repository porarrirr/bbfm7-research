import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1504
import BBFM7Projected1345To1536Data1520

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1520 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1520 16 1504
      p1345To1536ProjectedState1504.mass p1345To1536ProjectedState1504.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1520 : replayBelow finiteCut 8174 6170 16 1504
    p1345To1536ProjectedState1504.mass p1345To1536ProjectedState1504.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1504) p1345To1536ProjectedCheckedLink1520).1

theorem p1345To1536ProjectedEdge1520 :
    sameState (next 8174 6170 16 1504 p1345To1536ProjectedState1504) p1345To1536ProjectedState1520 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1504) p1345To1536ProjectedCheckedLink1520).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
