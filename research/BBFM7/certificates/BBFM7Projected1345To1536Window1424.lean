import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1408
import BBFM7Projected1345To1536Data1424

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1424 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1424 16 1408
      p1345To1536ProjectedState1408.mass p1345To1536ProjectedState1408.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1424 : replayBelow finiteCut 8174 6170 16 1408
    p1345To1536ProjectedState1408.mass p1345To1536ProjectedState1408.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1408) p1345To1536ProjectedCheckedLink1424).1

theorem p1345To1536ProjectedEdge1424 :
    sameState (next 8174 6170 16 1408 p1345To1536ProjectedState1408) p1345To1536ProjectedState1424 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1408) p1345To1536ProjectedCheckedLink1424).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
