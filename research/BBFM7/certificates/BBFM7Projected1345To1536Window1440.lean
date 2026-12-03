import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1424
import BBFM7Projected1345To1536Data1440

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1440 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1440 16 1424
      p1345To1536ProjectedState1424.mass p1345To1536ProjectedState1424.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1440 : replayBelow finiteCut 8174 6170 16 1424
    p1345To1536ProjectedState1424.mass p1345To1536ProjectedState1424.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1424) p1345To1536ProjectedCheckedLink1440).1

theorem p1345To1536ProjectedEdge1440 :
    sameState (next 8174 6170 16 1424 p1345To1536ProjectedState1424) p1345To1536ProjectedState1440 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1424) p1345To1536ProjectedCheckedLink1440).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
