import BBFM7LazyCarryCutResumeFused
import BBFM7Projected1345To1536Data1456
import BBFM7Projected1345To1536Data1472

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCheckedLink1472 :
    checkedLink finiteCut 8174 6170 p1345To1536ProjectedState1472 16 1456
      p1345To1536ProjectedState1456.mass p1345To1536ProjectedState1456.value = true := by
  decide +kernel

theorem p1345To1536ProjectedCert1472 : replayBelow finiteCut 8174 6170 16 1456
    p1345To1536ProjectedState1456.mass p1345To1536ProjectedState1456.value = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1456) p1345To1536ProjectedCheckedLink1472).1

theorem p1345To1536ProjectedEdge1472 :
    sameState (next 8174 6170 16 1456 p1345To1536ProjectedState1456) p1345To1536ProjectedState1472 = true :=
  (checkedLink_parts (s := p1345To1536ProjectedState1456) p1345To1536ProjectedCheckedLink1472).2

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
