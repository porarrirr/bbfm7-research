import BBFM7Projected1345To1536Data1392
import BBFM7Projected1345To1536Data1408

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCert1408 : replayBelow finiteCut 8174 6170 16 1392
    p1345To1536ProjectedState1392.mass p1345To1536ProjectedState1392.value = true := by
  decide +kernel

theorem p1345To1536ProjectedEdge1408 :
    sameState (next 8174 6170 16 1392 p1345To1536ProjectedState1392) p1345To1536ProjectedState1408 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
