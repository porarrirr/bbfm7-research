import BBFM7Projected1345To1536Data1376
import BBFM7Projected1345To1536Data1392

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCert1392 : replayBelow finiteCut 8174 6170 16 1376
    p1345To1536ProjectedState1376.mass p1345To1536ProjectedState1376.value = true := by
  decide +kernel

theorem p1345To1536ProjectedEdge1392 :
    sameState (next 8174 6170 16 1376 p1345To1536ProjectedState1376) p1345To1536ProjectedState1392 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
