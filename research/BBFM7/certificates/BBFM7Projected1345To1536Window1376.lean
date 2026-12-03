import BBFM7Projected1345To1536Data1360
import BBFM7Projected1345To1536Data1376

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCert1376 : replayBelow finiteCut 8174 6170 16 1360
    p1345To1536ProjectedState1360.mass p1345To1536ProjectedState1360.value = true := by
  decide +kernel

theorem p1345To1536ProjectedEdge1376 :
    sameState (next 8174 6170 16 1360 p1345To1536ProjectedState1360) p1345To1536ProjectedState1376 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
