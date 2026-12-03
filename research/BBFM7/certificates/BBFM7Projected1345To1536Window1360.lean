import BBFM7Projected1345To1536Data1344
import BBFM7Projected1345To1536Data1360

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedCert1360 : replayBelow finiteCut 8174 6170 16 1344
    p1345To1536ProjectedState1344.mass p1345To1536ProjectedState1344.value = true := by
  decide +kernel

theorem p1345To1536ProjectedEdge1360 :
    sameState (next 8174 6170 16 1344 p1345To1536ProjectedState1344) p1345To1536ProjectedState1360 = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
