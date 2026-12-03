import BBFM7Resume2047To2047Data1536
import BBFM7Resume2047To2047Data1632
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition1632 : sameState
    (next 8174 9014 96 1536 p2047To2047State1536) p2047To2047State1632 = true := by
  decide +kernel
#print axioms p2047To2047Transition1632
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
