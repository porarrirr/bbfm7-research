import BBFM7Resume2047To2047M576
import BBFM7Resume2047To2047Data672
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition672 : sameState
    (next 8174 9014 96 576 p2047To2047State576) p2047To2047State672 = true := by
  decide +kernel
#print axioms p2047To2047Transition672
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
