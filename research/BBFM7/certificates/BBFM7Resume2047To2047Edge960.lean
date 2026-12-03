import BBFM7Resume2047To2047Data864
import BBFM7Resume2047To2047Data960
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition960 : sameState
    (next 8174 9014 96 864 p2047To2047State864) p2047To2047State960 = true := by
  decide +kernel
#print axioms p2047To2047Transition960
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
