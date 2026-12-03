import BBFM7Resume2047To2047Data960
import BBFM7Resume2047To2047Data1152
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition1152 : sameState
    (next 8174 9014 192 960 p2047To2047State960) p2047To2047State1152 = true := by
  decide +kernel
#print axioms p2047To2047Transition1152
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
