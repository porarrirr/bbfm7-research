import BBFM7Resume2047To2047Data1920
import BBFM7Resume2047To2047Data2016
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition2016 : sameState
    (next 8174 9014 96 1920 p2047To2047State1920) p2047To2047State2016 = true := by
  decide +kernel

#print axioms p2047To2047Transition2016
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
