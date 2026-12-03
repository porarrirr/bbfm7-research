import BBFM7Resume2047To2047Data1728
import BBFM7Resume2047To2047Data1920
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition1920 : sameState
    (next 8174 9014 192 1728
      p2047To2047State1728) p2047To2047State1920 = true := by
  decide +kernel
#print axioms p2047To2047Transition1920
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
