import BBFM7Resume2047To2047Data1344
import BBFM7Resume2047To2047Data1536
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition1536 : sameState
    (next 8174 9014 192 1344
      p2047To2047State1344) p2047To2047State1536 = true := by
  decide +kernel
#print axioms p2047To2047Transition1536
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
