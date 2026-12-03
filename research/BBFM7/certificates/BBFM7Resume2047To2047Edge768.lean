import BBFM7NextPredecoded
import BBFM7Resume2047To2047Data672
import BBFM7Resume2047To2047Data768
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition768 : sameState
    (nextPredecoded 8174 9014 96 672 p2047To2047State672) p2047To2047State768 = true := by
  decide +kernel
#print axioms p2047To2047Transition768
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
