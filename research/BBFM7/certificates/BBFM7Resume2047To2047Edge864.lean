import BBFM7Resume2047To2047Data768
import BBFM7Resume2047To2047Data864
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition864 : sameState
    (next 8174 9014 96 768 p2047To2047State768) p2047To2047State864 = true := by
  decide +kernel
#print axioms p2047To2047Transition864
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
