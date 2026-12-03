import BBFM7Resume2047To2047Data1920
import BBFM7Resume2047TailData
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Transition2046 : sameState
    (nextStrict 8174 9014 126 1920
      p2047To2047State1920) p2047To2047State2046 = true := by
  decide +kernel
#print axioms p2047To2047Transition2046
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
