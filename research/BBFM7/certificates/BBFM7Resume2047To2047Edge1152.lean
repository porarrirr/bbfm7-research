import Swarm.Contributions.BBFM7LazyCarrySplit
import BBFM7Resume2047To2047Edge1056
import BBFM7Resume2047To2047Data1152
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem transition1152From1056 : sameState
    (next 8174 9014 96 1056 p2047To2047State1056) p2047To2047State1152 = true := by
  decide +kernel

theorem p2047To2047Transition1152 : sameState
    (next 8174 9014 192 960 p2047To2047State960) p2047To2047State1152 = true := by
  have nextAppend (p N n t m : ℕ) (s : State) :
      next p N (n + t) m s = next p N t (m + n) (next p N n m s) := by
    simp only [next, advanceBits_eq, advance_append_checked]
  rw [show (192 : ℕ) = 96 + 96 by rfl, nextAppend, sameState_sound p2047To2047Transition1056]
  exact transition1152From1056

#print axioms p2047To2047Transition1152
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
