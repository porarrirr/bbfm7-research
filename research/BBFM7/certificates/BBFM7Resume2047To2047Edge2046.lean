import Swarm.Contributions.BBFM7LazyCarrySplit
import BBFM7Resume2047To2047Edge2016
import BBFM7Resume2047TailData
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem transition2046From2016 : sameState
    (next 8174 9014 30 2016 p2047To2047State2016) p2047To2047State2046 = true := by
  decide +kernel

theorem p2047To2047Transition2046 : sameState
    (nextStrict 8174 9014 126 1920 p2047To2047State1920) p2047To2047State2046 = true := by
  have nextAppend (p N n t m : ℕ) (s : State) :
      next p N (n + t) m s = next p N t (m + n) (next p N n m s) := by
    simp only [next, advanceBits_eq, advance_append_checked]
  rw [nextStrict_eq, show (126 : ℕ) = 96 + 30 by rfl, nextAppend, sameState_sound p2047To2047Transition2016]
  exact transition2046From2016

#print axioms p2047To2047Transition2046
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
