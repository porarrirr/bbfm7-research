import Swarm.Contributions.BBFM7LazyCarrySplit
import BBFM7Resume2047To2047Edge1824
import BBFM7Resume2047To2047Data1920
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem transition1920From1824 : sameState
    (next 8174 9014 96 1824 p2047To2047State1824) p2047To2047State1920 = true := by
  decide +kernel

theorem p2047To2047Transition1920 : sameState
    (next 8174 9014 192 1728 p2047To2047State1728) p2047To2047State1920 = true := by
  have nextAppend (p N n t m : ℕ) (s : State) :
      next p N (n + t) m s = next p N t (m + n) (next p N n m s) := by
    simp only [next, advanceBits_eq, advance_append_checked]
  rw [show (192 : ℕ) = 96 + 96 by rfl, nextAppend, sameState_sound p2047To2047Transition1824]
  exact transition1920From1824

#print axioms p2047To2047Transition1920
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
