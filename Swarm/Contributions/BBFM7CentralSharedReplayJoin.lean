import Swarm.Contributions.BBFM7CentralSharedReplaySplit

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows CentralWitnessData

/-- Join two checked adjacent intervals for the same witness column. -/
theorem checkTiltRange_join {W n top lo mid hi : ℕ} {ws : Array Witness}
    (left : checkTiltRange W n top lo mid ws = true)
    (right : checkTiltRange W n top (mid + 1) hi ws = true) :
    checkTiltRange W n top lo hi ws = true := by
  obtain ⟨htop, hlo, _, hsize⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp left).1 :
    top < 512 ∧ lo ≤ mid ∧ mid ≤ top ∧ ws.size = top - 255)
  obtain ⟨_, hmid, hhi, _⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp right).1 :
    top < 512 ∧ mid + 1 ≤ hi ∧ hi ≤ top ∧ ws.size = top - 255)
  apply checkTiltRange_of_ranges W n top lo hi ws htop (by omega) hhi hsize
  intro a ha hb
  by_cases h : a ≤ mid
  · exact ⟨lo, mid, ha, h, left⟩
  · exact ⟨mid + 1, hi, by omega, hb, right⟩

#print axioms checkTiltRange_join

end Swarm.BBFM7.CentralSharedReplay
