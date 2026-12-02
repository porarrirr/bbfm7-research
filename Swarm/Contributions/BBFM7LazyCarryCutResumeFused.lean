import Swarm.Contributions.BBFM7LazyCarryCutResume

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

/-- Check each center and compare the complete destination state in the same pass. -/
def checkedLink (cutoff : ℕ → ℕ) (p N : ℕ) (target : State) :
    ℕ → ℕ → Stream → Stream → Bool
  | 0, _, mass, value => sameState ⟨mass, value⟩ target
  | n+1, m, mass, value =>
    let mass' := mass.step 1 0 m
    let value' := step p (p*N) m value
    checkBelow p N (cutoff (m+1)) mass'.root value'.root &&
      checkedLink cutoff p N target n (m+1) mass' value'

theorem checkedLink_eq (cutoff : ℕ → ℕ) (p N : ℕ) (s t : State) (n m : ℕ) :
    checkedLink cutoff p N t n m s.mass s.value =
      (replayBelow cutoff p N n m s.mass s.value && sameState (next p N n m s) t) := by
  obtain ⟨mass, value⟩ := s
  induction n generalizing m mass value with
  | zero => rfl
  | succ n ih =>
    simp only [checkedLink, replayBelow, next, advance, advanceBits, ih, Bool.and_assoc]

theorem checkedLink_parts {cutoff : ℕ → ℕ} {p N n m : ℕ} {s t : State}
    (h : checkedLink cutoff p N t n m s.mass s.value = true) :
    replayBelow cutoff p N n m s.mass s.value = true ∧ sameState (next p N n m s) t = true := by
  rw [checkedLink_eq] at h
  exact Bool.and_eq_true_iff.mp h

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
