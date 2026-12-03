import Swarm.Contributions.BBFM7LazyCarryCutResumeStrict

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

def nextPredecoded (p N n m : ℕ) (s : State) : State :=
  ⟨withStream s.mass (advance 1 0 n m),
    withStream s.value (advanceBits p (p*N) n m)⟩

theorem nextPredecoded_eq (p N n m : ℕ) (s : State) :
    nextPredecoded p N n m s = next p N n m s := by
  simp only [nextPredecoded, withStream_eq, next]

theorem predecoded_checkpoint_rep {p N n m d : ℕ} {s t : State}
    (hs : s.Rep p N m d) (hcap : m+n < 2^d)
    (h : sameState (nextPredecoded p N n m s) t = true) : t.Rep p N (m+n) d :=
  checkpoint_rep hs hcap (by rwa [nextPredecoded_eq] at h)

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
