import Swarm.Contributions.BBFM7LazyCarryCutResume

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

/-- Keep just enough low digits for the next comparison block. The mass
stream remains exact, so reducing the stored modulus never weakens its guard. -/
def project (p N : ℕ) (s : State) : State :=
  let low := clip (p * N)
  ⟨s.mass, ⟨low s.value.root, s.value.cache.map fun e =>
    ⟨low e.word, low e.fixedFactor⟩⟩⟩

private theorem clip_modulus (p N N' x : ℕ) (h : N' ≤ N) :
    clip (p * N') (x % modulus p N) = x % modulus p N' := by
  simpa only [clip_eq, modulus, radix, pow_mul] using
    (Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow (radix p) h))

private theorem project_cache {p N N' r q : ℕ} {es : List Entry}
    (h : N' ≤ N) (hs : CacheRep (radix p) (modulus p N) r q es) :
    CacheRep (radix p) (modulus p N') r q
      (es.map fun e => ⟨clip (p * N') e.word, clip (p * N') e.fixedFactor⟩) := by
  induction es generalizing r q with
  | nil => exact hs
  | cons e es ih =>
    obtain ⟨hw, hf, ht⟩ := hs
    exact ⟨by simpa only [hw] using clip_modulus p N N' (batched r q (radix p)) h,
      by simpa only [hf] using clip_modulus p N N' (factor r (radix p)) h, ih ht⟩

theorem project_rep {p N N' m d : ℕ} {s : State}
    (h : N' ≤ N) (hs : s.Rep p N m d) : (project p N' s).Rep p N' m d := by
  obtain ⟨hm, ⟨hr, hc⟩, hmLen, hvLen⟩ := hs
  exact ⟨hm, ⟨by simp only [project, hr, clip_modulus p N N' _ h],
    project_cache h hc⟩, hmLen, by simp [project, hvLen]⟩

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
