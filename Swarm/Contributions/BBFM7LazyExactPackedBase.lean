import Swarm.Contributions.BBFM7LazyExactPacked

/-!
A closed candidate for the first nontrivial extension beyond the
previous through-99 source certificate (#46). No externally supplied
digits, acceptance premise, or native shortcut. Await pinned CI.
-/

namespace Swarm.BBFM7.LazyExactPacked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem acceptance64 : certificate 64 256 7=true := by
  decide +kernel

theorem even_through128 (m k : ℕ) (hm : 3≤m) (hhi : m≤64) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 64 256 7 (by decide) acceptance64 m k hm hhi hk

theorem source_through129 (n k : ℕ) (hn : 6≤n) (hhi : n≤129) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact even_through128 (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.LazyExactPacked

#print axioms Swarm.BBFM7.LazyExactPacked.source_through129
