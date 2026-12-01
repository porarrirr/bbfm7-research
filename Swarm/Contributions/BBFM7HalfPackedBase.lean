import Swarm.Contributions.BBFM7HalfPackedReplay

namespace Swarm.BBFM7.HalfPacked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Closed candidate extending the finite prefix past the audited
through-129 result of #294. Uses only ordinary kernel reduction. -/
theorem acceptance128 : certificate 128 512 9=true := by
  decide +kernel

theorem even_through256 (m k : ℕ) (hm : 3≤m) (hhi : m≤128) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 128 512 9 (by decide) (by decide) acceptance128 m k hm hhi hk

theorem source_through257 (n k : ℕ) (hn : 6≤n) (hhi : n≤257) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryResearch.numB_even_part n]
  exact even_through256 (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.HalfPacked

#print axioms Swarm.BBFM7.HalfPacked.source_through257
