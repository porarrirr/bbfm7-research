import Swarm.Contributions.BBFM7HalfPackedReplay

namespace Swarm.BBFM7.HalfPacked

set_option exponentiation.threshold 10000
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Soundness interface for a closed half-packed certificate. The
potentially large kernel replay is separated from the mathematical
transport theorem so an optimized later checker can supply it. -/
theorem even_through256 (h : certificate 128 512 9=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤128) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 128 512 9 (Nat.one_lt_pow (by omega) (by omega)) (by decide) h m k hm hhi hk

theorem source_through257 (h : certificate 128 512 9=true)
    (n k : ℕ) (hn : 6≤n) (hhi : n≤257) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryResearch.numB_even_part n]
  exact even_through256 h (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.HalfPacked

#print axioms Swarm.BBFM7.HalfPacked.source_through257
