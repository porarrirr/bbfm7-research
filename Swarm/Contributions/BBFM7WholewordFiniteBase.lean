import Swarm.Contributions.BBFM7ModularFiniteStream

namespace Swarm.BBFM7.ModularFiniteStream

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Soundness interface for a closed modular shift-only replay certificate.
The expensive kernel computation is intentionally separated from this
soundness theorem: a later optimized certificate can supply the Boolean
hypothesis without changing the mathematical conclusion. -/
theorem even_through192 (h : certificate 96 384 642 8=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤96) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 96 384 642 8 (by decide) (by decide) h m k hm hhi hk

theorem source_through193 (h : certificate 96 384 642 8=true)
    (n k : ℕ) (hn : 6≤n) (hhi : n≤193) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact even_through192 h (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.ModularFiniteStream

#print axioms Swarm.BBFM7.ModularFiniteStream.source_through193
