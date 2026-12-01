import Swarm.Contributions.BBFM7ModularFiniteStream

namespace Swarm.BBFM7.ModularFiniteStream

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Closed modular shift-only replay candidate, extending the #294
m<=64 base. Fixed half-word cutoff is 640+2, and the top layer
is not reached by a carry. No external acceptance premise. -/
theorem acceptance96 : certificate 96 384 642 8=true := by
  decide +kernel

theorem even_through192 (m k : ℕ) (hm : 3≤m) (hhi : m≤96) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 96 384 642 8 (by decide) (by decide) acceptance96 m k hm hhi hk

theorem source_through193 (n k : ℕ) (hn : 6≤n) (hhi : n≤193) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact even_through192 (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.ModularFiniteStream

#print axioms Swarm.BBFM7.ModularFiniteStream.source_through193
