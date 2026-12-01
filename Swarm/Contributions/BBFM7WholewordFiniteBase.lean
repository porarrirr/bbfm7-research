import Swarm.Contributions.BBFM7WholewordFinite

namespace Swarm.BBFM7.WholewordFinite

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Closed kernel-replay candidate, extending #294's checked m≤64.
The full bridge is not inferred from the external GMP result. -/
theorem acceptance96 : certificate 96 384 7=true := by
  decide +kernel

theorem even_through192 (m k : ℕ) (hm : 3≤m) (hhi : m≤96) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 96 384 7 (by decide) acceptance96 m k hm hhi hk

theorem source_through193 (n k : ℕ) (hn : 6≤n) (hhi : n≤193) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact even_through192 (n/2) k (by omega) (by omega)

theorem finite_through4095
    (h : certificate 2047 8192 11=true)
    (n k : ℕ) (hn : 6≤n) (hhi : n≤4095) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact certificate_sound 2047 8192 11 (by decide) h (n/2) k
    (by omega) (by omega) hk

end Swarm.BBFM7.WholewordFinite

#print axioms Swarm.BBFM7.WholewordFinite.source_through193
#print axioms Swarm.BBFM7.WholewordFinite.finite_through4095
