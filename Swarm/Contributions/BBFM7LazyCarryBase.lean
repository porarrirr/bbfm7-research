import Swarm.Contributions.BBFM7CompactPackedClose128

namespace Swarm.BBFM7.LazyCarry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A concrete closed decision; no certificate hypothesis. -/
theorem accept128 : rangeCertificate 0 128 512 1026 8=true := by
  exact CompactPilot.closed128

theorem source_through257 (n k : ℕ) (hn : 6≤n) (hhi : n≤257) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact rangeCertificate_sound 0 128 512 1026 8 (by decide) accept128
    (n/2) k (by omega) (by omega) (by omega) hk

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.source_through257
