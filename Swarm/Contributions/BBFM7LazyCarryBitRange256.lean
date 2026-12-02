import Swarm.Contributions.BBFM7LazyCarryBitReplay

namespace Swarm.BBFM7.LazyCarry.BitReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem accept144 : rangeCertificate 128 144 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept160 : rangeCertificate 144 160 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept176 : rangeCertificate 160 176 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept192 : rangeCertificate 176 192 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept208 : rangeCertificate 192 208 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept224 : rangeCertificate 208 224 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept240 : rangeCertificate 224 240 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

private theorem accept256Suffix : rangeCertificate 240 256 1024 2306 9 = true := by
  rw [← rangeBits_eq]
  decide +kernel

/-- The original acceptance for all 128 rows, composed from eight closed
sixteen-row kernel decisions. -/
theorem accept256 : rangeCertificate 128 256 1024 2306 9 = true := by
  have h160 := join_range_checked 128 144 160 1024 2306 9
    (by decide) (by decide) accept144 accept160
  have h192 := join_range_checked 160 176 192 1024 2306 9
    (by decide) (by decide) accept176 accept192
  have h224 := join_range_checked 192 208 224 1024 2306 9
    (by decide) (by decide) accept208 accept224
  have h256 := join_range_checked 224 240 256 1024 2306 9
    (by decide) (by decide) accept240 accept256Suffix
  have hleft := join_range_checked 128 160 192 1024 2306 9
    (by decide) (by decide) h160 h192
  have hright := join_range_checked 192 224 256 1024 2306 9
    (by decide) (by decide) h224 h256
  exact join_range_checked 128 192 256 1024 2306 9
    (by decide) (by decide) hleft hright

theorem source_through513 (n k : ℕ) (hn : 6≤n) (hhi : n≤513) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  by_cases h : n≤257
  · exact source_through257 n k hn h hk
  rw [BinaryCertificate.numB_reduce_half n]
  exact rangeCertificate_sound 128 256 1024 2306 9 (by decide) accept256
    (n/2) k (by omega) (by omega) (by omega) hk

end Swarm.BBFM7.LazyCarry.BitReplay

#print axioms Swarm.BBFM7.LazyCarry.BitReplay.source_through513
