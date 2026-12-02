import Swarm.Contributions.BBFM7LazyCarryBitWindows.M256

namespace Swarm.BBFM7.LazyCarry.BitReplay

private theorem auditedWindow {lo hi p N d : ℕ} (h : rangeBits lo hi p N d = true) :
    rangeCertificate lo hi p N d = true :=
  (rangeBits_eq lo hi p N d).symm.trans h

/-- The original acceptance for all 128 rows, composed from eight closed
sixteen-row kernel decisions. -/
theorem accept256 : rangeCertificate 128 256 1024 2306 9 = true := by
  have h160 := join_range_checked 128 144 160 1024 2306 9
    (by decide) (by decide) (auditedWindow window144) (auditedWindow window160)
  have h192 := join_range_checked 160 176 192 1024 2306 9
    (by decide) (by decide) (auditedWindow window176) (auditedWindow window192)
  have h224 := join_range_checked 192 208 224 1024 2306 9
    (by decide) (by decide) (auditedWindow window208) (auditedWindow window224)
  have h256 := join_range_checked 224 240 256 1024 2306 9
    (by decide) (by decide) (auditedWindow window240) (auditedWindow window256)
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
