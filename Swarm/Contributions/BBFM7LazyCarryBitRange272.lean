import Swarm.Contributions.BBFM7LazyCarryBitRange256
import Swarm.Contributions.BBFM7LazyCarryBitWindows.M272

namespace Swarm.BBFM7.LazyCarry.BitReplay

/-- A closed bit-slice window proves both the even rows and their odd successors. -/
theorem source_interval_of_window {lo hi p N d : ℕ}
    (hcap : hi < 2^d) (h : rangeBits lo hi p N d = true)
    (n k : ℕ) (hn : 6 ≤ n) (hlo : 2*lo+2 ≤ n) (hhi : n ≤ 2*hi+1)
    (hk : 1 ≤ k) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) ≤ ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact rangeCertificate_sound lo hi p N d hcap ((rangeBits_eq lo hi p N d).symm.trans h)
    (n/2) k (by omega) (by omega) (by omega) hk

theorem source_between514_545 (n k : ℕ) (hlo : 514 ≤ n) (hhi : n ≤ 545) (hk : 1 ≤ k) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) ≤ ((numB n).coeff k)^2 :=
  source_interval_of_window (by decide) window272 n k (by omega) hlo hhi hk

theorem source_through545 (n k : ℕ) (hn : 6 ≤ n) (hhi : n ≤ 545) (hk : 1 ≤ k) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) ≤ ((numB n).coeff k)^2 := by
  by_cases h : n ≤ 513
  · exact source_through513 n k hn h hk
  · exact source_between514_545 n k (by omega) hhi hk

end Swarm.BBFM7.LazyCarry.BitReplay

#print axioms Swarm.BBFM7.LazyCarry.BitReplay.source_through545
