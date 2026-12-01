import Swarm.Contributions.BBFM7LazyCarrySplit
import Swarm.Contributions.BBFM7LazyCarryExactTree

namespace Swarm.BBFM7.LazyCarry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! Exact independent subranges of the original accept128, not a replacement
with a weaker range or a hypothesis. Separate theorem declarations delimit
the reductions; the aggregate proof only invokes opaque proof terms. -/

theorem splitAccept8 : rangeCertificate 0 8 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept16 : rangeCertificate 8 16 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept24 : rangeCertificate 16 24 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept32 : rangeCertificate 24 32 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept40 : rangeCertificate 32 40 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept48 : rangeCertificate 40 48 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept56 : rangeCertificate 48 56 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept64 : rangeCertificate 56 64 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept72 : rangeCertificate 64 72 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept80 : rangeCertificate 72 80 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept88 : rangeCertificate 80 88 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept96 : rangeCertificate 88 96 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept104 : rangeCertificate 96 104 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept112 : rangeCertificate 104 112 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept120 : rangeCertificate 112 120 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

theorem splitAccept128 : rangeCertificate 120 128 512 1026 8=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel


theorem splitAccept128_combined : rangeCertificate 0 128 512 1026 8=true := by
  have h8 := splitAccept8
  have h16 := join_range_checked 0 8 16 512 1026 8
    (by decide) (by decide) h8 splitAccept16
  have h24 := join_range_checked 0 16 24 512 1026 8
    (by decide) (by decide) h16 splitAccept24
  have h32 := join_range_checked 0 24 32 512 1026 8
    (by decide) (by decide) h24 splitAccept32
  have h40 := join_range_checked 0 32 40 512 1026 8
    (by decide) (by decide) h32 splitAccept40
  have h48 := join_range_checked 0 40 48 512 1026 8
    (by decide) (by decide) h40 splitAccept48
  have h56 := join_range_checked 0 48 56 512 1026 8
    (by decide) (by decide) h48 splitAccept56
  have h64 := join_range_checked 0 56 64 512 1026 8
    (by decide) (by decide) h56 splitAccept64
  have h72 := join_range_checked 0 64 72 512 1026 8
    (by decide) (by decide) h64 splitAccept72
  have h80 := join_range_checked 0 72 80 512 1026 8
    (by decide) (by decide) h72 splitAccept80
  have h88 := join_range_checked 0 80 88 512 1026 8
    (by decide) (by decide) h80 splitAccept88
  have h96 := join_range_checked 0 88 96 512 1026 8
    (by decide) (by decide) h88 splitAccept96
  have h104 := join_range_checked 0 96 104 512 1026 8
    (by decide) (by decide) h96 splitAccept104
  have h112 := join_range_checked 0 104 112 512 1026 8
    (by decide) (by decide) h104 splitAccept112
  have h120 := join_range_checked 0 112 120 512 1026 8
    (by decide) (by decide) h112 splitAccept120
  have h128 := join_range_checked 0 120 128 512 1026 8
    (by decide) (by decide) h120 splitAccept128
  exact h128

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.splitAccept128_combined
