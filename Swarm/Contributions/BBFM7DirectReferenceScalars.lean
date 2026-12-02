import Swarm.Contributions.BBFM7DirectReferenceTransport

/-! Exact scalar arithmetic for the mesh-free moderate-domain estimate.
These are numerical inequalities of rational numbers, not a Fourier
certificate and not the missing integral transport. -/

namespace Swarm.BBFM7.DirectReferenceComparison

set_option maxHeartbeats 2000000

theorem dyadic_reference_tail_start :
    (256:ℚ)*(8/9)^256 < 1/200000^2 ∧
    2*(8/9:ℚ)^256 < 1/4 := by norm_num

theorem explicit_scalar_margin :
    let M : ℚ := 10^11
    let A : ℚ := 9*(32768/M+1/20000000000)+36^2/M+
      (1020/300000+8/200000)^2
    let error : ℚ := 144*A+(148*2880+1225*80640)/M+
      51*24*20^4/M^2
    error < 1/300 ∧ (1/300:ℚ) < 15284/3444525 := by
  norm_num

#print axioms dyadic_reference_tail_start
#print axioms explicit_scalar_margin

end Swarm.BBFM7.DirectReferenceComparison
