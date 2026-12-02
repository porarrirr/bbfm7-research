import Swarm.Contributions.BBFM7SingleGeometricLedgerCover
import Swarm.Contributions.BBFM7ModerateCurvatureIntegral

/-!
# Unconditional Moderate-Tilt Log-Concavity for `numB (2 * m)`

Combines the 460-cell four-band single-geometric moment ledger cover
(`Swarm.Contributions.BBFM7SingleGeometricLedgerCover`) with the signed Fourier
curvature integral positivity and detilting theorem
(`Swarm.Contributions.BBFM7ModerateCurvatureIntegral`) to prove unconditional
log-concavity of `numB (2 * m)` across the entire moderate-tilt regime:
- `2048 ≤ m`
- `(1 / 3 : ℝ) ≤ z ≤ 8 / 9`
- `1 ≤ k`
- `(k : ℝ) = OuterEndpoints.moderateShift m z`.
-/

namespace Swarm.BBFM7.ModerateUnconditionalLC

open Swarm.BBFM7.SingleGeometricLedger
open Swarm.BBFM7.ModerateCurvatureIntegral

/-- Unconditional log-concavity of `numB (2 * m)` throughout the moderate-tilt regime
`m ≥ 2048`, `1/3 ≤ z ≤ 8/9`, `k ≥ 1`, `k = OuterEndpoints.moderateShift m z`. -/
theorem moderate_unconditional_lc (m k : ℕ) (z : ℝ)
    (hm : 2048 ≤ m) (hzl : (1 / 3 : ℝ) ≤ z) (hzu : z ≤ 8 / 9)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) = OuterEndpoints.moderateShift m z) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 := by
  rcases tilt_cell_cover z hzl hzu with ⟨c, hc, hzl_c, hzu_c⟩
  have hcl : ((1 / 3 + 5 * (c.l : ℚ) / (9 * 4096) : ℚ) : ℝ) ≤ z := by
    push_cast
    exact hzl_c
  have hcu : z ≤ ((1 / 3 + 5 * (c.u : ℚ) / (9 * 4096) : ℚ) : ℝ) := by
    push_cast
    exact hzu_c
  rcases allAccepted with ⟨h0, h1, h2, h3⟩
  rcases row_band_cover m hm with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩ | hm0
  · rcases accept_spec 2048 (some 2560) c (List.all_eq_true.mp h0 c hc) with ⟨v, hmargin, hv⟩
    exact moderate_cell_lc 2048 m k (some 2560) c v z hmargin (by linarith) hm0 hk1 hm1 hcl hcu hk
  · rcases accept_spec 2560 (some 4096) c (List.all_eq_true.mp h1 c hc) with ⟨v, hmargin, hv⟩
    exact moderate_cell_lc 2560 m k (some 4096) c v z hmargin (by linarith) hm0 hk1 hm1 hcl hcu hk
  · rcases accept_spec 4096 (some 6144) c (List.all_eq_true.mp h2 c hc) with ⟨v, hmargin, hv⟩
    exact moderate_cell_lc 4096 m k (some 6144) c v z hmargin (by linarith) hm0 hk1 hm1 hcl hcu hk
  · rcases accept_spec 6144 none c (List.all_eq_true.mp h3 c hc) with ⟨v, hmargin, hv⟩
    exact moderate_cell_lc 6144 m k none c v z hmargin (by linarith) hm0 hk1 trivial hcl hcu hk

#print axioms moderate_unconditional_lc

end Swarm.BBFM7.ModerateUnconditionalLC
