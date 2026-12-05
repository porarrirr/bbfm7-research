# Moderate-Tilt Unconditional Log-Concavity Closure for `BBFM.RevisedConjecture7`

## Scope and Main Theorem

This note documents the Lean 4 kernel-verified unconditional proof of log-concavity
for `BBFM.Binary.numB (2 * m)` across the entire moderate-tilt regime:

- `2048 ≤ m`
- `(1 / 3 : ℝ) ≤ z ≤ 8 / 9`
- `1 ≤ k`
- `(k : ℝ) = Swarm.BBFM7.OuterEndpoints.moderateShift m z`

Main theorem in `Swarm/Contributions/BBFM7ModerateUnconditionalLC.lean`:

```lean
theorem Swarm.BBFM7.ModerateUnconditionalLC.moderate_unconditional_lc
    (m k : ℕ) (z : ℝ)
    (hm : 2048 ≤ m) (hzl : (1 / 3 : ℝ) ≤ z) (hzu : z ≤ 8 / 9)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) = OuterEndpoints.moderateShift m z) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2
```

No new cell partitions, no independent-lag substitutes, no `sorry`, no custom
axioms, and no `native_decide` are used. The theorem depends only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Proof Architecture

The closure connects the existing PR stack (`#397`, `#534`, `#541`, `#542`) via
five new Lean modules under `Swarm/Contributions/`:

1. **`BBFM7ModerateRationalBounds.lean`**:
   Establishes real-to-rational soundness for the ledger's arithmetic primitives
   (`sl_le_sqrt`, `sqrt_le_su`, `exp_neg_le_expUpper`,
   `intervalIntegral_gauss_le_gaussianI`, `intervalIntegral_gauss_tail_le`,
   `main_gaussian_lower`, `volume_integral_le`).
2. **`BBFM7ModerateCellSoundness.lean`**:
   Proves that every rational upper/lower bound computed in `marginData`
   (`#541`'s 460-cell single-geometric ledger) applies to the literal dependent
   path distribution (`#534`) and real parameters `(m, z)` in that cell:
   `refVariance_bounds`, `referenceCost_le_Qref`, `costList_le_J`,
   `rawReserve_le_reserve`, `momentBudget_sound`, and `pathPayment_expect_le`.
3. **`BBFM7ModerateExteriorTail.lean`**:
   Connects the deterministic high-arc envelope (`BBFM7SourceFourierTail`) and
   retained Gaussian tail to the ledger's exterior tail bound
   (`slabTail_integral_le`, `high_arc_phase_abs_le`, `high_arc_integral_le`,
   `exterior_tail_integral_le`).
4. **`BBFM7ModerateCurvatureIntegral.lean`**:
   Combines `#542`'s signed phase/amplitude/angular-damping bridge
   (`ModerateSignedBridge.actual_source_signed_deterministic`) with the cell
   soundness and exterior tail bounds to prove nonnegativity of the signed
   Fourier curvature integral (`curvature_integral_nonneg_of_marginData`),
   proves `outerMean_eq_refMean` and `moderateShift_eq_refMean_sub` matching
   `OuterEndpoints.moderateShift` (`#397`), and detilts back to `numB (2 * m)`
   (`moderate_cell_lc`).
5. **`BBFM7ModerateUnconditionalLC.lean`**:
   Applies `SingleGeometricLedger.tilt_cell_cover`, `row_band_cover`,
   `allAccepted`, and `accept_spec` across all four bands (`2048..2560`,
   `2560..4096`, `4096..6144`, `6144..∞`) and 460 cells to close
   `moderate_unconditional_lc`.

## Upstream Integration Fixes

During integration of the upstream PR stack (`#397`, `#534`, `#541`, `#542`) on
top of audited `#410`:
- Minor Lean 4.34 compatibility and proof-term fixes were applied in
  `BBFM7SingleGeometricMoments`, `BBFM7SingleGeometricBudget`,
  `BBFM7SingleGeometricSource`, `BBFM7SingleGeometricLedgerCover`,
  `BBFM7ModeratePolarFactors`, `BBFM7ModeratePolarSource`, and
  `BBFM7ModerateSignedBridge` (e.g., `accept_spec` using `rfl` after `cases he`).
- All 460 cells across Bands 0–3 are kernel-checked without `native_decide`.
