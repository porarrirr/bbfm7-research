# Small-tilt clipped recurrence and actual sign transport

Refs #1, #314, #410, #440, #494, #504, #505, #509; claim 7312527785.
Parent: exact #509 head f5dabc1c8f92483459f330fdea595c40611d9e51.
Main checked at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Delta

- Reproducible CI frontier: #509 Research 46638459055, job 142611056281, reports errors on lines 84, 118, 127 of BBFM7ClippedGeometricLaw. The same errors occur in #504 run 46637657805/job 142608456534. Explicit one-step definitional recurrences replace ambiguous recursive rewrites, with algebraic induction for the first and second clipped moments. The likelihood-ratio proof explicitly references its original hypotheses. Commit 4915f5898d1cbd3600bd364a1c4bb81a7800bd93.
- Distinct downstream repairs in BBFM7ActualCellRates: positivity of the physical scale and of the cubic-moment argument now follows explicitly from CellOK.lpos, rather than expecting positivity to discover a projection of a structured hypothesis. Fourth-moment nonnegativity uses its unconditional lemma. Commit 6ed34f47ab4dee85f9830323d213aa446d1e8759.
- BBFM7ActualCellMargin: remove the nonnegative V^(3/2) factor from strict actualGap positivity by a local elementary contradiction (negative/zero residual times a nonnegative scale cannot be positive). The unscaled signed integral is the same actual source quantity and the hlow_margin_small_tilt statement is unchanged. Commit f6bd49e617b0d8e02f74b0566e0889e90b91e931.

All 512 cells, literal scalar evaluator, acceptance test, physical inequalities, and shift-four endpoint are unchanged. The checked #494 and #410 files are byte-identical to the parent. No new assumptions or proof shortcuts.

## Independent CI resource obstacle

The job timeout in the protected Research workflow is 45 minutes with LEAN_NUM_THREADS=1. #509 built Band2 in 1101 seconds; #504 built Band2 in 981 seconds and Band1 in 946 seconds, before cancellation. These are successful individual elaborations of ordinary decide +kernel replay, not a complete all_cells_accepted or leanchecker audit. The four-band replay and audit have not fit into the existing limit in those runs. #505's independent exact rational reserve remains diagnostic. #513 and #515 were submitted concurrently; #515 attempts decide_cbv acceleration. Do not count overlapping repairs twice or integrate duplicate modules.

No local lean/lake/elan/gh; direct GitHub DNS failed. Mandatory local check_research.py and axiom audit could not run. These are unverified static repair candidates, not a completed proof. The actual integral transport downstream of ClippedGeometricLaw and the full 512-cell kernel replay remain to be verified.

Next: inspect the new exact-head CI and #515's independent performance experiment, then address the first new actual-source error. Require all_cells_accepted, hlow_margin_small_tilt, actual_small_tilt_log_concavity, actual_shift4_small_tilt_lc and full Research verification before crediting the remaining strip. Keep #314 and #1 open.
