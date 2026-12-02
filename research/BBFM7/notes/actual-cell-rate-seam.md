# Actual cell rate and small-tilt seam (candidate)

Refs #1, #314, #410, #440, #438, #494, #502, #504, #505. Claim 7309898042.

Base candidate: #504 exact head ed4395e3528d0698868e2680e5a4d05e5c3a7612, including the six SlabSourceBounds repairs from the failed #502 Research run 46635231176. Do not treat that head as verified.

## Delta

- BBFM7ActualCellRates: explicit count branch denominators and signs of B3/B4 from the actual moment bounds, explicit sign proofs for normalized coefficients, and an algebraic fourth-order transport, without changing the theorem type or rate constants (c3eff0f8c115b73c044ba1f79dd5cb063400a203).
- BBFM7ActualCellMargin: use a named rational expression for the low-arc ledger and its outward-rounding inequality; prove the exact real normalization identity without a metavariable for the upper endpoint (e5ed2b12e2362edc04f98a4a7c170c23496ac01e).
- Reuse verbatim three #494 source modules from 6c92d3e3e67363d67f3c6a53c49ac4c81e2924e0, Research run 46632787101 success. Their endpoint unconditional_outer_lc_20k has the same actual numB conclusion, and applies to shift 4 with no added curvature hypothesis.
- BBFM7ActualCellRateSeam.actual_shift4_small_tilt_lc partitions the literal integer saddle into [128,20000), [20000,100000), [100000,infinity); the latter two branches call #494 and #410 respectively. It imports the unchanged scalar decision and physical integral dependency chain via ActualCellMargin.
- The 512-cell evaluator, acceptance threshold 9/500 and band coverage are unchanged. #505 independently reproduced all exact rational margins but is not kernel evidence.

## Remaining validation

No local Lean, Lake, elan or gh is installed in this execution environment and direct GitHub DNS failed. The local checker and audit therefore could not run. All changes to the finite proof are static repair candidates. The complete finite region is not established until the full Research verification passes on the exact candidate head and the endpoint dependencies are audited. The seam proof also remains unverified. No numerical reserve or acceptance bit is assumed in a new theorem parameter. No change to protected files.

Next: inspect exact-head Research verification; address the first genuine failures in the literal replay and analytic integral transports. Require successful checks of all_cells_accepted, hlow_margin_small_tilt, actual_small_tilt_log_concavity, and actual_shift4_small_tilt_lc before handing the seam to #438. Keep #314 open.
