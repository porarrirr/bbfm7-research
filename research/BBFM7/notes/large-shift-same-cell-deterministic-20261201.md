# Same-cell deterministic source budgets (2026-12-01)

Task #228, also #442.  This is a separate candidate repair of the deterministic part of #476, based on the Research-verified #508 head a980447b592bcb231278303d9065d8d6a5008c25 (run 46638398501).  It does not modify the verified damping contribution.

* `BBFM7PolarDyadicBudget.lean` is the #476 generic dyadic tail argument with the two first reported CI diagnostics corrected (unnecessary sequencing and the malformed real cast). The earlier failure was run 46623763306.
* `BBFM7PolarContinuousSource.lean` removes dependence on the 32-cell indexing from the source-cost argument. Its bounds apply on any interval 0 <= l <= z <= u <= 1/3, so in particular on the original ten #507 cells with endpoints divided by 288. No new partition or stochastic estimate is introduced.
* The six retained variance rows use the actual floor capacity and the error factor 1-w/2048. The omitted rows use the existing exact geometric dyadic majorant; the total normalized omitted cost is bounded by 10^-12 for arbitrary depth.
* For the cubic and quartic rows, the lower denominator is 1-u*highRatio(l,u,w)*min(4,(w/4)^2). Its positivity is derived for every positive integer w: w=1 uses u/16 <= 1/48; w>=2 uses u^w <= u^2 <= 1/9 and min <= 4. The lower denominator is at most the actual one. Monotone numerator/denominator comparisons give the two upper costs on the same interval.
* The literal source costs are expressed using levelRow, levelTilt, probability, and variance, not independent free moments. The quartic normalization retains the factor two relative to the scalar evaluator's C4 convention.

Candidate declarations: continuous_variance_lower, refVariance_upper, lowerDen_pos, lowerDen_le, angular_rows_cell, continuous_source_budgets.

Verification status: no local Lean/Lake environment; this branch is not kernel-verified until Research CI succeeds. The continuous bounds use exact unrounded interval ratios. The remaining connection to #507's outward-rounded row values and #512's identically specified but separately named cubic/quartic definitions must be checked in Lean. This branch does not assert the final signed Fourier integral or coefficient inequality. #521 handles the two-layer reserve and #519 handles the integral-side diagnostics independently. Do not close #228 or #442 on this contribution alone.
