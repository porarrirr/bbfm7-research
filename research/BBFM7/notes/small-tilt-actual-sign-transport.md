# Actual-cell sign transport follow-up

Refs #1, #314, #509, #515. Claim 7312768321.
Based on exact #515 head 3b4c00a853c4dc6a1a01431f430721f85793429d; preserve the active Research run 46656310658 rather than cancel it by pushing another head immediately.

Static candidate repairs:
- Derive nonnegativity of the actual third moment using the positive tilt from CellOK, variance positivity and absolute-value powers explicitly. The fourth moment is nonnegative directly from the 3*v^2 branch of fourthCost, without a hidden sign premise.
- Derive physical interval positivity and the square-root rounding input from the rational cell count and the positive actual tilt, not from a tactic expected to discover structure fields.
- Transport the exact base projection from the unchanged literal ledger before casting to real arithmetic. Do not expand the full scalar ledger in the final ring proof.
- Supply the actual cell's rational interval endpoint signs to both high-frequency tail payments and the low-frequency envelope, and the positive variance/count denominator to the Gaussian lattice payment.
- Preserve the moment normalization statement; its unused C4 sign binder remains a positional argument, and the cross coefficient is explicitly nonnegative.

All 512 cell decisions, the scalar evaluator, thresholds, and final actual shift-four theorem are unchanged. No new mathematical assumptions or protected edits.
No local Lean/Lake/gh; direct Git DNS failed. These are source-level proof repairs, not verified compiler results. The existing #515 CI has passed source checks and is building. Keep the staged branch separate while its exact-head result is pending. Do not count any endpoint until the full Research and kernel audit pass. If needed, fast-forward #515 to this commit only after inspecting the existing CI and reconciling its actual diagnostics. Keep #314 open.
