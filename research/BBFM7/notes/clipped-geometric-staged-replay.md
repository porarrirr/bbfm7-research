# Clipped-geometric recurrence repair and staged literal replay

Refs #1, #314, #410, #440, #494, #504, #505, #509. Claim 7312588309.
Base: exact #509 head f5dabc1c8f92483459f330fdea595c40611d9e51.

## Reproducible CI frontier

Research run 46638459055, job 142611056281, is cancelled. The log records
three errors in BBFM7ClippedGeometricLaw.lean: unused binder at line 84,
failed second rewrite of clippedMean at line 118, and failed second
rewrite of clippedSecond at line 127. The same errors occur in #504 run
46637657805/job 142608456534. The actual-source endpoint was not reached.
The #509 log reports DirectedScalarReplay and LiteralHighTail128 built,
and DirectedReplayBand2 built in 1101 seconds. #504 and #503 each built
bands 2 and 1 before cancellation (981+946 and 914+932 seconds respectively).
These are elaboration/build observations, not successful full kernel replay.
The workflow has a 45-minute job limit. Repeating the entire expensive
unfactored decision computation is a separate resource obstacle.

## Mathematical and code changes

Commit 30b0520442ee184206a9c6015ba0c8ac05bb2f36 replaces the two brittle
recursive rewrites by explicit definitional successor equalities and
induction. Writing M_K and T_K for the exact clipped moments,
M_(K+1)=M_K+r^(K+1) and T_(K+1)=T_K+(2K+1)r^(K+1).
Their shift identities follow by induction and ring normalization.
The support, probability comparison and all theorem conclusions remain
unchanged. The unused upper bound binder is retained with an underscore.

Commit adc9205652e5010f7a01a673525818f4c359467e adds proof-level staging
of the identical literal evaluator. The original DirectedScalarReplay
module, cellMargin, cellAccepted, bands, grid, threshold 9/500, physical
interval soundness modules, and #509 actual endpoint are untouched.
marginFromRows is obtained by removing only the first row-list let
binding of margin. margin_eq_fromRows proves their exact equality by
reflexivity; cellAccepted_from_rows transports a closed staged decision
back to the original predicate.

The pivot rows depend only on the two pivot endpoints, not the count
band. Eight independent replay modules provide 128 proposed exact
19-row lists, computed from the literal row formulas using normalized
integer fractions and the same directed expBounds (32 squarings).
Each row-list equality is checked by decide +kernel against the original
row function; data alone supplies no theorem. Each of the four original
band decisions is then proved by decide +kernel with that row list.
pivot_accepted uses eight exact length-16 subintervals to cover all 128
pivot indices. Existing band0_accepted through band3_accepted and
all_cells_accepted keep their original types. There is no unchecked
acceptance bit, changed scalar threshold, new analytic hypothesis, or
alternative bound.

The row reuse is a candidate resource improvement, not a measured
speedup. It may still be insufficient for the CI time limit because the
quadrature computations and isolated kernel replay remain expensive.

## Validation and remaining work

Local lean, lake, elan, and gh are unavailable; git ls-remote fails
because github.com cannot be resolved. The board claim used the connector
equivalent. No local check_research.py, Lean elaboration, kernel audit,
or performance measurement was possible. All new proofs remain
unverified pending exact-head Research CI.

The verified #494 head 6c92d3e3e67363d67f3c6a53c49ac4c81e2924e0/run
46632787101 is reused unchanged. The candidate finite strip
128 <= m*lam < 20000 still requires full verification of the existing
actual source moments, angular transports and final theorems. Next:
inspect the new exact-head run, first confirm ClippedGeometricLaw and
the staged row equalities, then check all_cells_accepted,
hlow_margin_small_tilt, actual_small_tilt_log_concavity and
actual_shift4_small_tilt_lc, including their dependencies and final
axiom audit. Do not merge or close #314 or root #1 unless the acceptance
criterion is met.
