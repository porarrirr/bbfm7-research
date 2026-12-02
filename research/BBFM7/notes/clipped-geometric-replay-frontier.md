# Clipped-geometric recurrence and literal replay frontier

Refs #1, #314, #410, #440, #494, #504, #505, #509. Claim 7312542043.
Based on exact #509 head f5dabc1c8f92483459f330fdea595c40611d9e51.
Main at scope check: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Reproducible failures

* #509 Research run 46638459055, job 142611056281: source policy passed; build at ClippedGeometricLaw lines 84, 118, 127 failed (unused hr1; failed equation rewrites for clippedMean and clippedSecond). Band2 built in 1101s. Overall run cancelled at the 45-minute job limit before endpoint and kernel replay.
* #504 run 46637657805, job 142608456534: identical three errors. Band2 built in 981s and Band1 in 946s; overall cancelled. These are compilation observations, not successful full Research verification.
* #494 head 6c92d3e3e67363d67f3c6a53c49ac4c81e2924e0, run 46632787101: successful. Its N >= 20000 endpoint is reused unchanged.

## Proof repair

Write M_K and S_K for the finite tail-sum clipped mean and second moment.
For every real r (no convergence assumption), M_(K+1)=M_K+r^(K+1) and
S_(K+1)=S_K+(2K+1)r^(K+1). These are defining equalities. Induction gives
M_(K+1)=r(1+M_K) and S_(K+1)=r(1+2M_K+S_K).
In the inductive step, expand only the outermost recurrence, apply the
induction hypothesis there, and use the two explicit defining equalities
on the other side. The previous unrestricted rewrite consumed the successor
occurrences before the final expansion. Preserve the likelihood-ratio
comparison statement; its upper bound r<=1 is not needed by that proof.
This restores the intended exact clipped first/second moments without
identifying the dependent source lags with independent comparison lags.

## Replay budget

The checker, 512 cell predicates, all band boundaries, directed rounding and
strict 9/500 threshold are byte-for-byte unchanged. Change only proof tactics:
each closed cell first attempts the standard proof-producing call-by-value
decision tactic (bounded cbv steps), with the old kernel reduction as fallback.
This is an attempted performance repair, not a measured speedup. Every
successful branch still emits a kernel-checked proof of the identical
cellAccepted equality. Print axioms for each band to expose partial build
evidence before the final all_cells_accepted declaration. Do not use a
native compiler result or alter the CI policy. See Lean 4.34 release notes
and the Call-by-Value Evaluation section of the Lean tactic reference.

## Verification status

Local lean/lake/elan/gh absent; git ls-remote fails DNS. Board CLI was
emulated using the connector with the exact claim format. No local build,
checker, timing benchmark, or axiom audit. The recurrence repair and
proof-tactic speedup are candidates until exact-head Research passes.
The unchanged downstream endpoint must still compile and be audited:
all_cells_accepted, hlow_margin_small_tilt,
actual_small_tilt_log_concavity and actual_shift4_small_tilt_lc.
If fallback remains too slow, a separate per-cell proof-producing
arithmetic DAG with explicit checked equalities for shared row and reward
intermediates is needed; do not simply extend the timeout in a research PR.
Keep #314 and root #1 open.
