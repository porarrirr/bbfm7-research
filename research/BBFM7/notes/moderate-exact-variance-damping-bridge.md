# Exact directed moderate variance and deterministic damping

Related: #454, #446, #567, #563, #556, #566, #568, #500.
Claim: https://github.com/porarrirr/bbfm7-research/issues/454#issuecomment-7330287061

## Delta

The original single-geometric ledger has two variance endpoints vl/vu
and the rawReserve/damp expressions. These have to be compared to the
literal source, not to an independently supplied variance or a new rate.
The contribution proves the exact floor-band inequality, row variance
transport, all-depth reference variance transport (using the audited
depth-nine decay), and the exact deterministic angular reserve for each
slab and normalized damp. No upper bound on m is needed. The reserve
takes the minimum of the two Bernoulli alternatives, so its proof does
not assume independence of the carry path.

The two arithmetic modules are checked together against verbatim
relevant original ledger declarations and #567 row_enclosures in the
Lean 4 Compile Queue, batch ef39a550-63de-4743-9040-ee39b1ca2211
(exit code 0). All eight audited theorem prints report only propext,
Classical.choice, Quot.sound. The extracted dependency subset omits
unused moment and cell declarations, so this is not a claim of full
repository or cell replay verification.

The source wrapper identifies varianceSum with the actual refVariance,
instantiates the depth decay theorem from #556, and transports the
actual normalized character product to the literal deterministic rate
using the #410 source path and all-path damping theorems. The wrapper
has not been compiled against the full pinned repository. It includes
axiom audit commands for CI.

## Limits

No protected files changed. Stacked on exact #567 head
ab59e928e5f688d56a38aab5b45a1f4f5c0d0709; no merges or integrations.
The local required verifier could not be run (Lean/Lake/gh absent;
GitHub DNS inaccessible locally). Exact-head Research CI remains
necessary.

This is not a signed curvature or coefficient log-concavity proof.
Remaining seams include the complete source pointwise comparison,
the directed transcendental and exterior integral evaluator,
the 460-cell kernel replay, and transport to exact Fourier inversion.
The active phase-payoff contribution #568 and directed transcendental
claim are intentionally not duplicated. Keep #454, #446 and #1 open.
