# Small-tilt replay: first failing CI frontier of #440

Refs #314, #410, #440. Parent: `9e9c4b95944b9e704f60911b3e71adef6b901b3e` (#440). Verified reference: #410 `ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6`, Research run 46608039804. Main at start: `076a1cd75734ec8b7b2f9411fd373035d2ce6d27`.

## Observed failure and minimal repair

Research run [46605994032](https://github.com/porarrirr/bbfm7-research/actions/runs/46605994032), job 142498794992, failed building the inherited modules:

- DirectedScalarReplay:148,150: reserved token `omit` in the binder of `damp`; the six subsequent unknown-`damp` errors are cascading. Alpha-rename the binder to `omitted`, with no change in executable arithmetic.
- DirectedScalarReplay:322: after `norm_num`, the second conjunct of the fallback proof is `0 ≤ x`, not an exponential inequality. Use the existing rational hypothesis `hx`. The mathematical justification is simply 0 < exp(-x) ≤ 1 for x ≥ 0.
- LiteralHighTail128:583: warning-as-error for unnecessary <;>; use the indicated semicolon instead, preserving the derivative proof.
- DirectedQuadratureSoundness: the same reserved binder occurs in `damp_positive_grid`; alpha-rename it before this module is reached.

Only these three previously unmerged Lean files are changed relative to #440; all are additions relative to main. No acceptance threshold, band endpoints, rounded arithmetic, source law, theorem statement, replay method or protected source is weakened. This is a repair branch for the existing endpoint, not a competing new mathematical route.

## Remaining exact goal

All four replay modules must elaborate and kernel-reduce their 128 cells each. The last band [400,infinity) is needed even when the requested target is limited to mλ < 100000, since the existing checker has no separate finite upper bound in that band. For 0 < λ ≤ 1/8, the continuous parameter reduction and signed Fourier transport in #440 must then actually compile, establishing `actual_small_tilt_gap`, `hlow_margin_small_tilt` and `actual_small_tilt_log_concavity` on the literal numB (2*m) with only the original domain and saddle constraints.

The finite interval for mλ is not a finite set of (m,λ) pairs, since λ can approach zero. The closed pivot/count cells and their soundness lemmas cannot be replaced by a scan of finitely many m.

## Verification and handoff

Local `lean`, `lake`, and `gh` are absent. Direct `git ls-remote https://github.com/porarrirr/bbfm7-research.git HEAD` fails with “Could not resolve host: github.com”. No local compile, kernel replay or axiom audit performed. GitHub connector used for the claim and branch commits. The current repair is uncompiled; the previously failing CI log, not a successful test of the repair, is the evidence. Do not close #314 or merge based on these edits.

Next run `lake build Swarm.Contributions.BBFM7DirectedScalarReplay Swarm.Contributions.BBFM7DirectedQuadratureSoundness Swarm.Contributions.BBFM7LiteralHighTail128`, then `lake build Swarm.Contributions.BBFM7ActualCellMargin` and `python3 scripts/check_research.py --base origin/main`; inspect first real errors and the replay and endpoint axioms. If the repair succeeds, transfer the changes to #440 rather than counting duplicate PRs as progress.
