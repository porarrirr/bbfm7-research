# Adaptive 305-cell replay and analytic repair

Refs #314, #1, #544, #547, #526, #522, #494. This branch builds on the exact #547 head e16e31595bb1a87767d31d5cc43844ee7c106eec, not on a modified conjecture.

## Evidence and changes

- #544 Research CI run 46664584980, job 142702931862: failed at the directed deficit arithmetic, replay recursion, literal table moments and slab quadrature.
- #547 Research CI run 46664969566, job 142704306105: cancelled. Replay bands 2, 1 and 3 compiled in 539, 730 and 477 seconds respectively; band 0 did not finish. This is not an endpoint verification.
- Repair commit bf3c9e03db8a6cd18b3c9fa4df1d2bf3f501524c: abstract rounded power endpoints in the analytic proof, repair the zero case and doc-comment syntax, make rational/real casts and integral identities explicit, and address the recorded moment and quadrature diagnostics.
- Replay commit 43255a0b4a8ed387fceb6e4fd63fb254687f9b65: keep all 305 adaptive cells (105+84+61+55), with 155 distinct pivot intervals and 19 rows per interval. Use exact rational row and preparation checkpoints and a separate proof of the original acceptance predicate for each cell. The proposed values are witnesses, not axioms: each is compared against the original evaluator by ordinary kernel decision procedures. A reproduced exact G value for the #505 worst cell is 63428697012967586429/10^20. This is an independent arithmetic cross-check, not a Lean proof.
- The scalar evaluator, adaptive cover, threshold, and final endpoint statement from #547 are unchanged. No new moment, acceptance or curvature premise is intended at the endpoint. #494's already verified region is not re-researched.

## Verification status

The standalone Lean queue cannot import Mathlib (batch 9db12448-9ee4-4a5c-8494-2810c9490efa). A separate core-only test of zero cases and ordinary kernel decisions passed (batch f6df51c9-8d93-4456-88b9-4393b2962a63), but that does not validate these Mathlib-dependent modules. The repository toolchain and local checker were unavailable in this session. The full staged evaluator equality, witnesses, analytic repairs, final theorem and runtime improvement are unverified pending Research CI. Do not merge or close #314 on the strength of this note.

Next verification: run the repository Research CI on this exact branch, inspect the first failing file and continue the proof repair without introducing assumptions or changing the cell cover.

## Lean 4.36 replay

The analytic repairs from `916b7d234c49dee242fe6ae7d3f00aa2cb725e15` are
retained. The staged proof bounds the original rational evaluator from below.
Each of the 305 cell lemmas checks the row identity and the preparation,
dominator, damping, low arc, middle arc, reference and final comparisons.
The four bands contain 105, 84, 61 and 55 cells. The adaptive endpoints and
the strict `9/500` test are unchanged.

A one-cell pilot for band 0, index 0, used
`128 ≤ (m : ℝ) * lam ≤ 144` and
`1/2 < lam * 2^pivot ≤ 130/256`. Its literal acceptance and the transport
through all three integral payments to the two neighboring coefficients of
`numB (2*m)` both passed Lean and independent leanchecker replay. This pilot
used the analytic proof sources recorded in `7562e124`.

The full target is `Swarm.BBFM7.ActualCellRateSeam.smallInteriorLC`.
Its binders match the small-interior input of PR #578. The research build
and audit can be reproduced with
`python3 scripts/check_research.py --base origin/main`.
