# Double power-concavity: residual transfer and block structure

Branch: `t3/bbfm7-doublepc-structure-v2`

## Relation to integrated work

While this investigation was in progress, `main` integrated the public draft-branch developments formerly in PR #52 (`agent/gemini-bbfm7-terminal`) and PR #63 (`agent/chatgpt-bbfm7-large-edge-obstruction`), together with the residual/slope reduction.  This branch therefore no longer duplicates those modules.  It builds directly on the integrated `BBFM7DoublePC`, `BBFM7GeometricPower`, and `BBFM7ResidualSlopeReduction` modules.  The new structural assembly is in `Swarm/Contributions/BBFM7DoublePCStructure.lean`.

## New structural facts

Let

```text
A_m = jump (m-1) * numB (2*(m-1)),
B_m = (1+X)^(2*m) * (numB m).comp (X^2).
```

The new module records the exact source-block identities

```text
A_m = sum_{i=0}^{m-1} sourceBlock m i,
B_m = sourceBlock m m.
```

Since `sourceBlock_mono` gives coefficientwise monotonicity of the unrolled blocks,
every lower block is coefficientwise at most the top block and consequently

```text
A_m.coeff k <= m * B_m.coeff k.
```

This is a genuine aggregate mass comparison.  It is not enough for the mixed slope inequality:
the obstruction is synchronization of adjacent logarithmic slopes, not total mass.

The center case of the slope-proximity obligation is unconditional.  Reflection forces the two
slope-discrepancy factors to have opposite signs, while the right side is nonnegative by the
automatic central log-concavity of a shaped polynomial.  Hence the remaining slope obligation is
strictly interior:

```text
1 <= k < center (2*m).
```

## Exact remaining quantitative inputs

The integrated theorem `revisedConjecture7_of_residualPC_and_slope` already reduces the terminal
proposition to a first-residual PC input and slope synchronization through the center.  The new theorem
`revisedConjecture7_of_residualPC_and_strictSlope` sharpens that reduction by discharging the center case,
leaving the following two inputs for every `m >= 50`:

1. first-residual power concavity

   ```text
   PowerConcave (4*(m:Z)-2) (residual (2*(m-1)))
   ```

2. strict-interior slope synchronization, for `1 <= k < center (2*m)`,

   ```text
   2 * (A_{k-1} B_k - B_{k-1} A_k) * (B_{k+1} A_k - A_{k+1} B_k)
     <= A_k^2 * (B_k^2 - B_{k-1} B_{k+1})
   ```

   where `A_j = A_m.coeff j` and `B_j = B_m.coeff j`.

The first input is weaker than the original geometric-source obligation in the DoublePC route: the
new transfer theorem raises the parameter by exactly one when passing through the sparse uniform
jump factor.  Thus it suffices to control the previous first residual at `4m-2`; no second residual
or pairwise mixed-defect closure is needed for that step.

## Computational orientation

Small exact scans reproduce the qualitative regime reported in prior PRs: below the center the two
cross factors in the slope inequality are positive, and the center is automatic by reflection.  A
blockwise scan also shows why pairwise closure is not viable: the primitive lowest block can be
locally steeper than the top block, even though its mass is small.  Consequently a proof must use
aggregate cancellation/weighted synchronization.  These computations are orientation only; the Lean
facts above are the rigorous content of this branch.

A compact checker for the sign regime can be built directly from `scripts/scan_bbfm7.py` by
computing `A`, `B`, the two cross factors, and the right-hand curvature term at each interior `k`.
No counterexample to either remaining input is currently known.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
