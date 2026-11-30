# Terminal reduction to positive-core margin

Root #1. This is a partial kernel-checked reduction, not a terminal proof.

## Reduction

`Swarm/Contributions/BBFM7PositiveCoreTerminal.lean` integrates PR #101's
positive-core decomposition with the finite verified base through `n=98` and
proves

```lean
Swarm.BBFM7.PositiveCoreTerminal.correctedBinaryLogConcavity_of_positiveCoreMargin
```

The only remaining hypothesis is

```lean
PositiveCoreMarginObstruction :
  ∀ m ≥ 50, ∃ M : ℤ,
    1 ≤ M ∧ 8*M ≤ b(2*m) ∧ Margin M (intCoeff (core m)).
```

Thus the whole conjecture is reduced to a relative Turan margin of the
positive double quotient `core m`, with any margin factor absorbable by the
actual binary-partition count.  No mixed-slope inequality, reverse residual
variation, or independent smoothing log-concavity premise occurs in this
implication.

This route is especially important because exact coefficientwise computation
confirms that the independent mixed-slope inequality fails at `m=2458,k=14`
(the left/right ratio is about `4.3349`), while the sharp total-cap margin is
positive there.  Consequently slope-complement reductions cannot be completed
as stated.  Positive-core margin and the weaker `TotalCap`/`PCTotalCap`
synchronization inequalities are the correct remaining targets.

## Evidence for the margin hypothesis

PR #101's exact scan of even `100≤n≤256` found no violations of
`(D+1)^2 ΔV_k ≥ V_k^2` for the positive core and no violations of the exact
odd-index perturbation budget.  This is finite evidence only, not a proof.

The partition-count absorption side is plausible because
`BBFM7PositiveCore.b_arbitrary_degree` proves arbitrary fixed-degree
polynomial growth of `b(n)`.  A concrete sufficient terminal program is:

1. prove a uniform polynomial-in-degree relative margin for `core m`;
2. use the arbitrary-degree growth theorem to absorb that fixed polynomial
   factor for all sufficiently large `m`;
3. extend the finite kernel-verified base to the resulting explicit threshold.

Step 1 is the essential open mathematical problem.

## Correction and sharper exact budget

The first uniform-margin formulation was too strong at the first unchecked
case: exact computation at `m=50` shows that the partition-count absorption
allows only `M ≤ 1228`, while a uniform core margin requires `M ≥ 1235`
already at `k=222`.  `PositiveCoreMarginObstruction` therefore now makes the
finite/tail threshold `N` explicit instead of prescribing `N=49`.

More importantly, `Swarm/Contributions/BBFM7PositiveCoreExactBudget.lean`
proves the sharper terminal reduction

```lean
Swarm.BBFM7.PositiveCoreExactBudget.correctedBinaryLogConcavity_of_exactBudget
```

with remaining hypotheses only:

1. ordinary log-concavity of `(1+X)^2 core m` at even output positions; and
2. the exact three-term zero-block perturbation budget at odd output
   positions.

This uses the proved parity of `zeroBlock`; no uniform relative margin is
needed.  The odd-position budget is the exact remaining curvature payment and
is much weaker than a position-independent margin.  Exact scans reported in
PR #101 found no odd-index violations through `n=256`, with large relative
slack.
