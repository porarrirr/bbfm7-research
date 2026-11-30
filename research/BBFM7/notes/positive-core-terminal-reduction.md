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
