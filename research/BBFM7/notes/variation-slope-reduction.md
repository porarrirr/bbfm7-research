# Variation-and-slope reduction for BBFM7

Refs #1, #35, #55, #62 and integrated PR #52. Status: kernel-compiled conditional reduction, not a terminal proof.

`Swarm/Contributions/BBFM7ResidualSlopeReduction.lean` composes the integrated doubled-power-concavity route with the verified arbitrary-parameter geometric transfer.  It reduces `BBFM.RevisedConjecture7` to:

1. `PowerConcave (4*m-2) (residual (2*(m-1)))` for every `m >= 50`; and
2. the relative slope-proximity inequality for the geometric and smoothing summands.

`Swarm/Contributions/BBFM7VariationSlopeReduction.lean` further reduces the first obstruction through reverse Bernoulli inversion.  If the corrected source `(1+X)*residual (2*(m-1))` satisfies the explicit finite second-difference `VariationBudget` on the lower half, then the preceding first residual has the required PC invariant.  The endpoint is

```lean
Swarm.BBFM7.VariationSlopeReduction.revisedConjecture7_of_variation_and_slope :
  VariationAndSlopeObstructions -> BBFM.RevisedConjecture7
```

Thus the terminal problem is now isolated to two source-specific quantitative families: reverse-Bernoulli variation budgets and relative slope proximity.  Neither is proved here.  Exact scans cited in the source notes support them only over finite ranges.

Local verification: both new modules compile with `lake env lean -M6144 -DwarningAsError=true`; axiom output is only `propext`, `Classical.choice`, and `Quot.sound`.
