# Edge-aware middle frontier

This branch integrates the cubic-middle reverse-residual reduction with the
repaired marked-pair/growing-edge slope development.

## New verified interface

`Swarm.BBFM7.EdgeAwareMiddleReduction.correctedBinaryLogConcavity_of_middle_obstructions`
proves `CorrectedBinaryLogConcavity` (equivalently the registered target) from
exactly these two remaining quantitative inputs:

1. `Swarm.BBFM7.InductiveMiddleReduction.InductiveMiddleNegativeVariationObstruction`:
   negative second variation of the corrected reverse-Bernoulli gap only in the
   cubic middle region, with the preceding even double-PC invariant available.
2. `Swarm.BBFM7.EdgeAwareMiddleReduction.MiddleSlopeObstruction`:
   the literal mixed-slope determinant only outside
   `GrowingEdgeRegion m k`, namely outside
   `128*(k+2) ≤ 2*m` and `512*(k+2)^3 ≤ (2*m)^2`.

The growing-edge case itself is discharged by
`Swarm.BBFM7.SourceEdgeAssembly.source_slope_region`.  Its axioms audit reports
only Lean's standard `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.

## Verified supporting ingredients

- `Swarm.BBFM7.MarkedPairs.kernel_cross`: uniform cross-ratio synchronization
  for all two-level marked-pair kernels.
- `Swarm.BBFM7.MarkedPairs.source_twoLevel` and `geometric_twoLevel`: exact
  two-level source/geometric decompositions.
- `Swarm.BBFM7.PairedKernelSlope.geometric_lower`: unconditional lower ratio
  envelope of the geometric summand.
- `Swarm.BBFM7.SourceEdgeSlope.geometric_upper`: matching upper envelope using
  the smaller-source doubled-PC induction input.
- `Swarm.BBFM7.SlopeEdgeBudget.slope_region`: normalized real-valued edge
  budget.

## Remaining exact goal

Prove both remaining obstruction propositions, or strengthen the central-band
and reverse-Bernoulli methods enough to replace them.  The broad middle slope
case remains open; this is not a terminal proof of `BBFM.RevisedConjecture7`.

Verification command:

```sh
python3 scripts/check_research.py --base origin/main
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
