# Induction-aware middle reverse reduction

Root #1, related to #76. This is a conditional reduction, not a terminal proof.

The module `Swarm/Contributions/BBFM7InductiveMiddleReduction.lean` combines
three verified ingredients:

1. the boundary variation case `k=0` from `BBFM7VariationBoundary`;
2. the direct cubic-edge residual PC theorem from `BBFM7ResidualEdgePC`;
3. the induction-aware reverse residual reduction from
   `BBFM7InductiveResidualReduction`.

The new residual hypothesis is strictly narrower than the earlier all-index
negative-variation obstruction: it is required only for positive lower-half
indices in the complementary cubic middle region

```text
m - 1 < 32 * (k + 2)^3
```

while the preceding even numerator's double-PC invariant remains available as an
induction hypothesis. The endpoint is

```lean
Swarm.BBFM7.InductiveMiddleReduction.correctedBinaryLogConcavity_of_inductiveMiddleNegativeVariation_and_slope
```

It still requires the same slope-proximity obstruction, so neither #76 nor #1 is
closed. The remaining reverse-side mathematical target is negative
second-variation control in the cubic middle region, using the actual recurrence
or the supplied preceding double-PC invariant.

Local verification on this branch:

```sh
lake build +Swarm.Contributions.BBFM7InductiveMiddleReduction
# Build completed successfully (3246 jobs).
# axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
