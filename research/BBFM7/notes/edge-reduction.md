# Edge-reduced interior obstruction

Root #1. `Swarm.BBFM7.EdgeReduction` composes the existing first-edge and
central/adjacent-central results with two newly verified edge proofs:

- `Swarm.BBFM7.SecondEdgePrefix.second_edge`: coefficient indices `(1,2,3)` for every `n`.
- `Swarm.BBFM7.ThirdEdgeMoments.third_edge`: coefficient indices `(2,3,4)` for every `6 ≤ n`.

The reduction theorem is

```lean
Swarm.BBFM7.EdgeReduction.revisedConjecture7_of_interiorEvenLowerHalfLC4 :
  InteriorEvenLowerHalfLC4 → BinaryResearch.CorrectedBinaryLogConcavity
```

where `InteriorEvenLowerHalfLC4` quantifies only over even parameters `m ≥ 3`,
interior indices `4 ≤ k`, and strict separation `k + 1 < center (2 * m)`.
Thus the ordinary log-concavity problem is reduced to the fourth and deeper
interior coefficients. This is a reduction, not a terminal proof.

Local checks passed with `lake env lean -M6144 -DwarningAsError=true` for the
new module. Full verification command:
`python3 scripts/check_research.py --base origin/main`.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
