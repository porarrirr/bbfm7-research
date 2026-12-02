# Sharpened middle reduction

Related: #1 and the edge/cubic/central branches integrated on this branch. This is a conditional compression, not a terminal theorem.

`Swarm/Contributions/BBFM7SharpenedMiddleReduction.lean` combines three already kernel-checked ingredients:

- the second/third-edge reduction (`BBFM7EdgeReduction`), so only indices `4 ≤ k` strictly below the center remain;
- the uniform cubic edge theorem (`BBFM7CubicEdge`), so every index satisfying `16*(k+2)^3 ≤ 2m` is discharged;
- the all-`n` second-beside-center certificate (`BBFM7CentralAndGeomPC`), so the position `k+2=center(2m)` is discharged.

The remaining hypothesis is exactly

```
SharpenedCubicMiddleLC:
∀ m, 3 ≤ m → ∀ k, 4 ≤ k →
  k+2 < center(2m) → 2m < 16*(k+2)^3 →
  CoefficientLC (numB (2*m)) k
```

and `revisedConjecture7_of_sharpenedCubicMiddle` proves the registered target from that hypothesis. No new axiom, placeholder, finite-computation shortcut, or modification of protected sources is introduced.

Local verification on this branch:

```
lake build Swarm.Contributions.BBFM7SharpenedMiddleReduction
```

completed successfully, including all imported edge, cubic, central, and structural modules.

## Consequence for the proof search

The surviving diagonal region is genuinely middle-scale:

- `k ≥ 4`;
- `k+2 < center(2m)`, so it is at least two positions away from the center;
- `2m < 16(k+2)^3`, equivalently `k+2 > (2m/16)^(1/3)`.

Thus fixed low edges and the already proved central positions cannot be the obstruction. A terminal argument must control the synchronized dyadic bulk, either through the slope/variation budgets in the other reduction modules or through a direct structural theorem in this middle region.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
