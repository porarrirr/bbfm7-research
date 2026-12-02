# BBFM7 conditional coverage assembly

Refs #1 and #438. The assembly starts from `main` at `0edeca83954928d0ad37951259ca68bd465ff6e8`
and uses the transitive Lean imports of these endpoints.

| PR | Source head | Role |
| --- | --- | --- |
| #348, #397, #439 | `03b65e1910c52e2f992109a3124fd36857d27f1a` | Three-domain coverage, central overlap and finite cutoff |
| #406 | `08bc606c577447cc6b31c50e62a11e884836fc9d` | Original numerator edge through `k = 99` |
| #540 | `a9d1150c9eeaf60aff2fb3cee2413e13c1414321` | Original numerator large-shift endpoint |
| #494 | `6c92d3e3e67363d67f3c6a53c49ac4c81e2924e0` | Original numerator small-tilt endpoint for `N ≥ 20000` |
| #367 | `0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287` | Original numerator central band from `fullReplay = true` |

Shared imports use the #540 versions where possible. The three shared
modules `BBFM7JointCurvatureIntegral`, `BBFM7ReferenceVariance`, and
`BBFM7SourceFourierTail` use the #410 Lean 4.36 compatibility versions
from `9133b692ffd2a2464b9debf76ba402e4311c426c`. All imports added by
this branch are contribution modules.

## Exact interfaces and coverage

In `Swarm.BBFM7.FinalCoverageAssembly`, `refMean_eq_fineMean` identifies
the actual Fourier sum with the central fine sum at arbitrary depth.
At depth `Nat.log 2 m + 1` it agrees with the outer mean, and at
`exp (-N/m)` it agrees with the coverage reference mean. Padding by
additional zero rows preserves the actual moderate saddle equation.
`shift_four_coordinates` gives `λ = N/m`, `0 < λ ≤ 1/8`,
`mλ = N` and the literal shift-four source equation.

On rows `m ≥ 2048`, the edge endpoint includes `k = 99`. From
`k = 100`, the exact three-domain coverage applies through
`saddle m 4 128`. Its intervals include the large/moderate endpoint
`z = 1/3`, the moderate endpoint `z = 8/9`, and the shift-four
endpoints `N = 128` and `N = m/8` (where `λ = 1/8`).
Above `saddle m 4 128`, the central result applies by the strict overlap
proved in #348. The shift-four split assigns `N = 20000` to the
unconditional #494 theorem, which also covers `N = 100000` and above.
On rows below 2048, the finite cutoff is used starting at row 512.
The central theorem covers equality at the integer cutoff, while the
remaining finite test uses strict inequality.

## Remaining inputs

Both assembly theorems take the same four hypotheses.

- `FiniteInteriorLC` covers `3 ≤ m < 2048` and the strict structural
  interior, below `finiteCut m` when `m ≥ 512`.
- `ModerateInteriorLC` covers `m ≥ 2048`, `100 ≤ k` in the strict
  interior, and the exact source saddle for `1/3 ≤ z ≤ 8/9`.
- `SmallInteriorLC` covers the same row and index restrictions at the
  literal shift-four saddle with `0 < λ ≤ 1/8` and `128 ≤ mλ < 20000`.
- `CentralConcreteBand.fullReplay = true` supplies all rows `m ≥ 512`
  in the exact central band via the #367 endpoint.

`interiorEvenLowerHalfLC_of_regions` returns
`Swarm.BBFM7Structural.InteriorEvenLowerHalfLC`.
`revisedConjecture7_of_regions` applies the integrated structural
reduction to return `BBFM.RevisedConjecture7`.
