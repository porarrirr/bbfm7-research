# BBFM7 coverage assembly with two remaining inputs

Refs #1 and #438. The assembly starts from `main` at `0edeca83954928d0ad37951259ca68bd465ff6e8`
and uses the transitive Lean imports of these endpoints.

| PR | Source head | Role |
| --- | --- | --- |
| #348, #397, #439 | `03b65e1910c52e2f992109a3124fd36857d27f1a` | Three-domain coverage, central overlap and finite cutoff |
| #406 | `08bc606c577447cc6b31c50e62a11e884836fc9d` | Original numerator edge through `k = 99` |
| #540 | `a9d1150c9eeaf60aff2fb3cee2413e13c1414321` | Original numerator large-shift endpoint |
| #494 | `6c92d3e3e67363d67f3c6a53c49ac4c81e2924e0` | Original numerator small-tilt endpoint for `N ≥ 20000` |
| #573 | `16324ee2855747ada07a76c2e88d2cfde52589f8` | Unconditional moderate saddle at `1/3 ≤ z ≤ 8/9` |
| Shared central replay | `9f11be27` | Unconditional central band for literal `numB (2 * m)` |

Shared imports use the #540 versions where possible. The three shared
modules `BBFM7JointCurvatureIntegral`, `BBFM7ReferenceVariance`, and
`BBFM7SourceFourierTail` use the #410 Lean 4.36 compatibility versions
from `9133b692ffd2a2464b9debf76ba402e4311c426c`. All imports added by
this branch are contribution modules. The moderate import integration comes
from `5d03b469`, which incorporates the #574 assembly and #573 endpoint.
The shared central modules use the exact source tree from `9f11be27` on their
import closure, including its version of `BBFM7CentralUnconditionalCurvature`.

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
`TerminalCutAudit.finite_interior_of_cut` sends every index at or above the
integer cutoff, including equality, to `central_lc`. The same `central_lc`
supplies the large-row central branch. It specializes the strict central
inequality `CentralSharedReplay.actual_numB_central_lc` to depth
`Nat.log 2 m + 1` and takes its weak inequality.

## Remaining inputs

`revisedConjecture7_of_finite_small` returns the exact registered proposition
`BBFM.RevisedConjecture7` from two hypotheses.

- `FiniteInteriorLC` covers `3 ≤ m < 2048` and the strict structural
  interior, below `finiteCut m` when `m ≥ 512`.
- `SmallInteriorLC` covers the literal shift-four saddle with `m ≥ 2048`,
  `100 ≤ k` in the strict interior, `0 < λ ≤ 1/8`, and `128 ≤ mλ < 20000`.

`moderateInteriorLC` converts the Fourier saddle equation to the equation
used by #573 and supplies the moderate argument of the region assembly.
`revisedConjecture7_of_regions` applies the structural reduction to the strict
even lower interior, recovering the coefficient inequality for every
`n ≥ 6` and `k ≥ 1`.
