# Growing Central Concavity Band, Second-Beside-Center LC, and Geometric Power-Concavity

This note documents the kernel-verified theorems in
`Swarm/Contributions/BBFM7CentralAndGeomPC.lean`.

## 1. Growing Central Concavity Band (`binomial_central_concavity`, `smoothing_central_concavity`)

For any even-degree symmetric unimodal polynomial `Q` (`HasShape Q (2 * c)`),
decomposing `Q` into nonnegative centered uniform block increments
`Δ_r = Q[c - r] - Q[c - r - 1] ≥ 0` (`r < c`) and `Δ_c = Q[0] ≥ 0` reduces the
curvature of `(1 + X) ^ (2 * s) * Q` at `c + s - t` to a nonnegative linear
combination of `binomDiff (2 * s) (s - t - r) - binomDiff (2 * s) (s - t + r + 1)`.

- For `r ≥ t`, the two binomial first differences lie on opposite sides of the
  center `s`, giving nonnegativity automatically.
- For `r < t`, both indices lie in `[s - 2*t + 1, s]`, where `binomDiff (2 * s)`
  is antitone whenever `2 * (2 * t - 1) ^ 2 ≤ s + 1`.

Applying this to `(1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)` yields unconditional
nonnegative curvature of the smoothing summand for every `m ≥ 2` and every `t`
with `t = 0` or `2 * (2 * t - 1) ^ 2 ≤ m`, and hence unconditional concavity of
`numB (2 * m)` for `m ≥ 50` on the growing band `t ≤ jumpLength (m - 1) - 1` and
`2 * (2 * t - 1) ^ 2 ≤ m`.

## 2. Complete Second-Beside-Center Log-Concavity (`binaryLogConcavitySecondBesideCenter`, Issue #28)

At offset `t = 2`:
- `smoothing_central_concavity` gives nonnegative curvature of the smoothing
  summand for all `m ≥ 18` (`2 * 3^2 = 18`).
- For `m ≥ 50`:
  - if `m - 1` is odd, `jumpLength (m - 1) ≥ 4`, so `source_geometric_central_concavity`
    covers `center (2 * m) - 2`;
  - if `m - 1` is even, `jumpLength (m - 1) = 2` and `center (2 * m) - 2 = center (2 * (m - 1)) - 1`,
    where `geometric_core_lower_boundary_curvature` + `geometricCorrection_curvature_lower`
    already give nonnegative curvature of the geometric summand.
- Combining with kernel-verified finite certificates for `6 ≤ n ≤ 99` proves
  log-concavity at `center n - 2` and `center n + 2` for every `n ≥ 6`.

## 3. Arbitrary-Parameter Geometric Power-Concavity (`geometric_source_powerConcave`, Issue #62)

For every `m ≥ 49` and every `p ≥ 1`, `PowerConcave p (residual (2 * m))` implies
`PowerConcave (p + 1) (jump m * numB (2 * m))`:
- `k < center (2 * m) - 1` follows from `uniform_preserves_powerConcave` since
  `geometricCorrection m` vanishes on `0 .. center (2 * m) - 1`;
- `k = center (2 * m) - 1` uses ordinary concavity for even `m` and nonpositivity
  of `geometricCorrection m` (decreasing the right endpoint strengthens `PowerConcaveAt`)
  for odd `m`;
- `center (2 * m) ≤ k ≤ center (2 * m + 2)` follows from `source_geometric_central_concavity`
  together with monotonicity/symmetry.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
