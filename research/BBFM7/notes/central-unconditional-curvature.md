# Unconditional Central-Region Moment and Curvature Theorem for Actual BBFM Polynomials

## Summary

This note documents the unconditional Lean 4 formalization of the central-region moment, curvature, peak-density, and relative Turán theorems directly on the actual binary numerator `numB (2 * m)` (`q = 0`) and positive core family `(1 + X)^(2 - q) * corePrefix m m` (`q ∈ {1, 2}`), with **no independence assumption, no prior-row LC/PC induction hypothesis, no floating-point trust, and no extra axioms**.

The formalization consists of three new modules under `Swarm/Contributions/` built cleanly on top of the CI-verified upstream modules from PRs `#268`, `#274`, `#275`, `#309`, and `#313`:

1. `Swarm/Contributions/BBFM7CentralPathLaw.lean`
2. `Swarm/Contributions/BBFM7CentralFineMoments.lean`
3. `Swarm/Contributions/BBFM7CentralUnconditionalCurvature.lean`

## Main Results

### 1. Literal Binary-Splitting Path Expansion and Dependent Path-Law Equivalence (`BBFM7CentralPathLaw.lean`)

For `sourceFamily m q` (`numB (2 * m)` when `q = 0`, `(1 + X)^(2 - q) * corePrefix m m` when `q ∈ {1, 2}`), depth `s ≥ 1`, and tilt `z > 0`:

- `pathList_poly_sum`: exact identity
  $$\sum_{\gamma \in \mathrm{pathList}(s, m, m, \mathbf{1}_{q \neq 0})} \mathrm{pathFullPoly}_{z, m, q, s, m}(\gamma) = \mathrm{tiltedPoly}(\mathrm{sourceFamily}\, m\, q, z).$$
- `pathWeight_sum_eq_one`: the induced path weights `pathWeight z m q s m γ` form an exact probability distribution on `pathList`.
- `pathList_expect_eq_pathExpect` and `pathList_stopCost_eq_firstCost`: expectations and first-deficiency stopping costs under the literal polynomial path weights coincide identically with the iterated conditional kernel `pathExpect` and `firstCost` of `#275`.
- `cutoff_fail_implies_last_lag` and `coarse_loss_le_half_last_lag`: any path with coarse prefix `pathCoarse m γ < M - 32` satisfies `65 ≤ pathL m γ (s - 1)`, and every admissible path satisfies `(M - pathCoarse m γ : ℝ) ≤ pathL m γ (s - 1) / 2 + 1 / 2`.

### 2. Unconditional Dependent-Path Moment and Tail Bounds (`BBFM7CentralFineMoments.lean`)

- `logistic_drift_bound`: elementary Mean Value Theorem proof on $g(t) = (1 + e^t)^{-1}$ establishing
  $$0 \le \frac{z^{2^i}}{1 + z^{2^i}} - \frac{z^{2^{i+1}}}{1 + z^{2^{i+1}}} \le \frac{2^i / 2^s}{4} \quad \text{for } 0 < z \le 1,\; y = z^{2^s} \ge 3/8.$$
  (Note: the naive algebraic bound $u / ((1+u)(1+u^2)) \le 1/4$ fails for $u < 1$, e.g. $u = 1/2$ gives $4/15 > 1/4$; the MVT bound on $[x, 2x]$ with $x = -\log u$ is exact and sharp.)
- `actual_lag_sq_le_nine`: $\mathbb{E}[L_r^2] \le 9$ for every level $r < s$ under the actual path law.
- `actual_fine_deficit_sq_le_one`: $\mathbb{E}[d(\gamma)^2] \le 1$ where $d(\gamma) = (\mathrm{refFineMean}(m, s, z) - \mathrm{fineMean}(\gamma)) / 2^s \ge 0$.
- `actual_fine_variance_le`: $\mathbb{E}[\mathrm{fineVarScaled}(\gamma)] \le (M + 1)/2 + 1$.
- `actual_cutoff_fail_prob`: $\mathbb{P}(\mathrm{pathCoarse} < M - 32) \le 63 \cdot (4/9)^{65} \approx 8.08 \times 10^{-22}$.
- `actual_first_deficiency_cost`: $\mathbb{E}[\mathrm{pathStopCost}] \le 16 \cdot 63 \cdot (4/9)^{257} \approx 3.11 \times 10^{-88}$.

### 3. Uniform Bad-Path Budget, Peak Density, Curvature, and Relative Turán Margin (`BBFM7CentralUnconditionalCurvature.lean`)

- `three_uniform_shift_delta2` and `rounding_error_bound`: exact signed-index ($\mathbb{Z}$) real-polynomial identity
  $$W^3 \Delta^2\bigl((\mathrm{pure}\, W)^3 G \cdot Q(X^W)\bigr)[k] = \sum_{r \in \mathrm{supp}(G)} G[r]\, \Delta^2 Q\bigl[\lfloor (k + 1 - r)/W \rfloor - 1\bigr]$$
  with exact half-integer rounding error $|\mathrm{err}| \le 1/2$.
- `actual_central_peak_bound`: unconditionally for all $s \ge 1$, $M = \lfloor m / 2^s \rfloor \ge 256$, $q \in \{0, 1, 2\}$, $z \in (0, 1]$ with $y = z^{2^s} \in [3/8, 1]$, and all $k \in \mathbb{Z}$,
  $$2^s \cdot \frac{\mathrm{coeffZ}(\mathrm{tiltedPoly}(\mathrm{sourceFamily}\, m\, q, z), k)}{\mathrm{polyMass}(\mathrm{tiltedPoly}(\mathrm{sourceFamily}\, m\, q, z))} \le 3.$$
- **Uniform bad-event curvature budget (`uniform_bad_budget`)**: combining the exponential cutoff tail $63 (4/9)^{65}$, the first-deficiency cost $16 \cdot 63 (4/9)^{257}$, and the 131-mask exceptional-label mass $10^{-20}$ yields
  $$T_{\mathrm{bad}} \le 63 (4/9)^{65} + 16 \cdot 63 (4/9)^{257} + 10^{-20} < 2 \cdot 10^{-20} < 10^{-19},$$
  and a single uniform bad-path curvature loss bound valid across the entire range $y \in [3/8, 1]$ (eliminating the `#162` split between $p = 3/8$ and $p = 9/10$):
  $$\frac{4}{(3/8)^3} T_{\mathrm{bad}} < 10^{-18} < 2^{-45} = \frac{B_{\min}}{2}, \qquad B_{\min} = 2^{-44}.$$
- `actual_central_curvature_and_turan` and `actual_numB_central_turan`: given any verified coarse-prefix quadratic envelope `env : CoarseEnvelope M y` (with $B \ge 2^{-44}$, $0 \le R^2 < 10^9$, $h \ge 1/2$, coarse mean drift $-D_- \le \xi_M - \xi_a \le (M - a) + D_+$, and radius slack $(\sqrt{S_{\mathrm{new}}} + h + 1/2)^2 \le R^2 - 9$, automatically implied by the older `#162` slack via `CoarseEnvelope.ofOldSlack`), for every $k \ge 1$ within $2^s \cdot \mathrm{env}.h$ of $\mathrm{refFineMean}(m, s, z) + 2^s (\xi_M - \gamma)$:
  1. $8 \cdot \mathrm{env}.B < (2^s)^3 \Delta^2 F_z[k]$,
  2. $F[k] > 0$,
  3. **Strengthened relative Turán margin** (8x stronger than $1/(2^{31} m^2)$):
     $$(F[k])^2 < 2^{28} m^2 \bigl(F[k]^2 - F[k - 1] F[k + 1]\bigr),$$
  4. Strict log-concavity $F[k - 1] F[k + 1] < F[k]^2$.
- `actual_central_band_turan`: combines `actual_central_curvature_and_turan` with `CentralIntervalChain.source_certificate_covers` (`#313`) so any finite overlapping tilt chain $(y_0 = 1, \dots, y_n)$ of `CoarseEnvelope`s unconditionally establishes positivity, relative Turán margin $1/(2^{28} m^2)$, and strict log-concavity across the entire center-to-shoulder band from $\mathrm{fineMean}(m, s + t, z_*) - 5 m / 128$ to $\mathrm{center}(2m) - q/2$.

## Verification Boundary & Remaining Work for `BBFM.RevisedConjecture7`

- All three new modules compile with `-DwarningAsError=true`, pass `leanchecker`, and depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- What remains to close `BBFM.RevisedConjecture7` completely is:
  1. Supplying the finite coarse-prefix envelope certificates (`CoarseEnvelope M y_j`) for the base rows $256 \le M \le 511$ along a finite rational tilt chain covering $y \in [3/8, 1]$ (which is now purely a finite rational polynomial verification over $256 \le M \le 511$ and $M - 32 \le a \le M$).
  2. Connecting the resulting central-band strict log-concavity with the outer/shoulder/edge ranges and finite small-$n$ base cases.
