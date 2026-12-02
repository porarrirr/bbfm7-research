# Unconditional Outer-Region Fourier Curvature & Log-Concavity Theorem for `numB (2 * m)`

## 1. Objective & Main Result

Toward a complete formal proof of `BBFM.RevisedConjecture7` (`∀ n ≥ 6, ∀ k ≥ 1, (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤ (numB n).coeff k ^ 2`), this note documents the mathematical derivation and Lean 4 formalization of the **unconditional outer-region Fourier curvature positivity and source-level log-concavity theorem** directly on the literal even binary numerator polynomial `numB (2 * m)` (`q = 0`) across the entire **unbounded** small-tilt regime (`0 < λ ≤ 1/8`, `N := m · λ ≥ 100000`, saddle shift `0 ≤ S ≤ 5`), together with a direct finite-window curvature-margin bridge for the `#344/#354` 2,651-interval rational check on `N ∈ [128, 100000]`.

All estimates are proved under the **literal joint binary-splitting path law** (`jointExpect`), the **literal centered Bernoulli product** (`actualBits`), and the **exact Fourier inversion integral** (`ExactFourier.phase`). No independent-lag assumption is made, and no unproved moment, damping, or positivity obligation is moved into theorem hypotheses.

### Formalized Source-Level Theorems (`Swarm/Contributions/BBFM7OuterUnconditionalCurvature.lean`)

1. **`unconditional_outer_curvature_pos_unbounded`**:
   For all `m k : ℕ` and `lam S : ℝ` satisfying `0 < lam`, `lam ≤ 1/8`, `100000 ≤ (m : ℝ) * lam`, `0 ≤ S ≤ 5`, and `(k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam`:
   $$0 \le \int_0^\pi 2(1 - \cos\theta)\,\mathrm{jointPhase}(\lfloor\log_2 m\rfloor + 1, m, e^{-\lambda}, k, \theta)\,d\theta.$$
2. **`unconditional_outer_lc_unbounded`** (and explicit corollaries **`unconditional_outer_lc_shift4`** at `S = 4` and **`unconditional_outer_lc_shift5`** at `S = 5`):
   Under the same hypotheses plus `1 ≤ k`:
   $$(numB(2m)).\mathrm{coeff}(k - 1) \cdot (numB(2m)).\mathrm{coeff}(k + 1) \le (numB(2m)).\mathrm{coeff}(k)^2.$$
3. **`finite_window_outer_lc_of_curvature_margin`**:
   Connects any certified positive low-arc + tail curvature margin (such as the `#344/#354` 2,651 exact rational interval checks on `128 ≤ N ≤ 100000`) directly to `(numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) ≤ (numB (2*m)).coeff k ^ 2` via `JointFourier.source_lc_of_joint_integral`.

---

## 2. Independent Verification & Mathematical Improvements over `#350` and `#352`

### 2.1 Sharpened Reference Variance Lower Bound (`BBFM7OuterReferenceMoments.lean`)

With $p(t) = (1 + e^t)^{-1}$ and $v(t) = p(t)(1 - p(t))$, the reference variance at tilt $z = e^{-\lambda}$ is
$$V(m, \lambda) = \sum_{i=0}^{\lfloor \log_2 m \rfloor} \left\lfloor \frac{m}{2^i} \right\rfloor 4^i \cdot 2 v(2^i \lambda) = \mathrm{refVariance}(\lfloor \log_2 m \rfloor + 1, m, e^{-\lambda}).$$

Using the potential $H_{\mathrm{pot}}(t) = \frac{5}{2} p(t) + \frac{1}{2} t\,v(t)$, we prove the exact doubling inequality
$$H_{\mathrm{pot}}(t) - H_{\mathrm{pot}}(2t) \le 2 t\,v(t) \quad (\forall\, t \ge 0)$$
via 4th-derivative monotonicity of $10\sinh(2t) \le t(6\cosh(2t) + 4\cosh t + 10)$, together with the uniform cap $2t\,v(t) \le \frac{23}{50}$. Telescoping across dyadic scales yields:
$$V(m, \lambda) \ge \frac{23}{20}\,\frac{m}{\lambda} \qquad \left(0 < \lambda \le \frac{1}{8},\; m\lambda \ge 128\right),$$
improving `#352`'s $0.5\,m/\lambda$ bound by a factor of $2.3\times$ (`variance_small_lower_eighth`).

### 2.2 Deterministic Three-Fifths Variance Reserve (`BBFM7OuterReferenceMoments.lean`)

On every valid dyadic path (`CapOK`), the actual conditional variance is bounded below by the deterministic reserve
$$\mathrm{varianceReserve}(d, m, e^{-\lambda}) = \sum_{i < d} \left\lfloor \frac{m}{2^i} \right\rfloor 4^i \min\bigl(2v(2^i\lambda),\, 4v(2^{i+1}\lambda)\bigr).$$
Using the exact identity $v(t)/v(2t) = (2\cosh(t/2) - \operatorname{sech}(t/2))^2$, the loss $\mathrm{refVariance} - \mathrm{varianceReserve}$ telescopes cleanly, establishing
$$\mathrm{varianceReserve}(\lfloor\log_2 m\rfloor + 1, m, e^{-\lambda}) \ge \frac{3}{5}\,V(m, \lambda) \qquad \left(0 < \lambda \le \frac{1}{8},\; m\lambda \ge 128\right)$$
(`varianceReserve_ge_three_fifths`). This certifies the supporting plane
$$g(a, b) := a^{-3/2}\left(1 - \frac{b^2}{a}\right) e^{-b^2/(2a)} \ge 1 - \frac{3}{2}(a - 1) - 3 b^2 \qquad \left(a \ge \frac{3}{5}\right)$$
directly on the support of `jointExpect` (`integral_supporting_plane_three_fifths`, `actual_gaussian_integral_lower_three_fifths`).

### 2.3 Tightened Normalized Higher-Moment Bounds (`BBFM7OuterReferenceMoments.lean`)

On every `CapOK` path, letting $B_r := \sum_{(p, w) \in \mathrm{actualBits}} p\,|w|^r$:
$$N \cdot B_3^2 \le 16\,V(m,\lambda)^3, \qquad N \cdot B_4 \le 9\,V(m,\lambda)^2 \qquad \left(0 < \lambda \le \frac{1}{8},\; N = m\lambda \ge 128\right)$$
(`normalized_actual_moments_eighth`), tightening `#352`'s constants $(188, 43)$ to $(16, 9)$.

---

## 3. Dependent-Path Moment Bounds Without Independence (`BBFM7OuterDependentMoments.lean`)

Under the exact joint law `jointExpect` (where lags across dyadic levels are coupled through the capacity recursion):

1. **Variance shift expectation** (`joint_varShift_le`):
   Using $4v(2t) - 2v(t) \le 2p(t)$ on $[0, 3/2]$ and $4v(2t) \le 2v(t)$ on $[3/2, \infty)$,
   $$\mathbb{E}[\mathrm{varShift}] \le \frac{9}{\lambda^2} \qquad (\forall\,\lambda > 0).$$
2. **Dependent $L^2$ mean-loss bound** (`joint_meanLoss_L2_le`, `joint_meanLoss_excess_le`):
   Using Cauchy–Schwarz and finite-sum Minkowski under `jointExpect` together with the exact single-level marginals (`joint_marginal`) and `#292`'s low/high mean budgets (`actual_low_mean_budget`, `actual_high_mean_budget`):
   $$\sqrt{\mathbb{E}[(\lambda\,\mathrm{meanLoss})^2]} \le \frac{11}{2}\log N, \qquad \mathbb{E}\bigl[\max(0, \lambda\,\mathrm{meanLoss} - S)\bigr] \le \frac{11}{2}\log N \qquad (N \ge 20000,\; S \ge 0).$$
3. **Uniform Gaussian curvature score lower bound** (`gaussianScore3_lower_unbounded`):
   Combining $\mathbb{E}[\mathrm{varShift}]/V \le 9/( (23/20) N )$, $\mathbb{E}[(S - \lambda\,\mathrm{meanLoss})^2] \le (S + \frac{11}{2}\log N)^2$, and $(\log N)^2 \le N/150$ for $N \ge 20000$:
   $$\mathrm{gaussianScore3}(\lfloor\log_2 m\rfloor + 1, m, e^{-\lambda}, V(m,\lambda), k) \ge \frac{9}{20} \qquad \left(0 < \lambda \le \frac{1}{8},\; N \ge 20000,\; 0 \le S \le 5\right).$$

---

## 4. Three-Arc Fourier Damping & Exact Quantitative Curvature Budget

Split the exact curvature integral at $a := \frac{9}{32}\lambda$ and $\theta = \frac{1}{4}$:
$$\int_0^\pi 2(1-\cos\theta)\,\mathrm{jointPhase}(\theta)\,d\theta = \underbrace{\int_0^a}_{\text{low arc}} + \underbrace{\int_a^{1/4}}_{\text{mid arc}} + \underbrace{\int_{1/4}^\pi}_{\text{high arc}},$$
and rescale by $V^{3/2}$ (with $s = \sqrt{V}\,\theta$, $s_0 = \sqrt{V}\,a \ge 40$ for $N \ge 100000$):

| Contribution (normalized by $V^{3/2}$) | Bound (uniform for $0 < \lambda \le 1/8$, $N \ge 100000$, $0 \le S \le 5$) | Lean Theorem |
| :--- | :--- | :--- |
| **Main Gaussian curvature integral** $\int_0^\infty \mathrm{normalizedCurve}$ | $\ge \sqrt{\pi/2} \cdot \frac{9}{20} \ge \frac{6}{5} \cdot \frac{9}{20} = \frac{27}{50} = \mathbf{+0.5400}$ | `actual_gaussian_integral_lower_three_fifths` + `gaussianScore3_lower_unbounded` |
| **Cosine-vs-quadratic defect** on $[0, a]$ | $\le \frac{1}{9000}\int_0^\infty s^2 e^{-\frac{3}{10}s^2}ds \le \mathbf{0.0010}$ | `low_arc_gaussian_integral_lower` |
| **Gaussian tail** on $(s_0, \infty)$ ($s_0 \ge 40$) | $\le \int_{40}^\infty s^2 e^{-\frac{3}{10}s^2}ds \le \mathbf{0.0010}$ | `gauss_tail_three_tenths` |
| **Signed low-arc Taylor error** (`sumE`, `pairI`, `sumI` $\times$ excess deficit) | $\le C_E \cdot 528 + C_P \cdot 9230 \le \mathbf{0.3710}$ (using $\log N \le N/8000$) | `low_arc_retained_damping` + `low_arc_signed_error_integral_le` |
| **Intermediate arc** $[9\lambda/32, 1/4]$ | $\le \mathbf{0.0010}$ (single-scale dyadic reserve $\exp(-m\theta/180 + 1/360)$) | `mid_arc_phase_bound` + `mid_arc_integral_bound` |
| **High arc** $[1/4, \pi]$ | $\le \mathbf{0.0010}$ (root two-layer envelope $2\exp(-m/200)$) | `high_arc_phase_bound` + `high_arc_integral_bound` |
| **Net lower bound** | $\ge 0.5400 - 0.3750 = \mathbf{+0.1650 > 0}$ | `unconditional_outer_curvature_pos_unbounded` |

Finally, `JointFourier.source_lc_of_joint_integral` converts nonnegativity of the exact curvature integral directly into `(numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) ≤ (numB (2*m)).coeff k ^ 2`.

---

## 5. Verification

- **Modules added under `Swarm/Contributions/`**:
  - `Swarm/Contributions/BBFM7OuterReferenceMoments.lean`
  - `Swarm/Contributions/BBFM7OuterDependentMoments.lean`
  - `Swarm/Contributions/BBFM7OuterFourierDamping.lean`
  - `Swarm/Contributions/BBFM7OuterUnconditionalCurvature.lean`
- **Axioms**: Every exported theorem depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` (verified via `#print axioms`, `leanchecker`, and `Audit.lean`).
- **Build & Policy Gate**: Verified with `python3 scripts/check_research.py --base origin/main` (`lake build Swarm +BBFM.Binary.Results`, forbidden-token scan, `leanchecker`, `Audit.lean`).
