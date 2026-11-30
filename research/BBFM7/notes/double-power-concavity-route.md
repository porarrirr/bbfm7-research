# Double Power-Concavity (`p = 2n - 1`) Route for `BBFM.RevisedConjecture7`

## 1. Obstruction in the `p = n - 1` (`SourcePowerConcavity`) Cross-Term

For `numB (2 * m) = A_m + B_m` with `A_m = jump (m - 1) * numB (2 * m - 2)` and
`B_m = (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)`, write `x_i = a_i / b_i` and
`y_i = c_i / b_i` at index `k`. For local power-concavity
`f_p(x, y) = (p + 1) - (x + y) - (p - 1) * x * y`, the mixture identity is:

```
f_p(λ x₁ + (1 - λ) x₂, λ y₁ + (1 - λ) y₂)
  = λ f_p(x₁, y₁) + (1 - λ) f_p(x₂, y₂) - λ (1 - λ) (p - 1) (x₁ - x₂) (y₂ - y₁)
```

Exact recurrence scans in `long double` through `m = 30000` (`n = 60000`, `k ≤ 100`) show:

- At the upstream parameter `p = n - 1 = 2 * m - 1`, `f_p(x₁, y₁)` and `f_p(x₂, y₂)`
  cancel to leading order at small `k`. Consequently:
  - The cross-term `Cross(2*m - 1, A_m, B_m)` becomes **negative** at `m = 3000, k = 15`
    (`D / (pc₁ + pc₂) = 1.0639`, growing to `1.2455` at `m = 5000, k = 18`).
  - Even the sharp `λ`-independent mixture criterion `D ≤ (√pc₁ + √pc₂)²` **fails**
    at `m = 20000, k = 27` (`1.0858`, growing to `1.2335` at `m = 30000, k = 31`).
- Thus any `λ`-independent inductive proof of `PowerConcave (n - 1) (numB n)` via
  `A_m + B_m` is obstructed at large `m`.

## 2. The `DoublePowerConcavity` (`p = 2 * n - 1`) Breakthrough

Weakening the inductive invariant from `p = n - 1` to `p = 2 * n - 1` (`4 * m - 1` at `n = 2 * m`)
retains full compatibility with `BinaryResearch.minimal_refinement_powerConcave`:

- For `m ≥ 4`, `2 * m - 1 ≤ 2 * center m`, so `PowerConcave (2 * m - 1) (numB m)` feeds
  directly into `minimal_refinement_powerConcave` with mask `(1 + X) ^ (2 * m)` to yield
  **`PowerConcave (2 * m - 1) B_m`** — twice as strong as `PowerConcave (4 * m - 1)`.
- This 2× headroom yields an exact integer mixture lemma
  (`Swarm.BBFM7DoublePC.powerConcaveAt_add_of_double_slack`):
  given `PowerConcaveAt (4 * m - 1)` on `A_m` and `PowerConcaveAt (2 * m - 1)` on `B_m`,
  the single integer slope-proximity inequality

  ```
  2 * (A_{k-1} B_k - B_{k-1} A_k) * (B_{k+1} A_k - A_{k+1} B_k) ≤ A_k² (B_k² - B_{k-1} B_{k+1})
  ```

  implies `PowerConcaveAt (4 * m - 1)` on `A_m + B_m` with no dependence on `λ = A_k / (A_k + B_k)`.
- Computationally, the ratio `2 (x₁ - x₂)(y₂ - y₁) / (1 - x₂ y₂)` stays below `0.273`
  across all indices `1 ≤ k ≤ center (2 * m)` for `12 ≤ m ≤ 128` (`0.168` at `m = 128`),
  and `D / (pc₁ + pc₂)` at `p = 4 * m - 1` decreases monotonically from `0.053` at `m = 100`
  to `0.021` at `m = 30000`.
- Full exact integer scans through `n = 512` (`m = 256`) and low-index scans through
  `n = 60000` (`k ≤ 80`) found no counterexample to either `BBFM.RevisedConjecture7` or
  `DoublePowerConcavity`.

## 3. Formalized Results in `Swarm/Contributions/BBFM7DoublePC.lean`

- `numB_doublePC_le99` & `numB_logConcave_le99`: kernel-verified `DoublePowerConcavity`
  and full log-concavity of `numB n` for all `6 ≤ n ≤ 99` and all `k ≥ 1`.
- `smoothing_doublePC`: unconditional 2×-headroom smoothing step for all `m ≥ 4`.
- `powerConcaveAt_add_of_double_slack` & `powerConcaveAt_add_of_concave`: exact integer
  mixture lemmas.
- `correctedBinaryLogConcavity_of_geometric_and_slope`: strong-induction reduction of
  `BinaryResearch.CorrectedBinaryLogConcavity` (`BBFM.RevisedConjecture7`) to `m ≥ 50`
  geometric-summand `PowerConcave (4 * m - 1)` and the integer slope-proximity inequality.

## 4. Remaining Open Subgoals

1. Upgrade `BinaryResearch.geometric_source_logconcave` to `PowerConcave (4 * m - 1)`
   for `m ≥ 50` (via `uniform_preserves_powerConcave` on `residual` + central curvature).
2. Prove the relative slope-proximity inequality
   `2 (A_{k-1} B_k - B_{k-1} A_k)(B_{k+1} A_k - A_{k+1} B_k) ≤ A_k² (B_k² - B_{k-1} B_{k+1})`
   for `m ≥ 50`, `1 ≤ k ≤ center (2 * m)`.
