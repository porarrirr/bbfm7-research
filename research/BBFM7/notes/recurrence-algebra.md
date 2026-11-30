# Recurrence/algebra route for BBFM7

Date: 2026-11-30. Branch: `t3/bbfm7-recurrence-algebra-research`.

## Result

The terminal theorem is **not proved** in this branch. The contribution is a
kernel-checked exact reduction plus finite evidence:

* `Swarm.BBFM7.RecurrenceAlgebra.numB_even_step_logConcave` proves that one
  exact even recurrence step is log-concave whenever both recurrence summands
  are log-concave and the mixed adjacent inequality
  `A[k-1]B[k+1] + B[k-1]A[k+1] <= 2 A[k]B[k]` holds.
* `Swarm.BBFM7.RecurrenceAlgebra.numB_even_step_powerConcave` gives the
  corresponding exact power-concavity defect decomposition. Its mixed term is
  not a consequence of the separate power-concavity inequalities; it is an
  independent quadratic cross-term.
* `Swarm.BBFM7.FiniteLogConcavity.numB_logConcave_even_le98` proves the exact
  target inequalities for even `6 <= n <= 98` from the already present packed
  coefficient certificates.
* `Swarm.BBFM7.revisedConjecture7_of_recurrence_lc_obligations` reduces
  `BBFM.RevisedConjecture7` to three obligations at recurrence indices
  `m >= 49`:
  1. `CoeffLogConcave (residual (2*m))`;
  2. `CoeffLogConcave ((1+X)^(2*m+2) * (numB (m+1)).comp (X^2))`;
  3. the mixed adjacent inequality between that smoothing term and
     `jump m * numB (2*m)`.

The first obligation feeds the existing theorem
`BinaryResearch.geometric_source_logconcave`. The reduction itself does not
assume or alter any protected source theorem.

## Why addition is the exact obstruction

For two triples `(a,b,c)` and `(d,e,f)`, expansion gives

```text
(b+e)^2 - (a+d)(c+f)
  = (b^2-ac) + (e^2-df)
    + (2be - af - cd).
```

Thus separate log-concavity of the two recurrence summands leaves exactly the
mixed inequality `af + cd <= 2be`. No support, symmetry, nonnegativity, or
unimodality hypothesis by itself supplies this inequality. The same phenomenon
appears in the power-concavity defect expansion recorded in
`powerConcaveAt_add_of_cross`: addition produces an independent mixed
quadratic term.

This is a precise obstruction rather than a workaround. The next proof step is
a source-specific comparison of the two exact recurrence summands, not another
generic closure theorem.

## Exact computation used as diagnostics only

The following Python recurrence was evaluated exactly. It is the recurrence of
`scripts/scan_bbfm7.py`, with the two summands kept separate. It is not part of
the Lean proof.

```python
from math import comb
from scan_bbfm7 import numerators

def terms(rows, m):
    n = 2*m
    jump_length = 2*(m & -m)
    previous, half = rows[m-1], rows[m//2]
    binomial = [comb(n, j) for j in range(n+1)]
    width = max(len(previous)+2*(jump_length-1), 2*len(half)-1+n)
    A = [0]*width
    B = [0]*width
    for i, x in enumerate(previous):
        for j in range(jump_length):
            A[i+2*j] += x
    for i, x in enumerate(half):
        for j, w in enumerate(binomial):
            B[2*i+j] += x*w
    return A, B
```

Residuals were computed by exact synthetic division using the central
alternating evaluation. For recurrence indices `49 <= m <= 109` (target even
sizes `100 <= n <= 220`):

```text
residual LC failures:          []
smoothing-summand LC failures: []
cross-LC failures:             []
minimum cross-LC defect:       41344391892 at m = 49, k = 1
```

A wider power-concavity diagnostic over `3 <= m <= 109` found mixed power
defect failures only at `m = 3, 4`; the geometric summand's individual power
defect failed at `m = 3, 4, 8`. Consequently the ordinary mixed-LC obligation
appears stable in the tested range, while individual power-concavity of the
geometric summand cannot simply be asserted in every small case. These are
computational observations only.

## Exact remaining Lean goal

The immediate unresolved step is the hypothesis of
`Swarm.BBFM7.revisedConjecture7_of_recurrence_lc_obligations`:

```lean
∀ m : ℕ, 49 ≤ m → Swarm.BBFM7.RecurrenceAlgebra.recurrenceCrossLC m
```

together with independent proofs of `ResidualLC49` and `SmoothingLC49`. In
expanded form the cross goal is, for every `m >= 49` and `1 <= k`,

```lean
(jump m * numB (2*m)).coeff (k-1) *
    (((1+X)^(2*m+2) * (numB (m+1)).comp (X^2)).coeff (k+1)) +
  (((1+X)^(2*m+2) * (numB (m+1)).comp (X^2)).coeff (k-1)) *
    (jump m * numB (2*m)).coeff (k+1)
≤
2 * (jump m * numB (2*m)).coeff k *
  (((1+X)^(2*m+2) * (numB (m+1)).comp (X^2)).coeff k)
```

A promising stronger invariant is power-concavity, but its addition step has
the analogous independent cross term stated in `recurrenceCrossPC`.

## Local toolchain note

On this macOS 27 host the pinned `v4.34.0-rc2` Lake executable terminates with
SIGTRAP. This is a known host-specific runtime issue in the release candidate.
Local checking therefore uses

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 python3 scripts/check_research.py --base origin/main
```

The repository toolchain file is unchanged; CI can still use the pinned rc2
toolchain on unaffected platforms.

## Board synchronization after the first commit

Before opening a PR, the live board was rechecked. PR #45 already contains an
independently written and reportedly fully verified recurrence-summand
synchronization reduction whose remaining obligation is the same mixed
determinant/cross-term isolated here. Several open PRs also contain finite
packed-list log-concavity certificates beyond the range of this branch.
Consequently this branch is retained as independent reproducible evidence, but
it should not be treated as the primary handoff unless its local kernel build
finishes and reviewers want the additional power-concavity expansion.

The board also records a reproducible counterexample to `p = n - 1`
power-cross-term closure at much larger indices (`m = 3000, k = 15`). That
does not refute ordinary log-concavity, but it means the stronger
power-concavity handoff sketched here must be reformulated; the small-index
power diagnostics in this note cannot be extrapolated.
