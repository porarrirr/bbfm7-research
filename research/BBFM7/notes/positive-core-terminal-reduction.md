# Terminal reduction to positive-core margin

Root #1. This is a partial kernel-checked reduction, not a terminal proof.

## Reduction

`Swarm/Contributions/BBFM7PositiveCoreTerminal.lean` integrates PR #101's
positive-core decomposition with the finite verified base through `n=98` and
proves

```lean
Swarm.BBFM7.PositiveCoreTerminal.correctedBinaryLogConcavity_of_positiveCoreMargin
```

The only remaining hypothesis is

```lean
PositiveCoreMarginObstruction :
  ∀ m ≥ 50, ∃ M : ℤ,
    1 ≤ M ∧ 8*M ≤ b(2*m) ∧ Margin M (intCoeff (core m)).
```

Thus the whole conjecture is reduced to a relative Turan margin of the
positive double quotient `core m`, with any margin factor absorbable by the
actual binary-partition count.  No mixed-slope inequality, reverse residual
variation, or independent smoothing log-concavity premise occurs in this
implication.

This route is especially important because exact coefficientwise computation
confirms that the independent mixed-slope inequality fails at `m=2458,k=14`
(the left/right ratio is about `4.3349`), while the sharp total-cap margin is
positive there.  Consequently slope-complement reductions cannot be completed
as stated.  Positive-core margin and the weaker `TotalCap`/`PCTotalCap`
synchronization inequalities are the correct remaining targets.

## Evidence for the margin hypothesis

PR #101's exact scan of even `100≤n≤256` found no violations of
`(D+1)^2 ΔV_k ≥ V_k^2` for the positive core and no violations of the exact
odd-index perturbation budget.  This is finite evidence only, not a proof.

The partition-count absorption side is plausible because
`BBFM7PositiveCore.b_arbitrary_degree` proves arbitrary fixed-degree
polynomial growth of `b(n)`.  A concrete sufficient terminal program is:

1. prove a uniform polynomial-in-degree relative margin for `core m`;
2. use the arbitrary-degree growth theorem to absorb that fixed polynomial
   factor for all sufficiently large `m`;
3. extend the finite kernel-verified base to the resulting explicit threshold.

Step 1 is the essential open mathematical problem.

## Correction and sharper exact budget

The first uniform-margin formulation was too strong at the first unchecked
case: exact computation at `m=50` shows that the partition-count absorption
allows only `M ≤ 1228`, while a uniform core margin requires `M ≥ 1235`
already at `k=222`.  `PositiveCoreMarginObstruction` therefore now makes the
finite/tail threshold `N` explicit instead of prescribing `N=49`.

More importantly, `Swarm/Contributions/BBFM7PositiveCoreExactBudget.lean`
proves the sharper terminal reduction

```lean
Swarm.BBFM7.PositiveCoreExactBudget.correctedBinaryLogConcavity_of_exactBudget
```

with remaining hypotheses only:

1. ordinary log-concavity of `(1+X)^2 core m` at even output positions; and
2. the exact three-term zero-block perturbation budget at odd output
   positions.

This uses the proved parity of `zeroBlock`; no uniform relative margin is
needed.  The odd-position budget is the exact remaining curvature payment and
is much weaker than a position-independent margin.  Exact scans reported in
PR #101 found no odd-index violations through `n=256`, with large relative
slack.

## Positive-core recurrence synchronization evidence

the embedded `scan_core_totalcap.py` reproduction below exactly checks the sharp five-coefficient
`TotalCap` for the positive-core recurrence itself, not for the original
zero-block-inclusive recurrence.  The scan uses the Lean parity fact
`numB(2q+1)=numB(2q)`.  Through `m=100`, the only lower-half violations are
`(m,k)=(2,3),(3,4),(4,9)`, with exact excesses `4,64,33600`.  For every
`5 ≤ m ≤ 100` the scan found no violation.  The worst ratios `lhs/rhs` remain
below one but approach it: `0.9907378116806832` at `m=5,k=10`,
`0.9996652359486006` at `m=50,k=275`, and `0.9999091116082178` at
`m=100,k=651`.  Thus the positive-core geometric/smooth splitting appears to
remove the mixed-slope obstruction found in the original recurrence outside a
small finite base, while making the synchronization inequality almost sharp in
the bulk.

This is evidence only.  A terminal use still needs a kernel proof of the
recurrence-level cap together with the local geometric LC input required by
`lc_add_of_totalCap`, or another route to the two exact-budget hypotheses.


<details><summary>scan_core_totalcap.py reproduction</summary>

```python
#!/usr/bin/env python3
"""Exact scan evidence for the positive-core recurrence.

This is research evidence only, not a proof.  It checks the five-coefficient
TotalCap used by Swarm.BBFM7.OneSidedRatio.lc_add_of_totalCap for the positive
core recurrence through a configurable maximum parameter.
"""

from math import comb


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return out


def dilate(a):
    out = [0] * (2 * len(a) - 1)
    out[::2] = a
    return out


def coeff(a, i):
    return a[i] if 0 <= i < len(a) else 0


def scan(limit=100):
    # P[m] is numB(2m); V[m] is core m in the indexing of the Lean module.
    P = [[1]]
    V = [[0]]
    transitions = []
    for m in range(1, limit + 1):
        n = 2 * m
        # jump(m-1), expressed as a dilated ordinary uniform polynomial of
        # length 2*(m&-m); the exponent sequence is dense after dilation.
        jump = dilate([1] * (2 * (m & -m)))
        q = m // 2
        num_m = P[q]
        half = dilate(num_m)

        def block(r):
            return mul([comb(r, k) for k in range(r + 1)], half)

        transitions.append((m, mul(jump, V[-1]), block(n - 2)))
        P.append(add(mul(P[-1], jump), block(n)))
        V.append(add(mul(V[-1], jump), block(n - 2)))

    violations = []
    worst = []
    for m, A, B in transitions:
        if m < 2:
            continue
        deg = max(i for i, x in enumerate(V[m]) if x)
        center = deg // 2
        mworst = (0, None)
        for k in range(1, center + 1):
            a, b, _ = (coeff(A, k - 1), coeff(A, k), coeff(A, k + 1))
            d, e, f = (coeff(B, k - 1), coeff(B, k), coeff(B, k + 1))
            if a == 0 or b + e == 0:
                continue
            lhs = (a + d) * (b * b + a * f)
            rhs = a * (b + e) ** 2
            if lhs > rhs:
                violations.append((m, k, lhs - rhs))
            if rhs and lhs / rhs > mworst[0]:
                mworst = (lhs / rhs, k)
        worst.append((m,) + mworst)
    return violations, worst


if __name__ == "__main__":
    violations, worst = scan()
    print("positive-core TotalCap lower-half violations through m=100:")
    print(violations)
    print("worst ratios lhs/rhs at selected m:")
    for row in worst:
        if row[0] in (3, 4, 5, 10, 20, 50, 64, 100):
            print(row)
```

</details>

## Convolution closure reduction

`Swarm/Contributions/BBFM7PositiveCoreConvolution.lean` now proves
unconditionally that ordinary log-concavity of `core m` is preserved under
multiplication by `(1+X)^2`.  This uses the contiguous positive support of the
core and the TP2 uniform-convolution closure twice.  Consequently the full
conjecture is reduced by

```lean
Swarm.BBFM7.PositiveCoreConvolution.correctedBinaryLogConcavity_of_coreLC_and_oddBudget
```

to exactly two independent remaining families:

1. ordinary log-concavity of the positive core itself, `core m`; and
2. the exact odd-position zero-block budget.

No relative-margin hypothesis or even-position core LC hypothesis remains.

## Cubic-edge hybrid reduction

The exact odd-position budget is literally a rearrangement of ordinary source
log-concavity at that odd index: the zero block vanishes at the odd center,
while it is the perturbation at the two even neighbors.  Therefore the already
kernel-verified cubic edge theorem applies directly.  The module
`Swarm/Contributions/BBFM7PositiveCoreHybrid.lean` proves

```lean
Swarm.BBFM7.PositiveCoreHybrid.correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudget
```

with remaining hypotheses only:

1. ordinary log-concavity of `core m` for `50 ≤ m`; and
2. the exact odd zero-block budget in the cubic-interior region
   `m < 8*(2*u+3)^3`.

The cubic edge region is no longer part of the obstruction.

Corrected exact scans through `m=100` (using `numB(2q+1)=numB(2q)`) found no
positive-core LC violations for `5 ≤ m ≤ 100`, no even-position violations for
`(1+X)^2 core m`, and no odd exact-budget violations.  For `m=10,20,50,100`,
the largest odd cross/curvature ratio occurs at `k=1` and is approximately
`0.0227`, `0.00313`, `0.000114`, and `5.26e-6`, respectively.  These scans are
only directional evidence, not part of the proof.

## Boundary odd positions removed

At an odd output position the positive-core budget is exactly ordinary source
LC after expansion.  Hence the already proved first edge (`k=1`) and third edge
(`k=3`) discharge `u=0,1` unconditionally at the terminal threshold.  The module
`Swarm/Contributions/BBFM7PositiveCoreBoundary.lean` therefore sharpens the
reduction to

```lean
Swarm.BBFM7.PositiveCoreBoundary.correctedBinaryLogConcavity_of_coreLC_and_interiorOddBudgetFromFive
```

whose only remaining odd-budget input begins at `k=5`, and only in the
cubic-interior region.  The two remaining mathematical families are now:

1. ordinary log-concavity of the positive core `core m`; and
2. interior odd positions `u ≥ 2` with `m < 8*(2*u+3)^3`.

## Minimal interior obstruction

The reduction is now localized rather than global.  Cubic-edge positions are
handled before any positive-core decomposition for both parities.  Consequently
`Swarm/Contributions/BBFM7PositiveCoreInterior.lean` proves

```lean
Swarm.BBFM7.PositiveCoreInterior.correctedBinaryLogConcavity_of_interiorObstruction
```

where the remaining input is only:

1. local even-center LC of `(1+X)^2 core m` for cubic-interior positions; and
2. exact odd-center zero-block budgets for `u ≥ 2` at cubic-interior positions.

This supersedes the stronger global-core-LC formulations above as the current
minimal terminal target.  It does not prove either remaining family.

## Ordinary uniform form of the raw positive-core recurrence

Let `rawCore m = (1+X)^2 core m` and `halfCore m = (1+X) core m`.  Although
`core` itself has a sparse dyadic jump recurrence, one Bernoulli factor already
present in `rawCore` fills the dyadic gaps:

```lean
Swarm.BBFM7.PositiveCoreUniform.rawCore_recurrence
```

states

```text
rawCore (m+1)
  = uniform (2 * jumpLength m) * halfCore m
    + (1+X)^(2*m+2) * (numB (m+1)).comp (X^2).
```

Thus the geometric part of the raw positive-core recurrence is an ordinary
uniform convolution, not a sparse convolution.  This removes the dilated-uniform
object at the raw level and is the intended induction geometry.  The remaining
problems are now quantitative: shape/PC control of `halfCore`, binomial
refinement of the smoothing summand, and synchronized addition; no terminal
proof is implied by this algebraic reduction.

### Corrected raw-recurrence ingredient scan

A corrected indexing scan of the exact raw recurrence through `m=60` found, for
every `5≤m≤60` and every internal coefficient index:

* the ordinary-uniform geometric summand
  `uniform (2*jumpLength(m-1)) * halfCore (m-1)` is coefficientwise LC;
* the full binomial smoothing summand
  `(1+X)^(2m) * (numB m).comp (X^2)` is coefficientwise LC; and
* the pointwise mixed-LC inequality
  `A_{k-1}B_{k+1}+B_{k-1}A_{k+1} ≤ 2A_kB_k`
  has no violations.

An earlier experimental script with incorrect recurrence indexing produced
spurious mixed-LC failures near the upper edge; those rows are superseded by
this corrected scan.  Consequently the exact three-hypothesis `add_lc` route is
empirically viable for the raw positive core.  The remaining theoretical
bottlenecks are induction through one inverse Bernoulli factor (raw/half/core)
and a proof of smoothing plus mixed-LC synchronization.  This is computational
evidence only.

## Positive-core shape and reverse transfer interface

`Swarm.BBFM7.PositiveCoreShape.halfCore_shape` now proves unconditionally that
`(1+X)*core m` is symmetric, nonnegative, and unimodal at its exact odd degree
`2*center(2*m)-1` for every positive `m`.  The proof uses the unsigned positive
core recurrence: the sparse geometric summand is transported by the existing
odd-degree geometric monotonicity theorem, while the smoothing summand is shaped
by binomial refinement of the already proved numerator shape.  Unlike the signed
residual recurrence, no alternating central correction has to be controlled.

`Swarm.BBFM7.PositiveCoreShape.rawCore_shape` immediately upgrades this to the
raw positive core `(1+X)^2*core m` at degree `2*center(2*m)`.  Thus the missing
positive-core work is curvature/power-concavity and synchronized addition, not
support, symmetry, positivity, or unimodality.

`Swarm.BBFM7.PositiveCoreReverse.halfCore_doublePC_of_positiveReverseVariation`
connects the reverse-Bernoulli variation budget on the raw core to
power-concavity of the singly smoothed core.  Together with the new shape
theorem, this is exactly the input format needed by ordinary uniform-power
convolution in the raw recurrence.  The remaining positive reverse variation
obligation is unchanged and remains unproved.

`Swarm.BBFM7.PositiveCoreGeometric.geometric_uniform_shape` now proves
unconditionally that the geometric summand
`uniform(2*jumpLength m)*halfCore m` has the exact aligned degree
`2*center(2*(m+1))`.  The companion theorem
`geometric_uniform_powerConcave_of_positiveReverseVariation` shows that this
summand has power parameter `4*m-1` once the positive reverse-variation
obstruction is proved.  Thus reverse variation is no longer merely an abstract
quotient criterion: it is sufficient for the exact geometric half of the raw
positive-core recurrence, with all shape and positivity side conditions already
discharged.
