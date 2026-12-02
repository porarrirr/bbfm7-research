# Exact transport recurrence for first-difference slopes

Issue: #55 / root #1. This is a structural result, not a terminal proof.

## Exact identities

Write `S(P)=(1-X)P`. Its coefficient at integer index `k` is the first
difference `P_k-P_{k-1}`. The new module
`Swarm/Contributions/BBFM7SlopeTransport.lean` kernel-checks two algebraic
transport identities.

For every integer polynomial `P` and `r>=1`,

```text
S((1+X)^r P(X^2)) = (1+X)^(r-1) (S P)(X^2).
```

Indeed `(1-X)(1+X)^r=(1+X)^(r-1)(1-X^2)`. Consequently the exact even
recurrence becomes

```text
S(numB(2m)) =
    jump(m-1) S(numB(2m-2))
  + (1+X)^(2m-1) (S(numB m))(X^2).
```

This is not another decomposition of the original coefficients: it is a
positive convolution recurrence for the first-difference sequence itself.
The geometric summand is convolved by the dyadic uniform jump factor, while
the smoothing summand is a binomial heat refinement of a half-index slope
sequence.

## Parameter alignment

The source slope invariant needed by `BBFM7SlopePC.revised_of_slope_pc` is
PC(n-2). If the half-index `numB m` has slope PC parameter `m-2`, then the
minimal refinement parameter for its slope polynomial is `m-1`. The actual
slope refinement exponent above is `2m-1`, leaving exactly `m` additional
Bernoulli factors and therefore the target parameter

```text
(m-2)+m = 2m-2.
```

Thus the quantitative strength required by the terminal slope reduction is
exactly the strength transported by the heat refinement. This alignment is
not visible in the original coefficient recurrence, where the mixed summand
problem appears as an arbitrary synchronization inequality.

The same reflection caveat as in the reflected-uniform route remains:
`S(numB n)` is positive only on the lower half and anti-positive after
reflection, so the protected positive-shape refinement theorems cannot be
applied as black boxes. The missing mathematical step is a signed/reflected
dyadic-binomial refinement theorem with enough quantitative control of the
mixed term between the two positive convolution branches.

## Evidence and relation to prior scans

The exact scans recorded in `reflected-slope-kernel.md` remain relevant:
individual/full-sum slope PC passed the documented rectangles, while the
independent mixed-PC inequality at the original parameter fails first in
that scan at `n=4916,k=14`. Therefore the transport recurrence does not
trivialize the problem. Its use is to replace the ad hoc mixed-coefficient
slope obstruction by a recursion for the same object on both branches, with
the exact parameter alignment above.

Kernel-checked endpoints:

```text
Swarm.BBFM7.SlopeTransport.slopePolynomial_binomial_refinement
Swarm.BBFM7.SlopeTransport.slopePolynomial_numB_even
Swarm.BBFM7.SlopeTransport.firstDifference_numB_even
```

All three depend only on `[propext, Classical.choice, Quot.sound]` in the
local build.

## Curvature transport

The linear second-difference operator has an even cleaner exact transport law.
Write

```text
D(P)=(1-X)^2P.
```

Since `(1-X)^2(1+X)^r=(1+X)^(r-2)(1-X^2)^2`, binomial refinement satisfies

```text
D((1+X)^r P(X^2))=(1+X)^(r-2)(D P)(X^2)      (r≥2).
```

Consequently the even recurrence gives the kernel-checked identity

```text
D(numB(2m)) =
    jump(m-1) D(numB(2m-2))
  + (1+X)^(2m-2) (D(numB m))(X^2).
```

The coefficient of `D(P)` at `z+2` is the negative discrete curvature
`P(z+2)-2P(z+1)+P(z)`. Thus this is an exact signed heat/transport recurrence
for the curvature obstruction itself, not merely for the first-difference
slope. It is important because curvature is linear: no mixed quadratic cross
term occurs at the level of the operator recurrence. The remaining problem is
therefore sharply focused on proving enough signed positivity/negativity of the
dyadic-binomial curvature heat in the central band. Outside that band the
uniform-window and edge machinery already gives several local controls.

Formalized in `Swarm.Contributions.BBFM7CurvatureTransport`:

- `secondDifferencePolynomial_binomial_refinement`
- `secondDifferencePolynomial_numB_even`

## Duplication/heat bootstrap hypothesis

A useful way to view the remaining binomial refinement is as repeated heat
smoothing of a duplication.  `(1+X)P(X^2)` duplicates each coefficient of `P`;
one more binomial factor gives the moving-average interpolation

```text
(1+X)^2P(X^2) :
  a_{j-1}+a_j at even positions,  2a_j at odd positions.
```

For a positive symmetric unimodal LC input this quadratic interpolation is not
universally LC: `[1,2,4,2,1]` already fails after `(1+X)^2`, but succeeds after
`(1+X)^4`.  Thus dilation is not a free closure operation; the precise cost is
a quantitative power-concavity/smoothing budget.  This sharply supports the
transport route: the exponent loss `r -> r-2` in curvature transport is the
heat budget available to repair dyadic duplication, while the reflected slope
kernel supplies the windowed PC control.  A terminal induction should therefore
track a quantitative smoothing/PC budget rather than only the sign of local
Turan defects.
