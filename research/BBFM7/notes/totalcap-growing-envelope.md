# Growing-envelope proof of the exact total cap

Root #1. This is a partial kernel-checked result, not a resolution.

## Why the total cap replaces the mixed-slope inequality

The exact addition step for

```text
A=jump(m)*numB(2m),
B=(1+X)^(2m+2)*numB(m+1)(X^2)
```

does not need an independent LC/PC theorem for `B` or the full mixed-PC slope
inequality.  `BBFM7OneSidedRatio` eliminates the unknown right coefficient of
`A` using geometric LC and reduces addition to the five-coefficient sharp cap

```text
TotalCap(a,b,d,e,f):
  (a+d)*(b^2+a*f) <= a*(b+e)^2.
```

For positive coefficients write

```text
x=a/d,  r=b/a,  s=e/d,  t=f/e.
```

Exact division by `a*d^2` gives

```text
a*(b+e)^2-(a+d)*(b^2+a*f)
  = a*d^2 * ((x+1)*s*(s-t)-x*(s-r)^2).
```

Since `x>0`, the sufficient inequality

```text
(s-r)^2 <= s*(s-t)
```

implies `TotalCap`.  Thus the essential synchronization hypothesis is a
square of the ratio error controlled by the adjacent-ratio curvature of the
smoothing summand.  This is strictly weaker and structurally better aligned
than the independent mixed slope product.  It also explains why the earlier
mixed-PC counterexamples do not refute the total-cap route.

## Kernel-checked growing region

`Swarm/Contributions/BBFM7TotalCapEnvelope.lean` proves:

- `totalCap_real_of_square_error`: the exact real normalization above;
- `edge_error_square_budget`: in the growing edge envelope
  `512 <= k`, `256*k^3 <= m^2`, the previous ratio-error bound
  `3+5*m/k^2` is dominated by the product of the smoothing ratio lower bound
  and curvature lower bound;
- `growing_totalCap`: the exact integer total cap for the recurrence summands
  under the same local power-concavity hypotheses used by the ratio envelope;
- `source_totalCap_growing`: the same theorem at literal
  `SourceTotalCap` indexing, with `m+1` as the recurrence parameter.

The proof uses the existing exact ratio-error theorem and smoothing-ratio
curvature theorem.  It does not assume the full mixed-slope inequality.

## Remaining obstruction

This is not yet a terminal induction step.  The cap is the sharp ordinary-LC
cap.  Quantitative power-concavity requires the stronger finite-parameter
`PCTotalCap`; its normalized expansion has lower-order terms in `p`, so the
present square-error budget is not by itself a complete PC addition theorem.
The remaining regions are also substantial: fixed low edges, the non-growing
middle, and positions outside the current ratio-envelope hypotheses.  Still,
the result replaces the too-strong mixed-slope target by the exact weakest
five-coefficient cap and verifies that cap in a nonzero asymptotic region.

Exact computational evidence in `one-sided-ratio-budget.md` remains stronger
than the proved region: no negative actual `TotalCap`/`PCTotalCap` margin was
found in the documented large scans.  Those scans are evidence only, not Lean
certificates.
