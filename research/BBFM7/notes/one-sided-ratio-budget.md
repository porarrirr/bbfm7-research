# One-sided curvature budget for the exact source recurrence

Root #1, related to #35 and #45. This is a partial mathematical result,
not a resolution. The module is `Swarm/Contributions/BBFM7OneSidedRatio.lean`.

## Exact elimination of a recurrence coefficient

At output parameter n=2m+2, let A=jump(m)*numB(2m) and
B=(1+X)^(2m+2)*numB(m+1)(X^2). For any k, use the triples
(a,b,c) and (d,e,f) for A and B. The exact source recurrence is A+B.

Assume a>0, d>=0, and ac<=b^2 (geometric LC). Write

    CrossCap := a^2*f+d*b^2 <= 2*a*b*e
    TotalCap := (a+d)*(b^2+a*f) <= a*(b+e)^2.

The first bound implies ordinary mixed LC, because

    a*(2*b*e-a*f-d*c)
      = (2*a*b*e-a^2*f-d*b^2)+d*(b^2-a*c).

For f>0 it has the square-discrepancy interpretation

    (a*f-b*e)^2 <= b^2*(e^2-d*f).

This follows by the exact identity

    b^2*(e^2-d*f)-(a*f-b*e)^2
      = f*(2*a*b*e-a^2*f-d*b^2).

The weaker TotalCap proves LC of A+B directly, without any independent
LC assumption on B:

    a*((b+e)^2-(a+d)*(c+f))
      = (a+d)*(b^2-a*c)
        + (a*(b+e)^2-(a+d)*(b^2+a*f)).

Indeed, over nonnegative real triples with fixed a,b,d,e,f and a>0,
the minimum of the total defect over 0<=c<=b^2/a is exactly at
c=b^2/a. Thus this is the sharp criterion that eliminates c given
only geometric LC. It is different from imposing positivity on
every mixed PC term or using just an unweighted slope bound. CrossCap
plus B LC implies TotalCap, but TotalCap alone suffices.

For PC at parameter p, use the exact right cap for A at parameter q:

    L_q = b+(q-1)*a
    M_q = b*((q+1)*b-a)
    L   = b+e+(p-1)*(a+d)
    M   = (b+e)*((p+1)*(b+e)-a-d).

If p,q>=1, a,d,e>=0, b>0 and PC_q(a,b,c), then c*L_q<=M_q.
Consequently

    L_q*(M-L*f) >= L*M_q

implies PC_p of A+B. This is the sharp analogous one-sided cap over
nonnegative real c when the admissible interval is nonempty. The Lean
lemma uses integral polynomial inequalities rather than division.

## First edge and source-level reduction

For A and B at output n=2m+2 (m>=2), the exact low-coefficient identities
give

    a = coeff_0(numB(2m)), b = coeff_1(numB(2m)),
    m*a <= b <= 2*m*a,
    d = b_partition(m+1), e = (2m+2)*d,
    f = choose(2m+2,2)*d + coeff_1(numB(m+1))
      <= 2*(m+1)^2*d.

The lower ratio uses the weighted-mean bound in BinaryMoments, and the
upper ratio uses the existing exact first-balance theorem. Multiplying
out (b-m*a)*((3*m+4)*a-b)>=0 and (m^2-2)*a^2>=0 gives

    b^2+2*(m+1)^2*a^2 <= 2*(2*m+2)*a*b,

which proves actual CrossCap at k=1. It is not a new first-edge LC
result (the latter is already known); it establishes the stronger
one-sided cap at this boundary.

The source-level endpoint `conjecture_of_residual_and_totalCap` replaces
the two separate smoothing LC and weak mixed-LC obligations of the
ordinary synchronization route by a single five-coefficient
`SourceTotalCap m` condition. Existing geometric LC follows from
previous residual LC. The theorem still needs finite even-n bases,
residual LC for every m>=49, and TotalCap for every m>=49 and
2<=k<=center(2m+2). None of these universal hypotheses is asserted
unconditionally by this contribution. In particular it is not the
registered terminal theorem.

## Exact integer screen

Two independent ranges of actual recurrence triples (parameter here is
n=2*t, i.e. t=m+1 in the source definition):

- Every lower-half internal k, including center, for even 100<=n<=512:
  225735 triples, zero negative CrossCap, TotalCap, or PCTotalCap
  (p=2n-1, q=p or q=n-1).
- Every 1<=k<=40 for even 100<=n<=20000: 398040 triples, zero negative
  margins of those same four criteria.

The tests compute both summands directly from the source recurrence, not
by estimating ratios numerically. They provide finite computational
evidence only, not Lean certificates. The earlier mixed-PC counterexample
at n=4916,k=14 lies inside the truncated scan.

An important failure: replacing f by its generic PC_(n-1) upper cap
does NOT suffice. In the complete lower-half scan, the CrossCap with this
substitution fails 2331 times (first n=128,k=232); TotalCap fails 786
times (first n=128,k=368); the two-cap PC criterion with p=2n-1 fails
1060 times (first n=128,k=328). Thus one cannot deduce the desired
actual budgets merely from abstract smoothing PC and left ratios.
The actual f passes at all these positions. Source-specific smoothing
curvature beyond the global PC lower bound is needed in the dyadic
middle region.

Reproduction (Python arbitrary-precision integers; no floating-point
comparison):

```python
from math import comb

def scan(limit, cutoff=None):
    rows = [[1]]
    failures = [0] * 7
    first = [None] * 7
    tested = 0
    for t in range(1, limit+1):
        n = 2*t
        qjump = 2*(t & -t)
        prev, half = rows[-1], rows[t//2]
        L = len(prev)+2*(qjump-1)
        if cutoff is not None:
            L = min(L, cutoff+2)
        A, B = [0]*L, [0]*L
        for i, x in enumerate(prev):
            for j in range(min(qjump, (L-i+1)//2)):
                A[i+2*j] += x
        w = [comb(n,j) for j in range(min(n+1,L))]
        for i,x in enumerate(half):
            for j,v in enumerate(w[:max(0,L-2*i)]):
                B[2*i+j] += x*v
        rows.append([a+b for a,b in zip(A,B)])
        if t < 50:
            continue
        p,s = 2*n-1,n-1
        end = (L+1)//2 if cutoff is None else cutoff+1
        for k in range(1,min(end,L-1)):
            a,b,c = A[k-1:k+2]
            d,e,f = B[k-1:k+2]
            assert min(a,b,c,d,e,f)>0
            LA,MA = b+(p-1)*a, b*((p+1)*b-a)
            LS,MS = b+(s-1)*a, b*((s+1)*b-a)
            LB,MB = e+(s-1)*d, e*((s+1)*e-d)
            T = b+e+(p-1)*(a+d)
            M = (b+e)*((p+1)*(b+e)-a-d)
            margins = [
                2*a*b*e-a*a*f-d*b*b,
                a*(b+e)**2-(a+d)*(b*b+a*f),
                LA*(M-T*f)-T*MA,
                LS*(M-T*f)-T*MS,
                2*a*b*e*LB-a*a*MB-d*b*b*LB,
                a*((b+e)**2*LB-(a+d)*MB)-(a+d)*b*b*LB,
                LA*LB*M-T*(MA*LB+MB*LA),
            ]
            tested += 1
            for j,v in enumerate(margins):
                if v<0:
                    failures[j] += 1
                    if first[j] is None:
                        first[j] = (n,k)
    print(tested, failures, first)

scan(256)
scan(10000,40)
# 225735 [0,0,0,0,2331,786,1060]
# 398040 [0,0,0,0,0,0,0]
```

The use of truncation is exact for low-degree coefficients, since the
recurrence uses only nonnegative exponents. No terminal result is claimed.

## Verification and remaining work

The new module is candidate Lean code. Static forbidden-token inspection
passed. Local Lean/lake/gh are unavailable and direct GitHub DNS lookup
fails in this environment, so `python3 scripts/check_research.py --base
origin/main` could not be executed. A draft PR must pass Research
verification before merging. No protected source has been modified.

Next mathematical step: establish SourceTotalCap for arbitrary m,k,
e.g. use the square-discrepancy criterion with quantitative curvature of
the actual binomially smoothed B, while separately completing residual
LC. The finite failures of the abstract two-cap bound rule out using
only the existing global PC_(n-1) smoothing guarantee.
