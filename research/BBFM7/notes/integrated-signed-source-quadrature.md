# Integrated signed Fourier cell weights and direct-source LC

Refs #1, #273, #280, #208, #277, #281, #286, #295.
Status: new mathematical argument, independently exact rational diagnostic,
uncompiled Lean candidate. Not a source-level completed certificate.

## 1. Remove an unnecessary terminal obligation

The direct-original-numerator route (as opposed to the positive-core
margin and sparse count absorption route) only needs nonnegative signed
curvature. Let z>0, mass>0, and c,l,r be the normalized tilted source
weights at k,k-1,k+1. The exact scaled Fourier inversion in the
CI-passing #208 (188843a6d7b35b81e00ef7ea5a0019007cf7d5f8,
Research run 46547618635) gives
lambda^3 * integral = pi*(2c-l-r). Nonnegative integral implies
2c>=l+r, hence c^2>=lr by the exact identity
4(c^2-lr)=(2c-l-r)(2c+l+r)+(l-r)^2.
Since all source coefficients are nonnegative, the normalized tilt
cancels in the product comparison. No estimate of the density integral,
no square root of N, and no prescribed normalized margin such as 3/200
are necessary to prove LC at this k. This does NOT replace a quantitative
positive-core margin when such a margin is needed for a different
argument. Pointwise upper amplitude is still needed for negative phase.

## 2. Improve the signed integral without improving the phase boxes

Suppose 0<lambda<=U, 0<=a<=b, U*b<=2, and L is a uniform lower
bound for the actual centered normalized Fourier phase on [a,b].
For t in the cell the exact nonnegative multiplier is
g(t)=2(1-cos(lambda*t))/lambda^2.
From sin(y)>=y-y^3/6 on 0<=y<=1 and cos(2y)=1-2 sin(y)^2,
we obtain t^2-U^2*t^4/12<=g(t)<=t^2.

Define J2=(b^3-a^3)/3 and J4=(b^5-a^5)/5.
The exact signed rational cell payment is
  L*(J2-U^2*J4/12) if L>=0,
  L*J2 otherwise.
It is a lower bound for the integral of g(t)*phase(t).
The sign branch is essential. Positive L uses the lower multiplier
and negative L uses the upper multiplier. This avoids computing
trigonometric endpoints or multiplying by pessimistic extrema.

The old #286 rule is (b-a)*L*a^2*(1-U^2*b^2/12) for L>=0
and (b-a)*L*b^2 otherwise. The new rule never gives a smaller
mathematical lower bound: pointwise, t^2>=a^2 and
1-U^2*t^2/12>=1-U^2*b^2/12>=0; for negative L use t^2<=b^2.
Thus all previously valid phase enclosures and tail payments remain
valid with a tighter integral. This comparison is mathematical, not a
claim of a newly executed full MPFR replay.

With fixed rational frequency endpoints x, rational phase lower bounds L,
rational U and rational tail payment T, sum the above cell payments and
subtract T. If this single rational value is nonnegative, and every L
and T has been independently proved against the actual source phase,
the new endpoint lc_of_mesh yields the original integer Turan inequality.
No density input appears in this endpoint.

## 3. Exact diagnostic

Independently executed Python Fraction checks on each of the 24 N upper
endpoints and every frequency interval for three meshes. For the original
mesh (320 cells), all 7680 pairs passed. In the positive-sign branch,
excluding a=0 where the old weight is zero, the smallest relative
increase in the positive multiplier was about 0.789756%. For negative
sign the ratio of new to old unsigned multiplier was between 1/3 and
0.992208, reducing the magnitude of the negative payment. The coarser
meshes also satisfy the dominance test, but the actual phase enclosures
may widen; no coarsened full phase certificate is claimed.

Reproducer (Python 3):
```python
from fractions import Fraction as F
from itertools import pairwise
ns=[128,136,144,153,162,172,182,193,205,217,230,244,259,275,
    292,310,329,349,370,384,408,433,460,488,512]
for mesh in [128,64,32]:
    x=[F(0)]
    while x[-1]<8:
        a=x[-1]
        x.append(a+F(1 if a<1 else 2 if a<2 else 4 if a<4 else 8,mesh))
    count=0; ratios=[]; neg=[]
    for n in ns[1:]:
        U=F(n,2048)
        for a,b in pairwise(x):
            w2=(b**3-a**3)/3
            w4=(b**5-a**5)/5
            new=w2-U**2*w4/12
            old=(b-a)*a*a*(1-U**2*b*b/12)
            assert new>=old>=0
            assert w2<=(b-a)*b*b
            if old: ratios.append(new/old)
            neg.append(w2/((b-a)*b*b))
            count+=1
    print(mesh,len(x)-1,count,float(min(ratios)-1),
          float(min(neg)),float(max(neg)))
```
Observed:
```
128 320 7680 0.007897562065669883 0.3333333333333333 0.9922078450520834
64 160 3840 0.01596277497847743 0.3333333333333333 0.9844563802083334
32 80 1920 0.032616540912248033 0.3333333333333333 0.9690755208333334
```

## 4. Verification and remaining blocker

The new module imports the verified #208 exact Fourier inversion, rather
than modifying it. Its declarations include cosine_quartic,
multiplier_bounds, cell_lower, mesh_lower, qPay_cast,
lc_of_nonnegative_curvature and lc_of_mesh. The latter is conditional
only on the literal phase enclosures, tail, exact rational acceptance,
and the natural coefficient/tilt/domain hypotheses. It is not a
certificate of the full continuous shoulder mesh.

Local Lean/Lake/gh not installed and direct git ls-remote failed DNS.
Mandatory local check_research.py cannot be executed in this environment.
The candidate awaits pinned Research verification and peer review.
An attempted full MPFR experiment could not start because the execution
session was unavailable; only the exact rational diagnostic above was
completed. Next: combine verified literal polar/lag/amplitude enclosures
with the rational interval evaluator, then compute every source-linked
qTotal (potentially using fewer frequency cells). Keep #273, #280 and #1
open.
