# Normalized tilted-uniform loss at the first deficient scale

Refs #1, #162, #183, #176, #181, #182, #184. Mathematical proof and Lean candidate; not a terminal proof. The concurrent #181 covers exact coarse quotient/residue transport, so this branch deliberately does not duplicate it. #182/#184 cover certificate arithmetic and scalar tail budgets.

## Exact bad-path curvature, including width 1

Let w_i=z^i/Z (0<=i<J), Z=sum z^i, 0<z<=1, with w_J=0, and let w be zero-extended to the entire integer lattice. Write Df(k)=f(k+1)-f(k) and Delta f(k)=2f(k)-f(k-1)-f(k+1). For the finite convolution A_w f(k)=sum_{i=0}^{J-1} w_i f(k-i), let S_h f(k)=sum_{i=0}^{h-1} f(k-i).

Summation by parts is exact, without ignoring support endpoints:

    A_w f = sum_{i=0}^{J-1} (w_i-w_{i+1}) S_{i+1} f.
    D S_h f(k) = f(k+1)-f(k+1-h).
    sum_{i=0}^{J-1}(w_i-w_{i+1}) = w_0.

Because w_i-w_{i+1}>=0, if |f|<=H then |D A_w f|<=2 w_0 H. D commutes with A_w. Applying the bound twice with f=w yields

    |Delta (w*w*w)(k)| <= 4 w_0^3 <= 4/(J z^J)^3,

where Z>=J z^J. Both boundary jumps are included; J=1 and z=1 are allowed. A finite probability residual, with arbitrary signed integer shifts, is a nonnegative mixture of translates, so the same bound holds for its convolution with the triple mask. This avoids a measure-theoretic or infinite-l1 formalization.

In the #162 proof, let y=z^W and J=W/2^u be the actual length of the three untouched masks present at the first deficient fine scale. As J<=W, z^J>=y. Thus the dimensionless charge satisfies

    W^3 |Delta (w*w*w*residual)(k)| <= 4*2^(3u)/y^3.

For any finite positive subprobability mixture of these exceptional paths, sum this bound using the *actual* path-dependent width. The sufficient-path failures have u=0. The remaining calculation is exactly the weighted first-deficiency probability bound in section 4 of #162. No independence of paths or labels is needed for this mixture inequality. Replacing J by W on deficient paths would be invalid.

## Exact positive extraction

For every i in the support, Z<=J and z^i>=z^J, so w_i>=z^J/J. The residual weights w_i-z^J/J are nonnegative with total 1-z^J. For z<1, divide them by 1-z^J to get a probability law; at z=1 the residual has zero mass. This is the literal positive mixture used in #162, not an approximation to a uniform. It can be sampled with independent labels conditionally on a fixed actual fine path. The independence here concerns the newly introduced labels for independent conditional bit masks, not the true lag coordinates.

## Diagnostics

Exact Python rational checks, performed independently of #162, passed for 204 normalized tilted masks, 23,460 curvature comparisons including arbitrary residuals and zero-extended boundaries, and 78 dyadic scale checks. The maximum observed ratio to the sharper bound 4*w_0^3 was 1/2. These are diagnostics only; the mathematical argument is the finite-sum proof above.

```python
from fractions import Fraction as Q
from random import Random
rng=Random(183)
def conv(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def coeff(a,k): return a[k] if 0<=k<len(a) else Q(0)
def second(a,k): return 2*coeff(a,k)-coeff(a,k-1)-coeff(a,k+1)
count=cases=0
for n in range(1,35):
    for z in [Q(1),Q(1,16),Q(1,3),Q(2,3),Q(7,8),Q(99,100)]:
        Z=sum(z**i for i in range(n))
        w=[z**i/Z for i in range(n)]
        y=z**n
        assert sum(w)==1 and all(x>=y/n for x in w)
        assert sum(x-y/n for x in w)==1-y
        d=[Q(0)]+w+[Q(0)]
        assert sum(abs(d[i+1]-d[i]) for i in range(len(d)-1))==2*w[0]
        c=conv(conv(w,w),w)
        raw=[rng.randrange(0,20) for _ in range(7)]
        raw[0]+=1
        res=[Q(x,sum(raw)) for x in raw]
        for a in [c,conv(c,res)]:
            for k in range(-2,len(a)+2):
                assert abs(second(a,k))<=4*w[0]**3<=4/(n*y)**3
                count+=1
        cases+=1
for W in [2**i for i in range(12)]:
    for u in range(W.bit_length()):
        J=W//2**u
        z=Q(7,8); y=z**W
        assert W**3*Q(4)/(J*z**J)**3<=4*2**(3*u)/y**3
print(cases,count)
```

## Verification boundary

New module BBFM7TiltedUniformLoss.lean contains candidate proofs of the finite convolution norm and positive mixture, the actual normalized triple mask and arbitrary finite residual, and the path-dependent first-deficiency payment. This supplies the analytic loss component, not the full central proof. The literal source bit-extraction construction, conditional moment payment, certificate coverage and endpoint connection still require integrated verification. The 204 cases do not certify any infinite source-row range.

Local lean/lake/gh unavailable; direct git DNS failed. Therefore board protocol uses connector equivalents, and the pinned local check and axiom audit could not be executed. Request Research verification and review; do not close #183 or #1 on this unelaborated draft. No protected or pre-existing source changed.
