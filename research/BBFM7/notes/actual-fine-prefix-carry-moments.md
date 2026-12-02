# Actual fine-prefix first and second lag moments

Refs #1, #212, #160, #217, #219, #211, #273, #277. The base is the
CI-successful #211 commit ab84dd3e1e67ee3ac11c6a7521c11f0ae167926c
(Research verification 46549077306). This contribution concerns the
probabilistic omitted fine-scale term, not the already supplied
pointwise arctangent/carry inequalities or interval-grid coverage.
Status: mathematical derivation and uncompiled Lean proof candidate.
Do not claim kernel verification before the new CI passes.

## Exact full-law prefix marginal

At a literal layer of capacity m, admissible j in [lo,a], lag L=m-j,
conditional excess e=a-j, use the actual weight
r(w)^(m-j) H(j/2), where H is the full remaining completion mass.
For every increasing f, #211 layer_compare gives a bound by the
same total mass times the capped geometric payoff at rho=51/100,
provided r(w)<=rho. Neither the remaining suffix's ratios nor the
conditional path lags are required to be independent.

For the first n fine stages and d arbitrary suffix stages define
prefixPay with suffix cutMass as its exact terminal value. The
identity prefix_eq_actual shows that this is the original full
actualLagPay whenever the payoff coefficients vanish on the suffix.
This remains valid for the deleted-root cutoff lo=1 as well as lo=0.

## Moment supermajorant

For a capped geometric G with ratio 51/100 and any cap K, the
first and second raw moments are bounded by their uncapped values:
E G <= 51/49 < 3/2 and E G^2 <= 7701/2401 < 4.
For nonnegative A,B, therefore,
E(A+B G) <= A+(3/2)B,
E(A+B G)^2 <= (A+2B)^2.
The latter follows by expanding the square, not by claiming that
G<=2 pointwise or stochastically.

Let p bound the current minimum lag. If an actual excess is e,
the actual lag is at most p+e, and the next minimum lag is at
most (p+e+1)/2 by #211 minimum_lag_next. Backward induction applies
layer_compare to the increasing affine-power continuation
(A+B e)^k, k=1,2. Each stage can thus replace e by g=3/2 or g=2
in this particular moment majorant. All coefficients of the
backward affine bound are nonnegative because the carry weights
b(w) are nonnegative. At the root p=0, the deterministic upper
recursion p'=(p+g+1)/2 preserves 0<=p<=g+1. Hence p+g<=2g+1.
For S=sum of the n nonnegative fine weights, the exact unnormalized
joint first moment is bounded by 4 S times the full mass, and the
second moment by (5 S)^2 times the full mass. This uses no bound
on the suffix ratios. Taking b supported on one fine stage gives
the corresponding first moment <=4 and RMS <=5 after normalizing.

## Omitted positive carry

For t_i=lambda*2^i and beta>=0, #217 gives
0<=b_i<=2 beta t_i^2 on the omitted fine scales, and #219 gives
the real and modulus-reweighted small ratio bound (the literal
modulus ratio identity in #265/#261 still needs a verified
connection). The dyadic sum telescopes exactly:
sum b_i <= (2 beta/3) ((lambda 2^n)^2-lambda^2).
If lambda 2^n <= 1/4096, this is at most 2 beta/(3*4096^2),
in particular at most 2 beta/4096^2. Thus the omitted
carry RMS is bounded by 10 beta/4096^2 as required in #160.
The new Lean theorem actual_omitted_carry states precisely the
unnormalized squared inequality on actualLagPay, with the
ratio and carry inequalities exposed as hypotheses. It does not
yet identify those hypotheses with the particular Bernoulli
complex evaluation by importing the separate pending branches.

## Reproducible exact diagnostics

Executed the following independent Python Fraction dynamic program.
It computes the full continuation mass and the first and second
weighted lag moments, including a suffix with ratios as large as
3/2, which must not be treated as a small-ratio prefix.

```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
rho=F(51,100)
checks=0; max1=F(0); max2=F(0)
for m,n,d,lo,pattern in product(range(1,25),range(1,5),range(0,4),(0,1),range(4)):
    r=tuple([rho if pattern%2 else F(1,2)]*n+[F(3,2) if pattern//2 else F(3,4)]*d)
    b=tuple([F((i+1)**2,2**i) if pattern%2 else F(1 if i==n-1 else 0) for i in range(n)]+[F(0)]*d)
    @lru_cache(None)
    def rec(i,M,a,l):
        if i==n+d:return F(1),F(0),F(0)
        H=E=S=F(0)
        for j in range(l,a+1):
            wt=r[i]**(M-j);h,e,s=rec(i+1,M//2,j//2,0);v=b[i]*(M-j)
            H+=wt*h;E+=wt*(e+v*h);S+=wt*(s+2*v*e+v*v*h)
        return H,E,S
    H,E,S=rec(0,m,m,lo);B=sum(b)
    assert H>0 and E<=H*4*B and S<=H*(5*B)**2
    max1=max(max1,E/(H*B));max2=max(max2,S/(H*B*B));checks+=1
print('PASS',checks,'exact joint path laws; max normalized first moment',float(max1),'max normalized second moment',float(max2))
for K in range(201):
    mean=sum((1-rho)*rho**i*i for i in range(K))+rho**K*K
    second=sum((1-rho)*rho**i*i*i for i in range(K))+rho**K*K*K
    assert mean<=F(3,2) and second<=4
print('PASS 201 capped geometric laws; uncapped mean',rho/(1-rho),'second',rho*(1+rho)/(1-rho)**2)
```

Actual output:
```
PASS 3072 exact joint path laws; max normalized first moment 1.42626976703399 max normalized second moment 4.093392276086777
PASS 201 capped geometric laws; uncapped mean 51/49 second 7701/2401
```

These are diagnostics only. No floating-point operation influences
the assertions. The displayed maxima are rounded floats.

Local Lean/Lake/gh absent; git ls-remote fails DNS. The mandatory
local check_research.py cannot run in this environment. Only new
contribution/note paths added relative to the #211 parent.
Next: run pinned verification, repair any elaboration errors,
connect the actual phase ratios/carries, then use this fine prefix
bound for the initial lag and omitted term of the 19-level
signed-square checker. Keep #212 and #1 open. Do not merge the
stack before reviewing the parent and current CI.