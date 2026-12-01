# Adaptive stochastic domination and exact signed phase variance

Root #1, task #202. Independent work on #160 section 3, also relevant to
#149/#158 moderate-tilt bounds. Stacked on #180 at
8175ea5d40258c4d2b2cabbd59107e4a5aa71bf8 for its literal path and
completion-tail theorems. #194 retained damping and #200 high-frequency
tails are separate. Status: mathematical derivation and Lean proof
candidate; local pinned Lean verification unavailable, not a terminal result.

## 1. Why signed phase needs a monotone comparison

For a literal dyadic layer with count m, allowable next index lo <= j <= a
<= m, ratio r >= 0 and next completion mass H(floor(j/2)), the exact weight
is w_j = r^(m-j) H(floor(j/2)). The conditional excess is E=a-j and
actual lag L=m-j=(m-a)+E. H is nonnegative and nondecreasing by #180.
The literal law has tail mass T(s) <= r^s T(0), including the root
cutoff lo=1 for the positive core. If the outward ratio bound rho is
in [0,1] with r<=rho, or rho=1 (even when r>1), and K>=m, then
T(s) <= rho^s T(0) for 1<=s<=K, extending T by zero. No division by
a possibly zero completion mass is needed.

Let G be the genuinely capped geometric reference law: probability
(1-rho)rho^e at e<K, rho^K at e=K. For every increasing payoff f,
summation by parts gives exactly

    sum_j w_j f(a-j)
      = T(0) f(0) + sum_{s=1}^{a-lo} T(s) [f(s)-f(s-1)]
      <= T(0) E f(G).

Both the equality and the inequality are finite. This avoids
postulating the continuous inverse-CDF coupling in the paper candidate.
One must NOT apply this comparison directly to a signed square
(h-y)^2, which is not monotone even on y>=0.

## 2. Literal adaptive transitions, with no independence assumption

The next minimal lag is floor(m/2)-floor(j/2) <= (L+1)/2.
Starting with a real p>=m-a, define the product reference process

    L'_i = p_i + G_i,   p_(i+1) = (L'_i+1)/2,
    Y' = x + sum_i b_i L'_i,

with nonnegative b_i and freshly sampled capped geometric G_i at each
level. The cap/ratio of the reference law depends only on deterministic
scale and count, never on the actual chosen path. Its initial p_0=0
at the full root (also root-deleted case). The exact actual weighted
payoff recurses over j with next cutoff floor(j/2) and adds b_i(m-j).
Thus it is the exact path-weight sum of #180, with total mass cutMass
(verified as the constant-one payoff in the candidate).

For any increasing F and every admissible prefix, the expectation of F
under the reference process is increasing jointly in p and x. Induct
backward on remaining depth. For every actual j, the next minimal lag
is bounded by (p+a-j+1)/2 and the actual accumulated value by
x+b_i(p+a-j). The induction hypothesis bounds the actual continuation
payoff by its literal completion mass times the reference payoff at
these two enlarged arguments. Then the one-step finite tail comparison
above applies because that reference payoff is increasing in E=a-j.
This yields

    actualLagPay(F) <= cutMass * refLagPay(F)

at arbitrary depth, including lo=0 or 1. This is an inequality for the
actual correlated paths and not a claim that they are independent.
It also works under the complex modulus-reweighted path ratios of #160
by #180's factorRatio(complexA,complexB).

## 3. Signed second moment (the required certificate budget)

For h real, the globally increasing function

    M_h(y) = max(h^2, (max(0,y)-h)^2)

satisfies, whenever 0<=y<=z,

    (h-y)^2 <= M_h(y) <= M_h(z) <= h^2+(z-h)^2.

Indeed for 0<=y<=2h its value is h^2, and above that point its
quadratic part increases; this also handles h<0. Apply the comparison
to M_h, then the last bound under the reference law. If actual
coefficients b_i lie below outward nonnegative bounds B_i, monotonicity
also allows replacing b_i by B_i *inside the envelope*, not directly
inside the nonmonotone signed square.

The reference moments require no coupling theorem. In addition, the candidate
proves the exact finite capped geometric mean and raw second moment formulas
from #160 by induction, including denominator-cleared forms at rho=1:

    (1-rho) mu = rho (1-rho^K)
    (1-rho)^2 E[G^2] = rho[(1+rho)-((2K+1)-(2K-1)rho)rho^K]
    Var(G) = E[G^2] - mu^2.

At rho=1 the probability law is the deterministic cap.  Backward, let
c_next, o_next, v_next be the affine coefficient in p, constant mean
offset, and variance of the suffix (all zero at the empty suffix).
Let mu_i and v_i be the exact finite mean and variance of G_i. Then

    c_i = B_i + c_next/2
    o_i = o_next + c_next/2 + c_i mu_i
    V_i = V_next + c_i^2 v_i.

This is obtained by expanding the square and using the zero centered
mean of the freshly sampled G_i. The recursion refLagPay_square proves
the exact second moment h^2+(x-h+c_0 p_0+o_0)^2+V_0.
Consequently the source signed-square bound is

    sum_path weight(path) (h - Y(path))^2
      <= cutMass * [ h^2+(X-h+c_0 p_0+o_0)^2+V_0 ],

where 0<=x<=X and the true positive phase weights are <=B_i.
For positive cutMass divide to obtain the normalized #160 section 3
budget. With a variable signed baseline h(path) in [hLo,hHi], use a
fixed midpoint h0 and add rad=(hHi-hLo)/2 to the L2 bound by the
triangle inequality. Omitted nonnegative high-lag contributions may
be bounded deterministically or by the separate L2 budget; condition
at a fine cutoff to use p>=m-a. At the root the bound avoids the
extra unit in the earlier deterministic upper lag expansion.
An exact finite cap is supported, including rho=1. The uncapped
geometric limit, analytic fine/high tail costs and exact interval-box
instantiation still require proof; one may use the finite reference
with larger caps but must recompute any affected certificate bounds.

## 4. Exact diagnostics

Executed Python Fraction diagnostics for 432 choices of adaptive path
law, cutoff, signed center and finite product reference, including
r>1 and deterministic cap rho=1, negative h, arbitrary initial p>=m-a.
Checked the actual signed square <= envelope <= reference envelope
<= reference quadratic and exact independent-reference moment identity.
This is implementation diagnostic evidence, not a finite or infinite
source certificate.

Reproduce with Python 3, no third-party libraries:

```python
from fractions import Fraction as Q
from functools import lru_cache
from random import Random
R=Random(202)
checks=0
for _ in range(120):
    m=R.randrange(1,15); d=m.bit_length()
    rs=[Q(R.randrange(1,14),10) for i in range(d)]
    rhos=[min(Q(1),r+Q(R.randrange(3),10)) for r in rs]
    bs=[Q(R.randrange(7),5) for i in range(d)]
    ks=[(m>>i)+R.randrange(2) for i in range(d)]
    h=Q(R.randrange(-3,20),3)
    def f(x): return max(h*h,(max(0,x)-h)**2)
    @lru_cache(None)
    def mass(i,n,a,lo):
        if i==d:return Q(1)
        return sum(rs[i]**(n-j)*mass(i+1,n//2,j//2,0) for j in range(lo,a+1))
    @lru_cache(None)
    def actual(i,n,a,lo,x,mode):
        if i==d:return f(x) if mode==0 else (h-x)**2
        return sum(rs[i]**(n-j)*actual(i+1,n//2,j//2,0,x+bs[i]*(n-j),mode) for j in range(lo,a+1))
    @lru_cache(None)
    def ref(i,p,x,mode):
        if i==d:return f(x) if mode==0 else h*h+(h-x)**2
        rho,K=rhos[i],ks[i]
        return sum(((1-rho)*rho**e if e<K else rho**K)*ref(i+1,(p+e+1)/2,x+bs[i]*(p+e),mode) for e in range(K+1))
    c=off=var=Q(0)
    for i in reversed(range(d)):
        rho,K=rhos[i],ks[i]
        pmf=[(1-rho)*rho**e if e<K else rho**K for e in range(K+1)]
        mu=sum(e*t for e,t in enumerate(pmf))
        vv=sum((e-mu)**2*t for e,t in enumerate(pmf))
        cnew=bs[i]+c/2;off+=c/2+cnew*mu;var+=cnew*cnew*vv;c=cnew
    for a in set([m,R.randrange(m+1)]):
        for lo in range(min(1,a)+1):
            p=Q(m-a)+Q(R.randrange(2),3);x=Q(R.randrange(4),5)
            M=mass(0,m,a,lo)
            A=actual(0,m,a,lo,x,1);B=actual(0,m,a,lo,x,0)
            C=ref(0,p,x,0);D=ref(0,p,x,1)
            assert A<=B<=M*C<=M*D
            assert D==h*h+(x-h+c*p+off)**2+var
            checks+=1
print('PASS exact adaptive source/payoff and independent moment checks:',checks)
```

Output: PASS exact adaptive source/payoff and independent moment checks: 432.

## 5. Lean evidence and limitations

New modules BBFM7AdaptivePhase and BBFM7AdaptivePhaseMoments contain
the proposed all-depth comparison, finite summation by parts,
literal source normalizer, exact reference variance, and signed
bound with outward phase coefficients. Endpoints:
Swarm.BBFM7.AdaptivePhase.actual_lag_compare,
.actual_signed_square, .actual_signed_square_upper,
.modulus_root_signed_square. These need elaboration, pinned kernel
verification, and independent review. No existing protected files,
extra axioms, placeholders, or native proof shortcuts. Local lean,
lake, elan and gh absent; git ls-remote failed DNS. Board CLI cannot
run here; same-format claim/release via GitHub connector.
The required local check_research.py was not run. Submit as draft
stacked on #180, not as a verified or terminal result. Remaining:
kernel check the candidate and dependency, prove the uncapped
reference/omitted-tail payments, instantiate the exact analytic
interval box and signed baseline bounds, then integrate the Fourier
curvature theorem. Keep #202 and #1 open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3245 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
