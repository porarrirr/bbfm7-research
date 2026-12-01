# Joint angular partition and actual-source curvature envelope

Root #1, task #324, claim 7300321344. This is a distinct continuation
of #347 (exact normalized lag law) and #325 (actual centered bit list).
The exact-head bases are #347 b3bcb96e1373fe546273e6e4bd0a0d11ea95245a
and #325 7b7c7db614a8406f6c88aacb042f673854fcdd58. Shared dependency blobs
agree. Eight missing Lean modules were copied unchanged from #325;
the centered-source and literal-law candidate dependencies are not
yet assumed kernel verified. #307 and #310 have pinned successful
Research verification (46560522392 and 46561304464).
The new modules are Lean candidates, not local kernel evidence.

## 1. Exact simultaneous change of measure

Let the actual dyadic capacities be m_i=floor(m/2^i), stride w_i=2^i,
and lag l_i=m_i-j_i, with j_i in the actual allowed prefix interval
and next prefix floor(j_i/2). At z in [0,1], the exact positive
relative weight is r_i=(1+z^(2w_i))/(1+z^w_i)^2. The normalized law on
the literal paths is the product of r_i^l_i divided by cutMass. This
is the same law used by jointExpect in #240/#347.

For any signed coefficients C_i,B_i, any payoff F, and initial
coordinates y,x, write E_C=y+sum C_i*l_i and X_B=x+sum B_i*l_i.
Then exact finite summation gives

    E[exp(E_C) F(X_B)] =
      exp(y) actualLagPay(r_i exp(C_i), B, F; x)/cutMass(r).

The proof is the actual conditional sum at the root, cancellation of
the continuation normalizer, then induction. No independent lags,
no reweighting by a separate approximating law. The tilted ratios
may be >1: only positivity, NOT subgeometricity, holds in general.
This identity applies also to F=1 and to arbitrary signed payoffs.

## 2. Concrete retained reserve and Taylor costs

For each literal bit (p,w), define v=p(1-p) and
a(p,w)=min(B,v*(1-cos(w theta))) for any B>=0.
A bit's retained damping factor is <= exp(-a).
The verified at-most-k-omission payment theorem of #310 yields
the following on the literal centered list, without a free bound D:

    retained_k <= exp(-A0+k B+sum_i (o_i-g_i) l_i),

where o_i=2 a(p_i,w_i), g_i=a(p_i',2w_i),
p_i=z^w_i/(1+z^w_i), p_i'=z^(2w_i)/(1+z^(2w_i)),
A0=sum_i m_i o_i. This uses every actual level, including levels with
negative o_i-g_i. It is not a product of marginal expected bounds.

For any bit cost f, exact counting gives
sum_actual f = sum_i [2(m_i-l_i) f(p_i,w_i)+l_i f(p_i',2w_i)].
Therefore an unconditional deterministic bound is
U_f=sum_i m_i max(2 f(p_i,w_i), f(p_i',2w_i)).
Use #307's actual fourth and cubic costs to obtain U,T. These
are the older verified constants, NOT the sharper unverified #329
constants. The reference-mean deficit is exactly the lag functional
L=sum_i 2w_i(p_i-p_i')l_i, and the literal phase is
(refMean-k-L)*theta.

With the retained-two telescope, |actual phase - shifted mixture|
is at most the expectation of

    exp(-A0+2B+sum_i (o_i-g_i)l_i) *
      [U+T^2/2+T |sin((refMean-k-L)*theta)|].

Apply section 1 to this whole expression, giving sourceErrorBound.
No free D,U,T,A, phase norm, variance replacement, good-event
probability, or identity of separately generated distributions.
This is an unconditional explicit pointwise inequality at every
real frequency and every original-source tilt in [0,1], conditional
only on the mathematical correctness and Lean verification of the
candidate dependency proofs. The formula is not yet a usable
uniformly positive numerical budget for all saddle parameters.

## 3. Weighted signed adverse phase without Cauchy--Schwarz

Use 4 t (X-S)_+ <= (X-S+t)^2 for t>0, pointwise under the same
exponential weight. No square root or separate phase norm. Write
J=(M0,M1,M2) for the unnormalised mass and first two moments of the
additive lag functional under the reweighted literal law.
The weighted adverse expectation, multiplied by 4t, is <=

    exp(y) [M2+2(x-S+t) M1+(x-S+t)^2 M0]/cutMass(r).

This directly gives actual_adverse_jet for X=reference mean loss
and S=refMean-k, bounding the adverse part of the actual centered
phase times retained 2. It can replace #344's separate W1/W2 and
Cauchy--Schwarz phase payment after the signed product theorem is
verified. It is not asserted that this bound is uniformly sharper:
the rational tuning and interval comparison remain.

At a layer, with child moment triple (M,M1,M2), increment c=B_i*l_i
and weight W=r_i^l_i, add

    W*(M, M1+c M, M2+2c M1+c^2 M).

This evaluates the exact quadratic, not a reference variance or
independent-geometric approximation. Prefix states can be computed
in O(sum_i m_i) arithmetic operations by cumulative sums at each
layer (the Lean definition is a mathematical recurrence, not an
optimized executable evaluator). This is useful for finite row
certificates; the unbounded m at fixed effective count still needs
a uniform analytic interval envelope.

## 4. Exact source curvature connection

The new ActualAngularIntegral module proves continuity of the
explicit envelope through the finite conditional expectation,
then candidate actual_arc_lower on any finite arc and
actual_coefficient_curvature_lower on the half-circle. The latter
compares the integral of 2(1-cos theta)*(mixGaussian-sourceErrorBound)
to pi times the actual normalized coefficient second difference
using #318's exact inversion. This is an unconditional signed LOWER
BOUND, not a proof of its positivity. Large frequencies should be
handled by #328's verified literal tail instead of applying a loose
Taylor bound everywhere. #344's joint Gaussian exact-integral
payment, signed #329/#339 costs, and rational uniform interval
replay still need integration/verification. No new N threshold,
no complete source curvature positivity or terminal theorem claimed.

## 5. Independent exact arithmetic diagnostic

Ran Python Fraction checks on 188 root/prefix/cut/tilt cases and
3784 literal paths. They verify the mixed-sign reweighting identity,
signed non-polynomial payoff, weighted quadratic moment recursion,
and adverse majorant. All comparisons are exact rational, using
rational surrogate group damping multipliers (not enclosures of
cosine or exponential); this is not a numerical curvature certificate.
Reproducer:

```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

def paths(d,m,a,b=0):
    if d==0: yield ()
    else:
        for j in range(b,a+1):
            for p in paths(d-1,m//2,j//2):
                yield (m-j,)+p
def weight(p,r):
    w=Q(1)
    for l,ri in zip(p,r): w*=ri**l
    return w
def jet(r,B,m,a,b):
    @lru_cache(None)
    def layer(i,n):
        if i==len(r): return [(Q(1),Q(0),Q(0))]*(n+1)
        child=layer(i+1,n//2)
        out=[]; acc=[Q(0)]*3
        for j in range(n+1):
            l=n-j; c=B[i]*l; W=r[i]**l; u,v,w=child[j//2]
            acc[0]+=W*u
            acc[1]+=W*(v+c*u)
            acc[2]+=W*(w+2*c*v+c*c*u)
            out.append(tuple(acc))
        return out
    if not r: return Q(1),Q(0),Q(0)
    full=layer(0,m); top=full[a]
    return tuple(x-y for x,y in zip(top,full[b-1])) if b else top
count=0; npaths=0
for m,z in product(range(1,13),[Q(1,5),Q(1,2),Q(4,5),Q(1)]):
    d=m.bit_length()
    ms=[m//2**i for i in range(d)]
    r=[(1+z**(2**(i+1)))/(1+z**(2**i))**2 for i in range(d)]
    o=[Q(2+i,4+i) for i in range(d)]
    g=[Q(4+i,5+i) if i%2==0 else Q(1,3+i) for i in range(d)]
    q=[gi/oi for gi,oi in zip(g,o)]
    rt=[ri*qi for ri,qi in zip(r,q)]
    B=[Q(i+1,2**i+1) for i in range(d)]
    base=Q(1)
    for mi,oi in zip(ms,o): base*=oi**mi
    for a in {m,m//2}:
      for b in {0,min(1,a)}:
        P=list(paths(d,m,a,b));npaths+=len(P)
        mass=sum(weight(p,r) for p in P)
        W=sum(weight(p,rt) for p in P)
        v=sum(weight(p,rt)*sum(li*bi for li,bi in zip(p,B)) for p in P)
        w=sum(weight(p,rt)*sum(li*bi for li,bi in zip(p,B))**2 for p in P)
        assert jet(rt,B,m,a,b)==(W,v,w)
        assert jet(r,B,m,a,b)[0]==mass
        S=Q(4);t=Q(3,2);lhs=Q(0);adverse=Q(0)
        for p in P:
            dp=Q(1)
            for mi,li,oi,gi in zip(ms,p,o,g):
                assert 0<=li<=mi
                dp*=oi**(mi-li)*gi**li
            Y=sum(li*bi for li,bi in zip(p,B))
            wp=weight(p,r)
            assert wp*dp==base*weight(p,rt)
            lhs+=wp*dp*(Y-S+t)**2
            adverse+=wp*dp*max(0,Y-S)
        rhs=base*(w+2*(t-S)*v+(t-S)**2*W)
        assert lhs==rhs
        assert 4*t*adverse<=rhs
        assert sum(weight(p,r)*base*weight(p,q)*(-1)**sum(p) for p in P)==base*sum(weight(p,rt)*(-1)**sum(p) for p in P)
        count+=1
print(count,npaths)
```

Local Lean/Lake/gh are unavailable and direct GitHub git DNS fails.
The mandatory local verifier cannot be executed here. Open a draft
PR only, require exact-head/base Research verification and independent
review. Keep #324 and #1 open. No protected sources modified.
