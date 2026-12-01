# Exact joint lag moment transport for the central certificate

Root #1, task #175, dependencies #176 and #162. Claim 7285346793.
This is a mathematical proof and a new Lean candidate, not a kernel-verified
source curvature theorem. The branch starts from #176 head
5e569a874708f5c82f4c73a769f0c111fabee01d. The later #176 repair head
23659491d1fe05eb544bbc5be346e2ea21130698 retains the same two-step
theorem interface; CI should evaluate the stacked diff against that base.

## 1. Eliminate the actual finite tail summation gap

For the literal conditional excess weight w(e) from #176, extend it by
zero beyond its finite cap. At any fine local tilt x with 3/5<=x<=1 and
3/8<=x^2, #176 gives w(e+1)<=alpha*w(e) and w(e+2)<=t*w(e), with
alpha=8/15, t=4672/27225. This holds including the last fine level,
and for both root lower caps b=0,1.

Write W=sum w(i), S1=sum i*w(i), S2=sum i^2*w(i), T_j=sum w(i+j).
All sums are finite, over the same zero-extended range. Exact index
shifts give

    S1 = T1 + T2 + sum i*w(i+2)
    S2 = T1 + 3*T2 + sum (i^2+4*i)*w(i+2).

These follow pointwise from i=1_{i>=1}+1_{i>=2}+(i-2)_+
and the analogous square identity. Thus no infinite series, integration
of tails, or stochastic domination theorem is necessary.

    (1-t) S1 <= (alpha+t) W
    (1-t) S2 <= (alpha+3t) W + 4t S1.

The actual values are E[e]<=19192/22553<851/1000 and
E[e^2]<=1002232504/508637809<1971/1000.
The new Lean candidate proves these (with the stated rational ceilings)
directly for the actual source weights, rather than taking the two
summation inequalities as assumptions as #176's two_scale_moment_budget
does.

## 2. Preserve conditional first moments, improve 13 to 9

The literal normalized transition from a row M and previous lag p
has child row m=floor(M/2), cap a=floor((M-p)/2), and new lag
L=m-a+e, where 2(m-a)<=p+1. Conditional on each past path, use
A=851/1000, B=1971/1000 and the preceding moment proof:

    E[L | p]   <= p/2 + 1/2 + A = p/2 + 1351/1000
    E[L^2 | p] <= p^2/4 + (1/2+A)*p + 1/4+A+B
               = p^2/4 + (1351/1000)*p + 384/125.

Crucially the cross term retains the conditional first moment of e;
it is not replaced by the unconditional Cauchy-Schwarz bound and
independence is never assumed. Normalize by the actual positive
source-block sum, which #176 proves is the source prefix mass (or
the common-factor-adjusted core mass at the root). Given the first
choice, recurse with the literal child prefix and squared tilt.
Multiplying the conditional probabilities is the exact law of the
positive polynomial expansion: the fine factor times child mass is
exactly the parent block mass, and the child mass cancels in the
next conditional normalization. Root deletion only changes the
root lower cap and a common normalizing factor.

The root lag is e, so E[L]<=1351/500 and E[L^2]<=9 initially.
By averaging the two inequalities over all preceding choices, both
bounds are invariant at every fine level:

    (1351/500)/2 + 1351/1000 = 1351/500
    9/4 + (1351/1000)*(1351/500) + 384/125
        = 4486201/500000 < 9.

The new Lean candidate defines the finite iterated conditional
expectation directly on excessWeight, proves its append-one-level
identity, monotonicity and affine linearity, and gives the endpoint
actual_joint_lag_moments for every depth satisfying the deterministic
fine tilt bounds. It does not assume the joint first or second moments.
It imports #176 rather than duplicating the literal path proof. No
prior-row LC, PC, reverse variation, or mixed-slope assumption enters.

## 3. Consequence for all central tilts (conditional on #162's remaining certificate)

In #162 notation W>=2, M=floor(m/W), y=z^W in [3/8,1].
Every fine local x=z^w satisfies x>=sqrt(y)>3/5, x^2>=y, x<=1.
The preceding result gives ||l_i||_2<=3 rather than 5 (#162) or
sqrt(13) (#176). Using the unchanged exact replacement formulas,

    ||d||_2 <= 3/6+1/W <= 1,
    E[V_J/W^2] <= (M+1)/2 + 1,
    ||d||_2 + ||l_last||_2/2 <= 5/2.

Consequently the S0 of the original certificate is replaced by

    Snew=(M+1)/2+1+(Dminus+gamma)^2
                  +(5/2+max(0,Dplus+1/2-gamma))^2.

For U>=0, 2+(7/2+U)^2 - (1+(5/2+U)^2)=7+2U>=7.
This gives (sqrt(Snew)+h+1/2)^2<=R2-9. The unchanged good event
and bad costs pay B*R2*T+badCost<B with the constants of #162.
Thus the normalized second difference is >8B/W^3, with
B>=2^-44 and density <=3/W. AM-GM yields relative Turan margin

    > 8*2^-44/(6 W^2) >= (4/3)/(2^28*m^2) > 1/(2^28*m^2)

since m>=256W. This is a factor-eight improvement over the original
#162 margin and a factor-two improvement over #176. The row threshold
m>=512 for the source and both core families is unchanged from #176;
the full all-row threshold is still 8192. This deduction does not
certify #162's external coarse prefix envelopes or the other analytic
regions. Those must be independently verified before terminal closure.

## 4. Executed exact diagnostics

Python Fraction, no floating comparison for acceptance. The following
independently evaluates the literal two-level mass recurrence and propagates
the exact lag marginals through the actual transitions. All assertions passed:
259540 pointwise shifts, 17806 conditional laws and 1758 joint fine levels.
Maximum observed E[L] about .95419 and E[L^2] about 1.87346 are diagnostics,
not claimed universal bounds.

```python
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
A=F(851,1000); B=F(1971,1000); alpha=F(8,15); t=F(4672,27225)
assert (alpha+t)/(1-t)<=A
assert (alpha+3*t+4*t*(alpha+t)/(1-t))/(1-t)<=B
assert F(9,4)+(F(1,2)+A)*(1+2*A)+F(1,4)+A+B<=9
@lru_cache(None)
def mass(m,a,z):
    if m==0: return F(1)
    return sum(block(m,j,z) for j in range(a+1))
@lru_cache(None)
def block(m,j,z):
    return (1+z)**(2*j)*(1+z*z)**(m-j)*mass(m//2,j//2,z*z)
counts=defaultdict(int)
for m in range(1,49):
  for z in (F(5,8),F(3,4),F(9,10),F(19,20),F(99,100),F(1)):
    for q in (0,1):
      pm={0:F(1)}; M=m; y=z; root=True
      while y>=F(3,5) and y*y>=F(3,8) and M:
        nxt=defaultdict(F)
        for prev,wprev in pm.items():
          a=M if root else (prevM-prev)//2
          b=q if root else 0
          weights=[block(M,a-e,y) for e in range(a-b+1)]
          W=sum(weights)
          for e,we in enumerate(weights):
            def wt(i): return weights[i] if i<len(weights) else 0
            assert wt(e+1)<=alpha*we and wt(e+2)<=t*we
            counts['pointwise_shifts']+=2
          s1=sum(e*we for e,we in enumerate(weights))
          s2=sum(e*e*we for e,we in enumerate(weights))
          T1=sum(weights[1:]); T2=sum(weights[2:])
          assert s1==T1+T2+sum(e*weights[e+2] for e in range(len(weights)-2))
          assert s2==T1+3*T2+sum((e*e+4*e)*weights[e+2] for e in range(len(weights)-2))
          assert s1<=A*W and s2<=B*W
          counts['conditional']+=1
          for e,we in enumerate(weights): nxt[M-a+e]+=wprev*we/W
        assert sum(nxt.values())==1
        assert sum(l*w for l,w in nxt.items())<=F(1351,500)
        assert sum(l*l*w for l,w in nxt.items())<=9
        counts['joint_levels']+=1
        root=False; pm=nxt; prevM=M; M//=2; y*=y
print(dict(counts))
```

## 5. Verification boundary

No local lean/lake/elan/gh; direct git DNS failed. The pinned local
check python3 scripts/check_research.py --base origin/main could not
run. The Lean code is uncompiled and its kernel and axiom audit have
not been confirmed. Connector equivalents were used for the claim,
branch, commits, draft PR and release. The contribution adds only new
files. Keep #175 and #1 open. The remaining task is to check the
source-level moment endpoint, connect it to #181's exact shifted
coefficient transport and #182/#184's envelope checker, and prove
all certificate acceptance equations in Lean. No terminal theorem
or refutation is asserted.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3247 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
