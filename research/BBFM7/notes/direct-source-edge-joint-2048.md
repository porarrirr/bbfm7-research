# Direct original-source edge for every m >= 2048

Task #287; related #280, #286, #232, #245, #239, #262. This is a new
uniform mathematical argument and a Lean proof candidate, not a
kernel-verified result yet. The row parameter is unbounded; this is not
an extrapolation from a finite scan.

## Statement and connection

Write P_m = numB(2m), and p_r = coeff_r(P_m). For m >= 2048 and
4 <= k <= 31 the proposed theorem is

    p_k^2 <= 20(k+1) (p_k^2 - p_(k-1) p_(k+1)).

For k=1,2,3 the existing cubic-edge theorem applies because
8(k+2)^3 <= 2048. This gives the ordinary adjacent Turan inequality
for 1 <= k <= 31 directly on the original numerator. No deleted block,
core absorption, previous-row log-concavity, or finite row hypothesis
is needed.

The shifted N=15 saddle endpoint has z=15/m. The reference mean satisfies
mu(z) <= 2m z/(1-z), so mu(z)-1 < 30 at m >= 2048.
Thus this edge has room to connect to that endpoint if the other
low-row Fourier range and overlap estimates are proved. This does not
claim those estimates or a new global finite cutoff.

## Literal decomposition and uniform ratio

Use the exact block decomposition

    p_r = sum_{s=0}^m sum_{l=0}^{floor(r/2)}
              H(s,l) choose(2s,r-2l),
    H(s,l) = coeff_l(tailHalf(m,s) numB(s)),
    w(s) = b(s) = H(s,0).

The checked block bound from #86/#245 gives 0 <= H(s,l) <= (2m)^l w(s)
for s <= m; w is nonnegative and nondecreasing. Define
L_r = sum_s w(s) choose(2s,r).

Use the leading gap moments of #232: under the normalized leading law
of degree r, the gap D=m-s satisfies

    E(D/m) <= 1/(r+1),
    E((D/m)^2) <= 2/((r+1)(r+2)).

The corresponding unnormalized inequalities avoid division by zero.
They yield L_1 >= m L_0 and, for j >= 1,

    j(2m-j-1)L_j <= (j+1)^2 L_(j+1).

For 4 <= k <= 31, j <= k, j>=1,
(j+1)^2 <= (k+3)j and 2m-j-1 >= 127m/64.
Consequently, including j=0,

    L_j <= R L_(j+1),  R = 64(k+3)/(127m).

Let Y=(k+3)^2/4000. Since 2(64/127)^2*4000 <= 2048,
2m R^2 <= Y < 1. Therefore for r <= k+1 and 2l <= r,

    sum_s H(s,l) choose(2s,r-2l) <= Y^l L_r.

In particular L_r <= p_r and (1-Y)p_r <= L_r. All these inequalities
hold for every row m>=2048, not just m=2048.

## Joint ratio, variance and parity payment

Use the joint law on (s,l) at degree k-1, proportional to the
corresponding nonnegative summands. Put h=k-2l >=1, S=2m/k and

    U = (k/h)(s/m-(h-1)/(2m)).

The next coefficient on an occupied slice has exact ratio S U.
The two-step ratio is bounded by S^2 k/(k+1) U^2, since the remaining
binomial numerator decreases by one and h/(h+1) <= k/(k+1).
These identities are implemented without dividing by a potentially
zero binomial weight. The only additional slice at k+1 has index
floor((k+1)/2). Its contribution is at most S^2 p_(k-1) B, where

    B = Y^floor((k+1)/2)/(1-Y).

Indeed L_(k+1) <= S^2 L_(k-1) using the upper leading one-step ratio.
At k, any extra slice can only increase the coefficient.

Hence p_k >= S p_(k-1) E U and
p_(k+1) <= S^2 p_(k-1)(k/(k+1) E U^2 + B).

Set a=(k-1)/4096. The l=0 contribution gives
E U >= A=(1-Y)(1-1/k-a), using the leading first-gap bound.
Since (h-1)/(2m) <= a,

    (U-1)^2 <= (k/h)^2 [(2l/k)^2+(D/m+a)^2].

Here the omitted cross term is nonpositive. Dominate each unnormalized
slice by (2m)^l times the leading law at degree h-1, then apply the
two gap moment inequalities. The preceding ratio bound yields

    Var U <= E(U-1)^2 <= W,
    W = sum_{l=0}^{floor((k-1)/2)} Y^l (k/h)^2
          [2/(h(h+1))+2a/h+a^2+(2l/k)^2].

The normalized relative Turan margin is at least
(1-(kW+(k+1)B)/A^2)/(k+1). Equivalently the unnormalized argument
needs kW+(k+1)B <= (1-eta)A^2. The 28 exact rational checks below
establish eta=1/20. The Lean assembly uses unnormalized moments
throughout, so no positivity premise for a coefficient is required.

## Independently executed exact diagnostics

Python fractions, 28/28 scalar cases; minimum certified eta is
approximately 0.05664853077864823 at k=4, exceeding 1/20.
A separate truncated exact integer recurrence checked all 7084
pairs m=2048..2300, k=4..31 against the stronger stated margin;
all passed. This diagnostic is not the uniform proof.

```python
from fractions import Fraction as Q
from math import comb
etas = []
for k in range(4,32):
    y=Q((k+3)**2,4000); a=Q(k-1,4096)
    A=(1-y)*(1-Q(1,k)-a)
    W=sum(y**l*Q(k,k-2*l)**2*
          (Q(2,(k-2*l)*(k-2*l+1))+2*a/(k-2*l)+a*a+Q(2*l,k)**2)
          for l in range((k-1)//2+1))
    B=y**((k+1)//2)/(1-y)
    v=1-(k*W+(k+1)*B)/A**2
    assert v>=Q(1,20)
    etas.append((v,k))
assert 2*Q(64,127)**2*4000 <= 2048
print(float(min(etas)[0]), min(etas)[1])
K=32
P=[[1]+[0]*K]
for m in range(1,2301):
    L=2*(m & -m)
    p=P[-1]
    q=[sum(p[k-2*j] for j in range(min(L,k//2+1)))
       for k in range(K+1)]
    for k in range(K+1):
        q[k]+=sum(P[m//2][j]*comb(2*m,k-2*j) for j in range(k//2+1))
    P.append(q)
    if m>=2048:
        for k in range(4,32):
            assert q[k]**2 <= 20*(k+1)*(q[k]**2-q[k-1]*q[k+1])
```

## Lean candidate and status

The four new modules are BBFM7DirectSourceEdgeBudget,
BBFM7DirectSourceEdgeSlices, BBFM7DirectSourceEdgeAssembly,
and BBFM7DirectSourceEdge. The last exposes source_margin and
source_edge with literal numB coefficients and no envelope assumption.
The candidate stacks on the checked #245 dependencies and copies
the exact checked #232 moment module unchanged. Its occupied-slice
identities adapt #239's method to the new row-uniform constants.
No protected/existing source module is edited. The rational checks
are proposed via ordinary kernel decide, not floating-point axioms.

Local Lean/lake/gh are unavailable and a direct git checkout fails DNS;
the new Lean proofs have not yet been compiled or audited by the
kernel. Draft CI is required; no proof completion or merge is claimed.
The remaining substantive 2048-cutoff obligations are the large/moderate
tilt estimates and exact overlap with the verified/candidate shoulder
and central regions, then actual finite replay and assembly.

## Concurrent progress

#291 independently improves the source-block base from 2m to m and
reports a stronger paper-level range through k=53. The present branch
retains the previously checked 2m envelope and supplies the full Lean
joint-ratio transport and literal-source assembly candidates, which may
be reusable for that stronger range. It is not intended to displace
#291's sharper mathematical result.
