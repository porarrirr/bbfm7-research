# Signed nonlocal assembly and mixed anti-diagonal transport

Partial research on #69 / PR #84, not a proof of RevisedConjecture7.
New Lean candidates: BBFM7SignedAssembly.lean and BBFM7FoldedAnti.lean.

## Signed wedge support

Let f be nonnegative on the left side, g its signed reflection, D=2N+1
or 2N+2, and p>=1 with p+1<=2N. Write

    E_g(i,j)=p*(g(i+1)*g(j)-g(i)*g(j+1))
              -(j-i)*(g(i+1)-g(i))*(g(j+1)-g(j)).

Assume ordinary nonlocal PC of f, adjacent ratio ordering, finite-tail
PC ratio bounds, and the anti-diagonal inequality

    f(i+1)*f(t+1)<=f(i)*f(t)
    i+t=D-1-floor((p+1)/2), 0<=i,t<=N.

Then all ordered signed defects on the support of the binomial wedge
(2*(j-i)<=p+1) are nonnegative. Same-side pairs use the unsigned
inequality and reflection. Opposite-side pairs use the anti-diagonal
inequality extended by ratio ordering. Odd central bridge charges are
paid by the backward PC tail bound. At the even center the bridges
(A,0), (0,-A) have cross defect (p-1)*A^2. Against a right-hand
pair (-b,-a), their defects respectively are
A*((p-dist)*a+dist*b), A*((p+dist)*b-dist*a).
Here dist<=p and in the second case dist is exactly the remaining
distance in the finite-tail ratio bound. The distance restriction
also removes the problematic zero-support cross pairs.

SignedAssembly.signed_nonlocal, signed_weighted_nonneg and integer_tail
are candidates for this reduction. The actual binomial weighted identity
from #71 still must be connected; no assumption about the actual BBFM
anti-diagonal is proved here.

## A transport principle for the anti-diagonal

Let f,g have positive support [0,N], nonnegative elsewhere and vanish
outside. The mixed anti-diagonal condition at i+j=S-1, S>=N, is exactly
the adjacent likelihood-ratio comparison of f with g reflected about S/2.
It implies the ordered cross-product inequalities by cancellation on
the common positive interval; boundaries follow from the support order.

For d>=0 define U(k)=sum_i binom(r,k-d*i)*f(i), and similarly V for g.
The binomial kernel is TP2. Finite Cauchy-Binet/MLR transfer and binomial
reflection symmetry give

    U(k+1)*V(d*S+r-k) <= U(k)*V(d*S+r-k-1).

Thus both self and mixed anti-diagonal bounds pass through a common
mask, with reflection parameter d*S+r. The proof does not require PC.
For T=d*D+r, signed reflection gives clipped F(k)=U(k)-U(T-k)
on 2k<T and zero otherwise. If F is nonnegative and U is ordered
against its own reflection at T, then

    F(k+1)*U(k)<=F(k)*U(k+1).

The inequality holds also across the clipped endpoint. Combining
the two ratio bounds, and cancelling positive unsigned coefficients,
shows that any mixed anti-diagonal bound for U,V passes to F,G.
For the self-reflection comparison at T one can use the disjoint
input supports at D>=2N+1. The nonnegativity and support/positivity
premises still have to be instantiated in the polynomial recurrence.

For dyadic d=2, if input anti-diagonal width is D-S, output width is
exactly 2*(D-S). This suggests using the largest power of two <= n
as an inductive width: it doubles under n->2n, is unchanged across
most adjacent even source parameters, and covers the width required
by the wedge. This choice is a hypothesis for the *full recurrence*,
not a theorem about mixed geometric and smoothing terms.

FoldedAnti.anti_mlr, anti_smooth, folded_ratio, folded_mixed_product
are candidate Lean formalizations. The remaining difficulty is
transport across *different* masks/summands and the signed central
corrections, not transport through a common binomial refinement.

## Terminal clipping estimate (mathematical derivation, not Lean)

For odd mask order r=p+1=2t+1, p>=2, the last lower coefficient
is k=D+t. For an input i<=N put a=t-(D-2i). The preceding and last
folded kernel entries are A=C(a+2)-C(a-1), B=C(a+1)-C(a),
where C(x)=binom(r,x) extended by zero. Here a<=t-1.

For a<-2 both entries vanish. For a=-1, A=r B. For 0<=a<=t-1
one has A<=r B: put j=a+1, delta_j=C(j)-C(j-1). Then
A=delta_(j-1)+delta_j+delta_(j+1), B=delta_j. The identity
(r+1)*delta_j=(r+1-2j)*binom(r+1,j) yields
delta_(j-1)<=2 delta_j and 2 delta_(j+1)<=r delta_j for j>=1.
For r>=7 their sum is <=r delta_j; r=3,5 are direct finite cases.
At a=0 the exact slack r B-A=r(r-1)/2>=r.
The only negative per-column margin occurs at a=-2, with A=1,B=0.
There is at most one such i; if it belongs to [0,N], its successor
also belongs to [0,N] and has a=0. The ordinary PC neighbor bound
f(i)<=r*f(i+1) pays the unmatched term from the slack at a=0.
Consequently the clipped last triple satisfies (p+1)B_total>=A_total.
When r is even, the next index is the exact symmetry center and
the raw signed coefficient is zero already. The odd-mask column
bound was checked independently by exact integers for t=1..500
(125750 inequalities), with no failures. Lean formalization of
this clipping estimate and the actual weighted identity integration
remain pending.

## Reproducible mixed anti-diagonal scan

In even n=100..400, for both the source and its residual obtained by
alternating division below the center, use the geometric and smoothing
summands separately. Test all four ordered pairs of their lower slopes
on both anti-diagonals with widths n/2 and largest power of two <= n.
No failures among 374416 comparisons (counts include repeated
comparisons when different tested diagonals happen to coincide).
The residual uses only lower coefficients, so does not assert the
full polynomial divisibility of a summand.

```python
from math import comb
rows=[[1]]; first={}; cnt={}
def slope(X):
    return [x-(X[i-1] if i else 0) for i,x in enumerate(X)]+[0]
for m in range(1,201):
    n=2*m; q=2*(m&-m); prev,half=rows[-1],rows[m//2]
    L=2*len(half)-1+n; A=[0]*L; B=[0]*L
    for i,v in enumerate(prev):
        for j in range(q): A[i+2*j]+=v
    mask=[comb(n,j) for j in range(n+1)]
    for i,v in enumerate(half):
        for j,w in enumerate(mask): B[2*i+j]+=v*w
    rows.append([x+y for x,y in zip(A,B)])
    if n<100: continue
    C=L//2
    for typ in range(2):
        if typ==0:
            f,g=slope(A[:C+1]),slope(B[:C+1]); D=2*C+1; N=C
        else:
            R=[]; S=[]; v=w=0
            for x,y in zip(A[:C],B[:C]):
                v=x-v; w=y-w; R.append(v); S.append(w)
            f,g=slope(R),slope(S); D=2*C; N=C-1
        for w in (n//2,1<<(n.bit_length()-1)):
            t=D-1-w
            for i in range(max(0,t-N),min(N,t)+1):
                j=t-i
                tests=[f[i]*f[j]>=f[i+1]*f[j+1],
                       g[i]*g[j]>=g[i+1]*g[j+1],
                       f[i]*g[j]>=f[i+1]*g[j+1],
                       g[i]*f[j]>=g[i+1]*f[j+1]]
                for a,v in enumerate(tests):
                    key=(typ,w==n//2,a); cnt[key]=cnt.get(key,0)+1
                    if not v: first.setdefault(key,(n,w,i,j))
assert not first
print(sum(cnt.values()),cnt)
```

The scans are finite evidence, not verification of the invariant for
all n. No local pinned Lean toolchain is available in this environment;
Research verification and kernel audit remain mandatory. Next command:
python3 scripts/check_research.py --base origin/main.
