# Corrected residual: a growing central band via normalized prefix mass

**Status:** mathematical argument and uncompiled Lean candidates, not a terminal result. This attempt targets #76 (root #1). Dependencies: the generic binomial central concavity theorem in #81; existing source shape and center slope theorems. The branch is stacked on #81 because its head was not a fast-forward of the current main.

## Exact normalization

Write P_m = numB(2m), A_m = amplitude(2m), M_m = P_m(1), j = floor(m/2), and let L_m = 2 lowbit(m). The exact recurrences are

    P_m = J_(m-1) P_(m-1) + (1+X)^(2m) P_j(X^2),
    A_m = L_m A_(m-1),
    M_m = L_m M_(m-1) + 4^m M_j.

The odd/even jump length identities give A_(2h)=2^(2h) A_h and A_(2h+1)=2^(2h+1) A_h. Consequently W_m = M_m/A_m satisfies the exact scalar recurrence

    W_0=1, W_m=W_(m-1)+2^m W_j.

For m>=1, 2^m 5^j <= 4*5^(m-1), by splitting into m=2h and m=2h+1 and comparing 20^h and 25^h. Strong induction gives W_m <= 5^m. The unrolled prefix through i=j has mass A_m W_j <= A_m 5^j.

Lean candidate: `BBFM7MassNormalization.lean`, endpoints `A_half`, `M_le`, `prefix_mass_le`.

## High blocks and the alternating prefix

Let c=center(2m), R=residual(2m), and define

    B_(m,i) = tailFactor(m,i) (1+X)^(2i-1) numB(i)(X^2), i>=1.

These are exact source blocks after division by (1+X). Each sparse jump can be paired with one Bernoulli factor, since (1+X) J_a = uniform(2 jumpLength(a)). Each resulting uniform preserves symmetric unimodal nonnegative shape, as does the remaining binomial smoothing of numB(i)(X^2).

If m>=1024, i>j, and 64(u+1)^2<=m, reserve an odd mask of exponent 2t+1 for t=floor(m/8). The remaining exponent r=2i-1-(2t+1) is at least m-i+1, enough to pair all jumps and fill the parity gaps. The remaining core has even degree 2(c-1-t) and HasShape. By writing the odd mask as (1+X)(1+X)^(2t), the verified generic even-mask central concavity lemma from #81 applies at offsets u and u+1: 8(u+1)^2<=t+1 implies both inequalities. Thus every high residual block has nonnegative ordinary curvature at z=c-1-u, independently of jump lengths.

Set E=R-sum_{i=j+1}^m B_(m,i). By the exact residual identity, (1+X)E equals the unrolled source prefix minus the signed center monomial. For k<c its coefficient is an alternating partial sum of nonnegative prefix coefficients. Hence

    |E_k| <= A_m 5^j,    curv(E,k) >= -4 A_m 5^j   (1<=k, k+1<c).

Lean candidates: `BBFM7ResidualCentralBlocks.lean` and `BBFM7ResidualCentralAssembly.lean`, including `residualBlock_central_curvature`, `prefixError_mass_bound`, `residual_central_of_margin`. The latter has the remaining top-block margin as an explicit hypothesis, not an axiom.

## Analytical proof of the missing top-block margin

Let m>=1024, u>=1, 64(u+1)^2<=m. Write d0=center(m), so c=m+2d0. Put F=numB(m), K=3^(m-1), and Q=(1+X)^2 F(X^2), whose center is d=2d0+1. Existing source central-slope bounds at even index 2j and the odd/even identity imply F[d0]-F[d0-1]>=3^(2j)>=K. Direct coefficient extraction gives Q[d]-Q[d-1]=F[d0]-F[d0-1]. Since Q is symmetric nonnegative unimodal, Q'=Q-K X^d still has that shape and the same degree.

The top residual block is T=(1+X)^(2m-3) Q. Set t=m-2, so z=c-1-u=d+t-u. Apply the odd-mask central concavity result to Q', using 8(u+1)^2<=t+1. By linearity and shifting,

    curv(T,z) >= K curv((1+X)^(2t+1),t-u).

The odd binomial curvature is the sum of the even binomial curvatures at t-u and t-u-1. Both are nonnegative by the exact even-binomial identity (for offset s with 0<=s<t):

    ((t+1)^2-s^2) curv((1+X)^(2t),t-s)
      = (2(t+1)-4s^2) choose(2t,t-s).

This identity follows from the two adjacent binomial coefficient ratios. For s=u, 4u^2<=t+1, so this curvature is at least choose(2t,t-u)/(t+1). The central binomial coefficient is maximal and at least 2^(2t)/(2t+1) by summing the row. Each of the u steps left from t loses at most a factor two, because (t-s+1)/(t+s)>=1/2 when 3s<=t+2; our band guarantees this for 1<=s<=u. Therefore

    curv(T,z) >= 3^(m-1) 2^(2m-4-u) / ((2m-3)(m-1)).

Since A_m<=2^(2m), it suffices to establish

    3^(m-1) >= 64 (2m-3)(m-1) 2^u 5^j.

Here j>=512 and 4u<=j. Since 2*5^4<=6^4, we have 2^u 5^j<=6^j. Also 3^(m-1)>=9^j/3 and (2m-3)(m-1)<=8(j+1)^2. It suffices that

    1536 (j+1)^2 6^j <= 9^j   (j>=512).

At j=512, (3/2)^512>=2^256>1536*513^2. The induction step follows from 3(j+1)^2>=2(j+2)^2 for j>=4. This proves the margin analytically for all m in the stated range, not merely for tested values.

Combining with the prefix and high-block estimates gives curv(R,c-1-u)>=0. At u=0 the two middle residual coefficients coincide and the existing residual shape gives nonnegative curvature. Reflection yields the corresponding upper-half band. For a nonnegative triple (a,b,c) of coefficients, ordinary concavity implies b^2>=ac by AM-GM, and the exact power-defect identity

    p(b^2-ac)-(b-a)(c-b) = (p-1)(b^2-ac)+b(2b-a-c)

gives PC for every integer p>=1 in this band, without assuming reverse variation or an inductive PC hypothesis.

## Exact independent arithmetic stress test

The following Python reproducer tests only scalar mass identities/bounds and the top-binomial margin (not the full residual coefficient theorem). It uses arbitrary precision integers, not floating point.

```python
from math import comb, isqrt
MAX=4096
A=[1]; M=[1]; checks=0; smallest=None
for m in range(1,MAX+1):
    L=2*(m&-m)
    A.append(L*A[-1])
    M.append(L*M[-1]+(1<<(2*m))*M[m//2])
    assert A[m]==(1<<m)*A[m//2]
    assert M[m]<=A[m]*5**m
    if m<1024: continue
    t=m-2; k=t-1; C=comb(2*t+1,k)
    K=3**(m-1); target=4*(1<<(2*m))*5**(m//2)
    for u in range(1,isqrt(m//64)):
        assert k==t-u
        prev=C*k//(2*t+2-k)
        nxt=C*(2*t+1-k)//(k+1)
        curv=2*C-prev-nxt
        assert K*curv>=target
        assert K*curv>=4*(A[m]//A[m//2])*M[m//2]
        checks+=1
        gap=(K*curv).bit_length()-target.bit_length()
        if smallest is None or gap<smallest[0]: smallest=(gap,m,u)
        C=prev; k-=1
print(checks, smallest)
# 14471 (413, 1024, 1)
```

## Remaining work

Formalize the top-block margin (including center-spike extraction and binomial curvature lower bound), then instantiate `residual_central_of_margin` and derive PC on the band. Rebase after #81 integration. The complementary middle residual PC region and mixed source slope inequality remain open; the growing central band does not settle them. No local Lean/lake/gh is installed, direct git network access was unavailable, and no successful kernel check is claimed for these new modules. Next command: `python3 scripts/check_research.py --base origin/main`. Keep #76 and #1 open.
