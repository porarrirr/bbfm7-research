# Pair-replacement curvature budget and quadratic mask threshold

Related to #1, #35, #36. Status: new mathematical reductions with candidate Lean proofs; not a resolution of the registered conjecture. Local Lean/lake/gh are unavailable and direct GitHub DNS fails in this session. The pinned-toolchain Research check has not been run locally. No existing Lean files or protected sources have been modified.

## 1. The mixed-slope obstruction for an exact replacement

The doubled-PC induction on main requires
```
2*(A[k-1]*B[k]-B[k-1]*A[k])*(B[k+1]*A[k]-A[k+1]*B[k])
    <= A[k]^2 * (B[k]^2-B[k-1]*B[k+1]).
```
Independent log-concavity of A and B is insufficient. We prove this **same** budget for a nontrivial exact pair: A=(1+X^2)H and B=(1+X)^2 H when H has nonnegative coefficients and ordered Toeplitz minors.

Write the five neighboring coefficients of H as (a,x,b,y,e). Put
```
L=x^2-a*b, M=b^2-x*y, R=y^2-b*e,
N=x*b-a*y, O=b*y-x*e, P=b^2-a*e.
```
All six are nonnegative. The two discrepancy factors are exactly 2(M-L) and 2(R-M), and the curvature of B is
```
D = L+R+2*M+2*N+2*O+P.
```
The required inequality is therefore 8(M-L)(R-M) <= (x+y)^2 D.

When the product on the left is nonpositive, this follows from D>=0.
Otherwise reflect if necessary so L>=M>=R. In this order L<=x^2,
M<=b^2, and x*N>=b*L since x*N-b*L=a*M. It suffices to prove
8(L-M)M <= x^2 D.

- If 2L<=x^2, then 8(L-M)M<=2L^2<=x^2 L.
- If 8M<=x^2, then 8(L-M)M<=8LM<=x^2 L.
- Otherwise x^2<8M<=8b^2, so x<=3b and, since x>0, L<=3N.
  Now
  `8*[L(L+2M+2N)-8(L-M)M]=(8M-3L)^2+L(16N-L)>=0`.

In every case D>=L+2M+2N finishes the estimate. Reflection proves the other ordered case.

This identity is source-relevant, not just an arbitrary comparison. The existing exact block formula gives, for 2r<m,
```
H = tailFactor m (2*r+1)*(1+X)^(4*r)*(numB (2*r)).comp (X^2)
sourceBlock m (2*r)   = (1+X^2)*H
sourceBlock m (2*r+1) = (1+X)^2*H.
```
It follows from the already established parity relations for jump and numB. The new candidate Lean file BBFM7PairReplacement.lean contains ordered_budget, five_term_budget, replacement_slope and even_block_pair.

**Remaining gap:** the theorem requires ordered minors of H, and the target compares the full sum of earlier blocks to the final block, not just a neighboring pair. Summing the pair inequalities without controlling cross terms is not justified. In particular, this does not establish the old stronger mixed residual inequality in #35, nor the general slope hypothesis on main.

An exact exhaustive check of all five-tuples in [0,12]^5 subject to the six minor inequalities yielded 23,837 eligible tuples, all satisfying the budget:
```python
from itertools import product
count = 0
for a,x,b,y,e in product(range(13), repeat=5):
    if a*b>x*x or x*y>b*b or b*e>y*y or a*y>x*b or x*e>b*y or a*e>b*b:
        continue
    l=(a+b)*(x+2*b+y)-(a+2*x+b)*(x+y)
    r=(b+2*y+e)*(x+y)-(b+e)*(x+2*b+y)
    d=(x+2*b+y)**2-(a+2*x+b)*(b+2*y+e)
    assert 2*l*r <= (x+y)**2*d
    count += 1
assert count == 23837
```

## 2. Quadratic, rather than linear, mask length for the zero-shift profile

The known transfer of power-concavity through a dyadic refinement uses a mask whose length grows linearly with the PC parameter. For the weaker goal of ordinary log-concavity, there is a sharp quadratic threshold for the unshifted equality profile itself.

Let f_i=binom(p+i,p), and g_k=[X^k](1+X)^r/(1-X^2)^(p+1). Positivity holds for r>=1. The first minor already forces
```
g_0=1, g_1=r, g_2=binom(r,2)+p+1
p+1 <= r*(r+1)/2.
```
For integers r>=3 and p>=r, this necessary condition is sufficient at *every* index. Thus the necessary mask length has order sqrt(p), rather than p, for this profile.

Set C=2*p+1-r and use R_k=g_k/g_(k-1), k>=1. Differentiating the exact generating function gives
```
(1-X^2)G'=(r+(C+1)*X)G
R_1=r
(k+1)R_(k+1)=r+(k+C)/R_k.
```
The assumptions are r>=3, C-1>=r, C+1<=r^2. The initial two ratio inequalities follow from
```
2*r*R_2=r^2+C+1,
4*r^2*(3*R_2^2-r*R_2-C-2)=r^4-4*r^2+3*(C+1)^2>=0.
```
For real t>=2, let u(t)>0 be the unique positive root of
```
t*u^2=r*u+t+C-1.
```
Then u(t)>1, u(t)<=u(2)<=r, and 2*u(2)>=r. Writing v=u(2), the identity
```
t*(u(t)-1) = r+(C-1-r)/(u(t)+1)
```
gives t*(u(t)-1)>=2*(v-1), since C-1-r>=0. Consequently
```
t*(r*u(t)-2)>=2*(r*v-2)>=C+1.
```
The last inequality is equivalent to 3*r*v-2*v^2-4>=0, by the root equation at t=2. It follows from v<=r, 2*v>=r and r>=3.

Define z=(r+(t+C)/u)/(t+1)=(t*u^2+1)/((t+1)*u).
An exact identity supplies the two-step barrier:
```
((t+2)*z^2-r*z-(t+C+1))*((t+1)*u)^2
  = (u^2-1)*(t*r*u-2*t-C-1) >= 0.
```
Hence z>=u(t+2). If R_t<=R_(t-1), the recurrence gives R_t<=u(t). The next recurrence gives R_(t+1)>=z>=u(t+2). The following recurrence now implies R_(t+2)<=R_(t+1).
The two initial inequalities propagate all the others, without an index cutoff.

For r=2 and p=2 (the extremal smaller-mask case), the coefficients are explicitly
g_(2j)=(j+1)^2, g_(2j+1)=(j+1)(j+2), so the adjacent ratios decrease in equal pairs. When r>=p+1, the generating function is the product (1+X)^(r-p-1)*(1-X)^(-p-1), whose two factors have nonnegative log-concave coefficient sequences; the ordinary convolution argument suffices.

BBFM7QuadraticMask.lean contains candidate proofs capRoot_step, ratio_two_step, all_ratio_decrease, coefficient_lc_of_recurrence and threshold_necessary. The recurrence-level theorem assumes positivity, initialization and recurrence; the generating-function identification above is a mathematical calculation, not yet a Lean bridge. The smaller r=2 and r>=p+1 cases are also not formalized in this contribution.

## 3. Evidence for the still-open shifted-profile transfer

The actual source comparison requires shifted equality profiles, not only f_i=binom(p+i,p). For h>=0 define f_i(h)=prod_(j=1)^p(h+i+j). Its constant scaling by p! is immaterial for LC. The following exact checks at the extremal p=r(r+1)/2-1 all passed:

- 133,052 exact integer inequalities: r=2..30, h=0..30, k=1..148.
- 522 symbolic minors: r=2..10, k=1..58. Every coefficient of the polynomial g_k(h)^2-g_(k-1)(h)*g_(k+1)(h) was nonnegative, so each of those finitely many minors holds for every real h>=0.

Reproduction (integer arithmetic throughout):
```python
from math import comb
count=0
for r in range(2,31):
    p=r*(r+1)//2-1
    for h in range(31):
        f=[comb(h+i+p,p) for i in range(75)]
        g=[sum(comb(r,k-2*i)*f[i] for i in range(k//2+1)
               if 0<=k-2*i<=r) for k in range(150)]
        for k in range(1,149):
            assert g[k]**2 >= g[k-1]*g[k+1], (r,p,h,k)
            count+=1
assert count==133052

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

count=0
for r in range(2,11):
    p=r*(r+1)//2-1
    f=[]
    for i in range(30):
        a=[1]
        for j in range(1,p+1):
            a=mul(a,[i+j,1])
        f.append(a)
    g=[]
    for k in range(60):
        a=[0]*(p+1)
        for i in range(k//2+1):
            if 0<=k-2*i<=r:
                z=comb(r,k-2*i)
                for j,x in enumerate(f[i]):
                    a[j]+=z*x
        g.append(a)
    for k in range(1,59):
        assert all(a>=b for a,b in zip(mul(g[k],g[k]),mul(g[k-1],g[k+1]))), (r,k)
        count+=1
assert count==522
```

This is evidence for the specific all-shift quadratic-mask hypothesis, not a universal proof. A proof of coefficientwise positivity of these symbolic minors for arbitrary r,k, or a two-step barrier including the inhomogeneous shifted recurrence, would give a route to the existing sign-interval transfer and to shorter masks in the unrolled source blocks.

## Next checks

1. Run `python3 scripts/check_research.py --base origin/main` with the pinned toolchain. Fix any elaboration/tactic errors and require passing Research verification before treating any candidate Lean theorem as verified.
2. Prove the shifted-profile threshold and connect the recurrence theorem to the actual power-series coefficient definition; prove an LC transfer preserving the short mask bound.
3. Obtain a bound for the mixed discrepancy of the full prefix and last block from the replacement budgets, including the remaining cross terms, and independently close the reverse-Bernoulli variation hypothesis. Keep the root open until an audited literal terminal theorem exists.
