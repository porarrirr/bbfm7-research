# Unconditional source growth and actual weighted middle-tail control

Root #1, scope #35. Base: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: all-index mathematical argument with exact integer base checks and
independent exact diagnostics. **Not yet a Lean theorem or terminal solution.**
No protected file modified. This complements #86 and #107: instead of
requiring doubled PC to control block growth, derive growth directly from the
source and use it to bound both parities of the exact block advances. Then
bound the contribution of the distant blocks to the actual mixed determinant,
not the sign of an artificially rescaled two-block mixture.

## 1. Exact source growth without a curvature assumption

Write P_m = numB(2m), A_m = jump(m-1) P_(m-1) for m>=1, and
F_j = sourceBlock(m,j) for 0<=j<=m. Thus A_m = sum_(j<m) F_j and
P_m = A_m + F_m, by sourceBlock_prefix and numB_unrolled.
Write U_L = 1+X+...+X^(L-1), L_i = jumpLength i.
Growth(q,V) denotes the same definition as #86:

    t V[t] <= (q+t-1) V[t-1]     for every integer t>=1.

The following holds without PC of any smaller numerator:

    Growth(n,numB(n))                       for every n>=0;
    Growth(2m,A_m)                           for every m>=3;
    Growth(2m-2 min(j,m-j),sourceBlock(m,j))   for 1<=j<=m.

(The exclusion of m=1,2 for A_m is necessary; both fail the stated
growth inequality.)

Proof. We use only coefficient positivity, the exact recurrence,
the verified block monotonicity, and elementary arithmetic.
For a nonnegative polynomial V define

    S_q(V) = q V - (1-X)V'.

Growth(q,V) is exactly coefficientwise nonnegativity of S_q(V).
The product identity S_(p+q)(UV)=S_p(U)V+U S_q(V) proves additive
growth dimensions under ordinary convolution. U_L has Growth(1)
for every L>=1. The dyadic identity for r>=1 is

    S_s((1+X)^r V(X^2))
      = (1+X)^(r-1) *
          (((s-r)+(s+r-2q)X) V(X^2) + 2X S_q(V)(X^2)).

Hence the refinement has Growth(s) if s>=r and s+r>=2q.
These two transports are also proved in #86.

Induct simultaneously on m for the P_m and A_m assertions.
The finite base m<=31 is checked by exact integer arithmetic below;
P_0=1 and numB(2m+1)=P_m. This covers every numB(j), j<=m,
needed at a larger m, since floor(j/2)<m.

For j>=1, use the literal block formula

    F_j=(1+X)^(2j) H_j(X^2),
    H_j=numB(j) * product_(i=j)^(m-1) U_(L_i).

The induction hypothesis gives Growth(j,numB(j)), including odd j
by the odd-index identity and monotonicity of the growth parameter.
The product identity gives Growth(m,H_j). Refine with r=2j and

    s_j=max(2j,2m-2j)=2m-2min(j,m-j).

This establishes the third assertion, with an explicit nonnegative
slack at the common target 2m for each positive block:

    (2m+t-1)F_j[t-1] - t F_j[t]
      >= 2min(j,m-j) F_j[t-1].

It remains to absorb the exceptional zero block. Exactly,

    E=F_0+F_1=2(1+X+X^2) Q(X^2),
    Q=product_(i=1)^(m-1) U_(L_i).

Growth(m-1,Q) follows from the product identity starting at Q=1.
For odd t=2u+1, E[t]=2Q[u]<=E[t-1] (interpret Q[-1]=0).
For even t=2u>=2,

    E[t]=2(Q[u]+Q[u-1]), E[t-1]=2Q[u-1]=F_1[t-1],
    t E[t] <= (2m-4+2t) E[t-1].

The last inequality uses u Q[u]<=(m+u-2)Q[u-1].
Thus the exceptional pair's possible deficit at target 2m is at most
(t-3)F_1[t-1]. By sourceBlock_mono the other blocks in A_m pay at least

    sum_(j=2)^(m-1) 2min(j,m-j) F_j[t-1]
      >= (2 floor(m^2/4)-2) F_1[t-1].

This is enough uniformly on the full support: D=2center(2m) satisfies

    D <= 2m(1+floor(log2 m)) <= m^2/2   (m>=32).

Indeed center is the sum of 2^i floor(2m/2^(i+1)), with at most
1+floor(log2 m) nonzero terms, each at most m. For ell>=5,
4(ell+1)<=2^ell, by induction. Hence for t<=D,
t-3<=2floor(m^2/4)-2. For t>D, A_m[t]=P_m[t]=0 by support.
The odd t case is automatic from E[t]<=E[t-1].
This proves Growth(2m,A_m); add F_m, whose Growth(2m) was just proved,
to get Growth(2m,P_m). No LC or PC is used, including in the base checks.

## 2. Every-step contraction, including odd advances

Use the exact coreBlock and increment_minus_nonneg from
Swarm/Contributions/BBFM7FilledJump.lean, already on main.
For 4<=j<m, put H=coreBlock(m,j). Then

    F_j=(1+X^2) H,
    F_(j+1) >=_coeff (1+X)^2 H = F_j+2XH.

All coefficients of H are nonnegative. For even j, H is the dyadic
refinement by the mask (1+X)^(2j) of

    numB(j) * product_(i=j+1)^(m-1) U_(L_i),

which has Growth(m-1). For odd j=2h+1, use jumpHalf j and numB_odd:
the corresponding lifted input is

    A_(h+1) * product_(i=j+1)^(m-1) U_(L_i).

Since j>=5, h+1>=3 and Section 1 gives Growth(2h+2,A_(h+1)).
Thus the input has Growth(m). In both parities the same transport gives

    Growth(q_j,H), q_j=2m-2min(j,m-j) <= 2m.

There is no need to prove unimodality of H. Every exact block F_j
is symmetric of degree 2c, c=center(2m): this follows from the
palindromic jump and numerator factors and the telescoping center_step
degree formula. Since F_j=(1+X^2)H, H is symmetric of degree 2c-2
(by reversing that identity and canceling the nonzero factor).

For 1<=k<=c, Growth(q_j,H) at k gives

    k H[k] <= (q_j+k-1) H[k-1].

For k>=2, reflect and apply the same growth inequality at t=2c-k>=k:

    (2c-k) H[k-2] <= (q_j+2c-k-1) H[k-1],
    k H[k-2] <= (q_j+k-1) H[k-1].

The latter follows by multiplying out k<=2c-k and q_j>=1.
For k=1 the left coefficient H[-1] is zero. Adding proves
k F_j[k] <= 2(q_j+k-1) H[k-1]. By the nonnegative filled increment,

    (q_j+2k-1) F_j[k] <= (q_j+k-1) F_(j+1)[k].

In particular the same inequality with q_j replaced by 2m holds,
using F_j[k]<=F_(j+1)[k]. Thus for every 4<=j<m and 1<=k<=c,

    F_j[k] <= rho F_(j+1)[k],
    rho=(2m+k-1)/(2m+2k-1)<1.

Unlike the two-step conditional contraction in #86, this is an
unconditional every-step estimate (both parities). It uses the
source-specific induction of Section 1 rather than individual-block LC.

## 3. All weighted lag moments and a rigorous bulk-tail budget

Fix 1<=k<=c and f_j=F_j[k]. Put C=max(5,1/(1-rho)).
Monotonicity gives S_j=sum_(i<=j) f_i <= C f_j for j<=4.
Inductively for j>=5,
S_j<=C f_(j-1)+f_j <= (C rho+1) f_j <= C f_j.
Therefore every cumulative-sum iterate costs at most C.
For A=A_m, every integer r>=1,

    sum_(j<m) binom(m-j+r-1,r) F_j[k] <= C^r A[k].

Indeed r cumulative sums give binomial multiplicities and the
coefficientwise prefix bound is preserved by summation. In particular
the first and second ordinary lag moments are bounded by
C A[k] and C(2C-1) A[k], respectively. Also, for 4<=s<=m,

    sum_(j<=s) F_j[k] <= C rho^(m-s) F_m[k].

This explicitly controls the actual weights of distant blocks in
#107; there is no arbitrary positive rescaling.

Now take m+1<=k<c and m>=128, and set
L=12 ceil(log2 m). Then L<=m-4. For t=k-1,k,k+1, t>=m,
rho_t<=3/4 and C_t<=5. Let T=sum_(j=m-L+1)^m F_j and
R=sum_(j<=m-L) F_j. The preceding estimates give, simultaneously,

    0 <= R[t] <= epsilon T[t],
    epsilon=5(3/4)^L <= 5/m^4.

All T blocks have Growth(2m) and are symmetric; so T[k+1]<=3T[k]
by growth, and T[k-1]<=3T[k] by reflected growth. For
D(V)=V[k]^2-V[k-1]V[k+1], the literal full-source determinant satisfies

    D(P_m) >= D(T)-(2epsilon+epsilon^2)T[k-1]T[k+1]
            >= D(T)-(91/m^4)T[k]^2.

The first line only uses coefficient positivity and the tail bound;
the second uses the ratio estimates and m>=128. Thus all mixed and
diagonal contributions involving the lower m-L+1 blocks are paid
to an explicit inverse-fourth-power relative error. This conclusion
does not require LC or PC of a single discarded block.

The same argument controls the actual normalized remaining slope
determinant, not only LC. Put T_A=sum_(j=m-L)^(m-1) F_j and
R_A=sum_(j<m-L) F_j. The prefix estimate now uses F_(m-1)
instead of F_m, giving R_A[t]<=epsilon T_A[t] at the same t.
With u_V=V[k-1]/V[k], v_V=V[k+1]/V[k], set

    M(A,B)=1-u_B v_B-2(u_A-u_B)(v_B-v_A), B=F_m.

This is exactly the sign of the mixed-slope condition in #105 after
division by the positive A[k]^2 B[k]^2. The source, geometric,
and truncated upper sums in this bulk have ratios between 0 and 3,
by Growth(2m) and symmetry. Positivity follows from the top block
with j>=1 (its binomial mask and positive lower source support).
The relative perturbation gives |u_A-u_(T_A)|<=3epsilon and
|v_A-v_(T_A)|<=3epsilon. Expanding the product,

    |M(A_m,B)-M(T_A,B)| <= 36epsilon <= 180/m^4.

This is a direct quantitative estimate on the actual slope expression.
It removes all but O(log m) blocks from consideration in the linear
bulk, with an explicit error, rather than asserting pairwise mixed-LC
or assuming the far terms have a sign. Replacing 12 by 3d gives an
inverse-m^d tail estimate for any fixed positive integer d, when
3d ceil(log2 m)<=m-4.

**Remaining obstacle:** the all-index lower bound on the *actual*
top-window slope margin is not proved; nor is the reverse negative
variation budget. In particular the inverse-fourth-power error is
not a proof that the original determinant or slope expression is
nonnegative. The region below k=m+1 also needs more than this bulk
argument. No claim of solving either terminal obligation is made.

## 4. Independent exact arithmetic reproducer

The finite growth base covers m=1..31 (P) and m=3..31 (A).
The following also tests the proved inequalities over additional
finite ranges. Only Python integers and rational numbers are used.
These checks are not Lean kernel certificates.

```python
from math import comb
from fractions import Fraction

def sparse(a,L):
    b=[0]*(len(a)+2*(L-1))
    for i,v in enumerate(a):
        for j in range(L): b[i+2*j]+=v
    return b

def smooth(a,n):
    b=[0]*(2*(len(a)-1)+n+1)
    cs=[comb(n,k) for k in range(n+1)]
    for i,v in enumerate(a):
        for k,c in enumerate(cs): b[2*i+k]+=v*c
    return b

def growth(a,q):
    return all(t*a[t]<=(q+t-1)*a[t-1] for t in range(1,len(a)))

P=[[1]]
baseP=baseA=countP=countA=checks=moments=tailchecks=0
blocks=[[1]]
for m in range(1,129):
    L=2*(m&-m)
    A=sparse(P[-1],L)
    B=smooth(P[m//2],2*m)
    assert len(A)==len(B)
    p=[x+y for x,y in zip(A,B)]
    P.append(p)
    D=len(p)-1
    c=D//2
    assert growth(p,2*m)
    countP+=D
    if m<=31: baseP+=D
    if m>=3:
        assert growth(A,2*m)
        countA+=D
        if m<=31: baseA+=D
    if m>=32: assert D<=2*(m*m//4)+1
    if m<=64:
        blocks=[sparse(f,L) for f in blocks]+[B]
        assert [sum(t) for t in zip(*blocks)]==p
        assert all(len(f)==len(p) for f in blocks)
        for j in range(1,m+1):
            assert growth(blocks[j],2*m-2*min(j,m-j))
        for j in range(4,m):
            q=2*m-2*min(j,m-j)
            for k in range(1,c+1):
                assert (q+2*k-1)*blocks[j][k] <= (q+k-1)*blocks[j+1][k]
                checks+=1
        for k in range(1,c+1):
            a=sum(f[k] for f in blocks[:-1])
            C=max(Fraction(5),Fraction(2*m+2*k-1,k))
            for r in (1,2,3):
                moment=sum(comb(m-j+r-1,r)*f[k]
                           for j,f in enumerate(blocks[:-1]))
                assert moment*C.denominator**r<=a*C.numerator**r
                moments+=1
            if k>=m:
                low=0
                for j in range(m-3):
                    low+=blocks[j][k]
                    t=m-j
                    assert low*4**t<=5*3**t*B[k]
                    tailchecks+=1
print(baseP,baseA,countP,countA,checks,moments,tailchecks)
assert (baseP,baseA,countP,countA,checks,moments,tailchecks)==(
    4128,4118,100480,100470,433168,32160,362565)
```

The outputs were exactly as asserted. The tail check uses each
prefix through j with m-j>=4; in the mathematical argument the
condition is j>=4, and for j<4 the stronger tested estimates are
only diagnostics.

## 5. Handoff and verification

Dependencies to reuse rather than duplicate: the growth transport
in #86 (BlockGrowth.refinement_growth, SourceGrowth.uniform_product_growth),
main's FilledJump.coreBlock_factor and increment_minus_nonneg,
sourceBlock_mono, and geometric/source support and reflection.
Formalize the simultaneous source/aggregate induction, including
finite base certificates, and then the reflected odd-step contraction
and weighted-tail budget. Use the actual source dependence of the
last O(log m) blocks to seek a lower bound on M(T_A,B); a proof
must retain the dyadic carry structure, especially at powers of two.
The separate reverse variation problem remains open.

The current container has no Lean, Lake, elan or gh; direct git
transport fails DNS. GitHub branch and board operations therefore
use the connector equivalent, not the mandated board CLI.
No Lean compilation, kernel check or axiom audit is claimed for this
note. Run `python3 scripts/check_research.py --base origin/main`
with the pinned toolchain before merging any formal contribution.
Keep root #1 open.
