# A two-thirds-power residual region from joint posterior moments

Status: new mathematical argument with explicit constants and an independently
executed exact-integer base check. **Not a kernel-checked source-level theorem**.
The companion Lean module formalizes finite moment transport and the scalar
curvature budget, but has not been compiled locally. No claim to resolve BBFM7.
This note uses the growth/contraction idea of #110 (which is itself a paper
argument), the protected block identities and the fill increment in
BBFM7FilledJump. It goes beyond #110's absolute tail truncation: we control the
curvature of the *retained* weighted sum itself, including the signed error of
the literal first residual. Unlike #68, the index scale is m^(2/3), not sqrt(m).
The constants are intentionally conservative.

## 1. New source-level statement

Write P_m = numB(2m), c_m = center(2m), R_m = residual(2m), and let
F_j = sourceBlock(m,j). Also let V_m = sum_{j=1}^m F_j/(1+X)^2, where
each division in this positive sum is exact. Thus
(1+X)^2 V_m = P_m-F_0.

For m,k integers with

    k >= 2^16,       m^2 >= 2^20 (k+2)^3,

and S equal to P_m, R_m, or V_m, the following holds at k:
writing (a,b,c) = (S[k-1], S[k], S[k+1]),

    a,b,c > 0,
    a <= b,
    1 - a*c/b^2 >= 2/(3(k+1)),
    c/b <= 5m/(2(k+1)).

In particular, for every real p >= 4m,

    p (b^2 - a*c) > (b-a)(c-b).

This gives the actual residual PC(4m+2) needed in the induction of #105 on
this unbounded region, with no assumed reverse-Bernoulli variation inequality
and no assumed PC or LC of any smaller source. It does NOT show the variation
inequality itself, which is sufficient but not necessary. The proof uses the
same exact numerator as the registered conjecture. It also handles the
positive double quotient used in #97.

For example, as m tends to infinity, k=floor(m^(3/5)) eventually satisfies
the displayed hypotheses; such indices are outside every fixed-constant
sqrt(m) edge band and far below the previously established central bands.
This is an asymptotic-region theorem, not a practical improvement of the
finite verification range; the constants require very large m.

## 2. Preparatory growth bound (cf. #110)

All coefficient inequalities below are in the ordinary coefficientwise order.
Use U_L(Y)=1+Y+...+Y^(L-1), L_i=jumpLength(i), and the exact protected formulas

    P_0 = 1,
    P_m = J_(m-1) P_(m-1) + (1+X)^(2m) P_floor(m/2)(X^2),
    J_(m-1) = U_(2 lowbit(m))(X^2),
    numB(2h+1) = P_h,
    F_j = (1+X)^(2j) H_j(X^2),
    H_j = numB(j) product_{i=j}^{m-1} U_(L_i),
    P_m = sum_{j=0}^m F_j,
    0 <= F_j <= F_(j+1).

Here lowbit(m) is the largest power of two dividing m. Let A_m be the
geometric summand J_(m-1) P_(m-1), i.e. sum_{j<m} F_j.

For a nonnegative polynomial V, define Growth(q,V) by
t V[t] <= (q+t-1) V[t-1] for every positive t. Equivalently the
coefficients of D_q(V)=qV-(1-X)V' are nonnegative. The product rule is

    D_(p+q)(UV) = D_p(U)V + U D_q(V).

Each U_L has Growth(1). For r>=1,

    D_s((1+X)^r V(X^2)) =
      (1+X)^(r-1) (
        [(s-r)+(s+r-2q)X] V(X^2) + 2X D_q(V)(X^2)).

So Growth(q,V) transfers if s>=r and s+r>=2q.

Simultaneously induct on m to prove Growth(2m,P_m) for every m>=1
and Growth(2m,A_m) for m>=3. Exact integer bases m<=31 are checked by
the reproducible script in section 8 (P_0=1 satisfies Growth(0)).
For j>=1, the smaller-source induction and parity identity give
Growth(j,numB(j)), hence Growth(m,H_j). The refinement rule gives
Growth(q_j,F_j), q_j=max(2j,2m-2j). This includes j=m.

For the exceptional pair F_0+F_1=2(1+X+X^2)Q(X^2), where
Q=product_{i=1}^{m-1} U_(L_i), Growth(m-1,Q) holds. At odd t this
pair does not increase from t-1 to t. At even t=2u>=2, its value is
2(Q[u]+Q[u-1]), its preceding value is 2Q[u-1]=F_1[t-1], and
Growth(m-1,Q) shows that its growth defect at dimension 2m is at
worst -(t-3)F_1[t-1].

Meanwhile each block 2<=j<m contributes surplus at least
2 min(j,m-j) F_j[t-1]. By coefficientwise block monotonicity their sum
is at least (2 floor(m^2/4)-2) F_1[t-1]. The support is contained
in [0,2c_m], and
2c_m<=2m(1+floor(log2(m)))<=m^2/2 for m>=32.
The second inequality follows from 4(e+1)<=2^e for e>=5.
Consequently the surplus pays the exceptional deficit for every t
in the support (outside it, the growth inequality is immediate).
This proves Growth(2m,A_m), and adding the top block proves
Growth(2m,P_m). Parity now proves Growth(n,numB(n)) for all n.

## 3. Every-step lag contraction

For 4<=j<m, write K=coreBlock(m,j) from BBFM7FilledJump. Then

    F_j=(1+X^2)K,    F_(j+1)>=F_j+2X K.

If j is even, K is (1+X)^(2j) times the square lift of
numB(j) product_{i=j+1}^{m-1} U_(L_i), which has Growth(m-1).
If j=2h+1 is odd, replace numB(j) in that product by A_(h+1);
it has Growth(j+1), so the input has Growth(m).
Therefore K has Growth(2m). Each F_j is symmetric of degree 2c_m;
by the first displayed identity K is symmetric of degree 2c_m-2.
For 1<=t<=c_m, growth directly bounds t K[t] by
(2m+t-1)K[t-1]. Reflection and growth at index 2c_m-t>=t
give the same bound for t K[t-2] (when t=1 that term is zero).
Thus

    t F_j[t] <= 2(2m+t-1) K[t-1],

and the fill increment implies

    F_j[t] <= rho_t F_(j+1)[t],
    rho_t=(2m+t-1)/(2m+2t-1).

The proof does not assume block log-concavity. Both odd and even
steps contract, unlike the weaker every-two-step estimate.

## 4. Two posterior moment estimates

Put J=ceil(m/2). For s=0,1,2 and j>=J set

    Q_(s,j) = (1+X)^(2j-s) H_j(X^2),
    T_s[t] = sum_{j=J}^m Q_(s,j)[t].

Write N_j=2j-s and h_(j,l)=H_j[l]. For t in {k-1,k,k+1}, the
hypotheses imply m>=32, 24<=t<=m/4, and k/m<=2^-18.
The upper sum is positive (in particular the binomial term l=0).
Define an exact finite joint probability distribution by weights

    w_(j,l)(t) = h_(j,l) choose(N_j,t-2l),
    j in [J,m], 0<=l<=floor(t/2),

normalized by T_s[t]. All weights are nonnegative.

**Lag d=m-j.** Since N_j>=m-2, binomial coefficient ratios give
Q_(s,j)[t-1]/Q_(s,j)[t] <= t/(N_j-t+1) <= 3t/(2m) <= 3/8.
The same bound works for the preceding adjacent ratio.
Convolving by (1+X)^s, we have
Q_(s,j)[t] <= F_j[t] <= (1+3/8)^s Q_(s,j)[t] <= 2Q_(s,j)[t].
In the upper-block probability distribution weighted instead by
F_j[t], translation j -> j+r and repeated contraction give
Pr(d>=r)<=rho_t^r. Its second moment is at most
sum_{r>=1}(2r-1)rho_t^r <= 2/(1-rho_t)^2.
Changing weights from F_j to Q_(s,j) costs at most a factor 2.
Since 1/(1-rho_t)<=(3m)/t, the joint posterior satisfies

    E[d^2] <= 36m^2/t^2.

**Internal square-lift index l.** Growth(m,H_j) gives
l h_(j,l) <= (m+l-1) h_(j,l-1).
The ratio of the corresponding binomial weights at adjacent l
is at most t^2/(m-t-1)^2. For l<=t/2, m+l-1<=9m/8
and m-t-1>=2m/3. Hence

    l w_(j,l) <= lambda_t w_(j,l-1),
    lambda_t = 3t^2/m.

Multiplying by the falling factorial (l-1)_(r-1) and summing
gives E[(l)_r] <= lambda_t^r, first conditional on j, then
unconditionally. In particular

    E[l]<=lambda_t,   E[l^2]<=lambda_t^2+lambda_t.

For l>=t/4 and t>=24, (l)_4 >= (t/8)^4. Thus

    Pr(l>=t/4) <= (24t/m)^4 <= 2^-20/t^2,

using m^4>=2^40 t^6 and 24^4<=2^20.
All estimates are finite-sum inequalities, without an asymptotic
normal approximation or an unproved covariance assumption.

## 5. Quantitative curvature of the retained sum

Use the joint weights at t=k and write z=k-2l. Define

    u=z/(N_j-z+1),   v=(N_j-z)/(z+1),
    a0=k/(2m-s-k+1), b0=(2m-s-k)/(k+1),
    A=u/a0, B=v/b0.

The exact binomial formulas give T_s[k-1]/T_s[k]=E[u].
For the forward ratio, if k is odd an extra l=(k+1)/2 term
appears which was absent at k. Let nu be its probability under
the posterior at k+1 (nu=0 for k even). Then exactly

    T_s[k+1]/T_s[k] = E[v]/(1-nu),
    nu <= 2^-20/(k+1)^2 <= 1/(8(k+1)).

Pointwise uv<=z/(z+1)<=k/(k+1), but the product of
expectations requires an additional covariance estimate. This is the
essential mixed-block contribution; simply asserting pointwise LC
would not suffice.

Put N0=2m-s and D=d/m+l/k. By direct algebra,

    A-1 = (2d-2l(N0+1)/k)/(N_j-k+2l+1),
    B-1 = (-2d(k+1)+2l(N0+1))/((N0-k)(k+1-2l)).

The denominators and m>=32, k<=m/4 yield
0<=A<=3, |A-1|<=3d/m+6l/k<=6D;
on the good event l<=k/4,
|B-1|<=4d/m+8l/k<=8D;
on all events |B-1|<=2(k+1).
Cauchy-Schwarz applied to A-E[A] and (B-1) times
the indicator of the good event, plus the bound on the bad event,
now gives

    |Cov(A,B)| <= 48 E[D^2] + 6(k+1) Pr(l>k/4)
      <= 96(36/k^2 + 9k^2/m^2 + 3/m)
          + 6(k+1) 2^-20/k^2
      <= 1/(8(k+1)).

For the last step, multiply by k+1<=2k; the resulting bound
is at most

    6912/65536 + 1728/2^20 + 576/2^18 + 24/2^20
      = 14331/131072 < 1/8.

This uses the actual probability weights, rather than a pairwise
cross-product assertion for arbitrary blocks (which is false, #107).
Since a0*b0<=1,

    E[u]E[v] = E[uv] - Cov(u,v) <= 1 - 7/(8(k+1)).
    (T_s[k-1] T_s[k+1])/T_s[k]^2
        <= (1-7/(8(k+1)))/(1-nu)
        <= 1 - 3/(4(k+1)).

We will also need a forward-ratio bound. The same good/bad split
and E[d]<=6m/k give

    E[B] <= 1+24/k+24k/m+2(k+1)2^-20/k^2 <= 9/8.

Thus T_s[k+1]/T_s[k] <= (9/8)b0/(1-nu). The backward
ratio is at most 3/8.

## 6. Absorb discarded blocks AND the signed exceptional remainder

For s=0 the desired S is P_m; for s=1 it is R_m; for s=2
it is V_m. Below c_m the protected residual identity gives
(1+X)R_m=P_m-(-1)^c_m P_m(-1) X^c_m. Hence for t<c_m,

    R_m[t] = sum_{j>=1} Q_(1,j)[t]
              + sum_{i=0}^t (-1)^(t-i) F_0[i].

This is the literal first residual, not the positive core alone.
We have k+1<c_m since c_m>=m.

Set L=m-J+1>=m/2. For 4<=j<J, translate j to j+L
inside [J,m] and use contraction:

    sum_{j=4}^{J-1} F_j[t] <= rho_t^L sum_{j=J}^m F_j[t].

Also F_4[t] <= rho_t^L sum_{j=J}^m F_j[t].
F_1,F_2,F_3 are bounded by F_4. The latter is unimodal up to
c_m: numB(4) is unimodal by the protected theorem for n>=2;
convolution with ordinary uniform factors and the dyadic binomial
refinement of exponent 8 preserve symmetric unimodality.
Thus the absolute alternating error from F_0 is bounded by
sum_{i<=t} F_0[i] <= (t+1)F_4[t]. This bound also handles
the exceptional F_0 term for s=0, and no exceptional term is
needed for s=2. Together, for all three S,

    |S[t]-T_s[t]| <= (t+5) rho_t^L sum_{j=J}^m F_j[t]
                    <= 2(t+5) rho_t^L T_s[t].

Write x=1-rho_t>=t/(3m). Then rho_t<=1/(1+x) and
(1+x)^L >= choose(L,4)x^4 >= (m/3)^4 x^4/24,
using L-3>=m/3. Consequently rho_t^L <= 24*9^4/t^4.
Using t>=k/2 and t+5<=2k, we obtain the relative error bound

    |S[t]/T_s[t]-1| <= epsilon=2^24/k^3
                      <= 1/(128(k+1)).

In particular all three coefficients of S are positive. The
ratio product is perturbed by at most a multiplicative
((1+epsilon)/(1-epsilon))^2 <= 1+5epsilon.
The curvature margin therefore survives:

    1-S[k-1]S[k+1]/S[k]^2
      >= (3/4-5/128)/(k+1) >= 2/(3(k+1)).

Each individual ratio is perturbed by a factor at most 33/32.
Since nu<=1/32 and b0<=2m/(k+1),

    S[k+1]/S[k] <= (33/32)(32/31)(9/8)*2m/(k+1)
                 <= 5m/(2(k+1)).
    S[k-1]/S[k] <= (33/32)*(3/8) <= 1.

This proves all the claims of section 1. In particular the
normalized PC determinant has strictly positive lower bound

    p(1-ac/b^2) - (1-a/b)(c/b-1)
        >= (8/3-5/2)m/(k+1) = m/(6(k+1)) > 0

for p>=4m. This budget is essential: estimating only the
small signed remainder would not prove PC.

## 7. Relation to the terminal bottleneck / next mathematical step

For #105's next induction parameter M=m+1, the required residual
PC parameter 4M-2=4m+2 is covered directly on the region above.
Thus after formalization the reverse-variation hypothesis can be
bypassed there, independently of the preceding PC induction.
Do not change the registered proposition and do not assert
InductiveMiddleNegativeVariationObstruction globally.

The new bound is limited by the square of the internal posterior
mean, O(k^4/m^2), in the covariance estimate. Centering the
posterior at its mean and proving Var(l)=O(k^2/m) uniformly
would potentially extend this to a linear-in-m index region.
One useful exact relation is H_j <= (1+Y)^(m-j) H_m:
for each advance the old H_j equals (1+Y) times a nonnegative
core, and H_(j+1) coefficientwise dominates that core by
the parity recurrences. This allows a comparison with the
top posterior after conditioning on no split of marked pairs.
It is a proposed next approach, not proved here to imply a
uniform centered-variance estimate.

The complement between the new edge region and the central bands
remains unresolved, as does the actual middle-slope inequality
of #105. Neither a complete proof nor a refutation is obtained.

## 8. Exact check and reproducibility

The finite induction bases (not an extrapolation) were independently
computed by Python integer arithmetic:

    from math import comb
    from functools import lru_cache
    def conv(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return r
    def add(a,b):
        r=[0]*max(len(a),len(b))
        for x in (a,b):
            for i,v in enumerate(x): r[i]+=v
        return r
    def jump(m):
        r=[0]*(4*(m&-m)-1)
        r[::2]=[1]*(2*(m&-m))
        return r
    def lift(a):
        r=[0]*(2*len(a)-1); r[::2]=a; return r
    @lru_cache(None)
    def p(m):
        if not m: return [1]
        return add(geom(m),conv([comb(2*m,i) for i in range(2*m+1)],
                               lift(p(m//2))))
    def geom(m): return conv(jump(m),p(m-1))
    def growth(q,v):
        return all(t*v[t]<=(q+t-1)*v[t-1] for t in range(1,len(v)))
    for m in range(1,32):
        assert growth(2*m,p(m)),m
        if m>=3: assert growth(2*m,geom(m)),m

Result: all P_m bases m=1..31 and A_m bases m=3..31 passed.
Also checked the contraction, binomial weight comparison,
conditional factorial transport (orders 1..4), and lag
second-moment bounds by exact integer/rational arithmetic at
(m,t)=(96,24),(128,24),(128,32),(192,24),(192,48),
(256,24),(256,32),(256,64), for each s=0,1,2.
These are component diagnostics, not tests of the enormous
final theorem range. The rational constant bound in section 5
was independently evaluated as 14331/131072.

## 9. Formalization status

Swarm/Contributions/BBFM7PosteriorMoments.lean contains generic
factorial-moment transport and the strict scalar PC budget.
It is **uncompiled candidate Lean**, not an audited theorem.
The remaining formalization is sections 2-6, including exact
integer bases, growth/reflection, binomial ratios with the odd
boundary term, joint moments, and covariance. The existing
protected identities and standard finite sums suffice as
ingredients; no new axioms are proposed.

This session has no lean/lake/elan/gh executable and GitHub
DNS is unavailable in the local container. GitHub connector
was used for branch/board operations, in place of the unavailable
board CLI. Run python3 scripts/check_research.py --base origin/main
in a pinned-toolchain checkout and audit all new theorem axioms
before merging. Do not close the root issue on this basis.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3244 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
