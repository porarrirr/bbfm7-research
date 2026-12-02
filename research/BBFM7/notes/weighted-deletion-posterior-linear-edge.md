# Actual-source weighted deletion and posterior concentration: a linear mixed-slope region

Refs #1, #35, #105, #110, #113, #115. Independent mathematical advance, not a terminal proof. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The source identities and PC-to-Growth bounds used below are in the actual Lean files of CI-green #105 (3c5554930c84434e416e120d9f04f24dc0f4d6c6, Research run 46429095367). No integration of that PR is attempted here.

## Result

Write P_m=numB(2m), F_i=sourceBlock(m,i), A=sum_{i<m} F_i, B=F_m, and n=2m. Thus A=jump(m-1)*numB(2(m-1)), B=(1+X)^(2m)*numB(m)(X^2). Coefficients are denoted by square brackets; negative indices give zero. Put d=1+floor(log_2 m).

1. **Unconditional actual-source mass bound:** for d<=j<=m/128, 1<=ell<=floor(m/(16j)),
   B[j] <= 9 F_{m-ell}[j], and consequently A[j]/B[j] >= m/(288j).
2. **Actual shifted-slice mixing, not just a fixed slice:** assume the smaller-index induction hypothesis already available in the proof of #105, namely PowerConcave(2i-1,numB(i)) for every 6<=i<=m. Then for max(256,d)<=k, k^2>=m, and 5000000(k+1)<=m, the literal mixed-slope inequality required by #105 holds:
   
   2(A[k-1]B[k]-B[k-1]A[k])(B[k+1]A[k]-A[k+1]B[k])
   <= A[k]^2 (B[k]^2-B[k-1]B[k+1]).

This is an infinite linear-width interval as m tends to infinity; the constant is deliberately conservative. Unlike the O(m^(2/3)) edge estimate of #105, it covers e.g. k=floor(m/10^7) for all sufficiently large m. The only induction hypothesis used is already available in #105's strong induction; the existing definition MiddleSlopeObstruction itself does not take that hypothesis, so the final induction should supply it locally instead of requiring an unconditional lemma for this route. Reverse variation and the rest of the mixed-slope middle remain unresolved. The new mathematical proof is below. Lean scalar/transport helpers are candidates, not a formalization of the source-level result.

## 1. Weighted binary-partition deletion (unconditional)

By the literal partition definition of numB and the jump recurrence (or the unrolled source-block formula), F_i is the sum of the summands of binary partitions of 2m with exactly 2(m-i) parts of size one. The remaining doubled parts correspond to a binary partition mu of i. Its summand is

    H_mu=(1+X)^(2i) prod_{p=1,2,4,...<=m} (1+X^(2p))^(floor(m/p)-mu_p).

Indeed all capacity slots for parts of size 2p are floor(m/p); the number used is mu_p, and exactly 2i unit slots remain. In particular B uses all lambda of weight m. Each summand is nonnegative.

Fix an output coefficient j and ell as in Result 1. For each lambda of weight m and p=2^a<=m with lambda_p>=c=ceil(ell/p), remove c copies of p and add the canonical binary digits of cp-ell<p, producing mu of weight m-ell. Send weight w=p lambda_p/m along this map. For fixed p the map is injective: subtract the known lower digits and add c copies of p. For every lambda, each ineligible p has p lambda_p<ell, so total outgoing weight is >=1-d ell/m>=15/16. For a given mu, the possible incoming weight is <= sum_p p(mu_p+c)/m <= ((m-ell)+d ell+sum_p p)/m <=4. Here the sum of powers of two is <2m; there is no log-factor multiplicity loss.

Write the old and new summands as
    H_lambda=V(1+X)^(2ell) prod_{p' in the added digits}(1+X^(2p')),
    H_mu=V(1+X^(2p))^c,
where V=(1+X)^(2(m-ell)) times the common non-unit factors. All exponents are nonnegative: mu and lambda are genuine partitions of weight <=m.

For every h>=0, by termwise binomial ratios,
    V[j-h] <= rho^h V[j], rho=j/(2(m-ell)-j+1)<=j/m<=1/128.
The denominator bound follows from ell<=m/(16j) and j<=m/128. Also 2ell rho<=1/8. Since the added digits are distinct powers of two,
    (1+rho)^(2ell) prod_{p'}(1+rho^(2p'))
    <= 1/((1-2ell rho)(1-rho^2)) <2.
The first factor follows by bounding each binomial coefficient by (2ell)^a; the second by the finite binary product identity and a geometric series. Thus H_lambda[j]<=2V[j]<=2H_mu[j].

Sum this inequality with the transport weights over all edges. The row and column bounds yield (15/16)B[j]<=8F_{m-ell}[j], so B[j]<=9F_{m-ell}[j]. With L=floor(m/(16j))>=m/(32j) and A containing each of these L blocks, A[j]/B[j]>=L/9>=m/(288j). This proof uses no PC, no LC, and no asymptotic partition-count theorem.

## 2. The actual binomial posterior and its concentration

For j>=max(256,d), j^2>=m, j<=m/128, write q[u]=numB(m)[u], b(t)=choose(n,t), t=j-2u. The smoothing posterior on u=0,...,floor(j/2) is

    W_u=q[u] b(t),   P_B(u)=W_u/B[j].

q is positive here (source shape/positivity), and q is PC(p) with p=2m-1 by the induction hypothesis. For u with t>=2 let
    r_u=q[u+1]/q[u], theta_u=b(t-2)/b(t), s_u=W_{u+1}/W_u=r_u theta_u.
The input PC implies p(r_{u-1}-r_u)>=(r_{u-1}-1)(r_u-1). On this lower half both ratios are >=1 by the proved unimodality. Thus r and theta, hence s, are nonincreasing.

If s_u>=1/2, then
    r_u >= (n-j)^2/(2j^2) >= m^2/j^2 >= 2.
For u>=1, using r_{u-1}>=r_u>=2,
    p(r_{u-1}-r_u)>=(r_{u-1}-1)(r_u-1)>=r_u^2/4.
Consequently
    s_{u-1}/s_u >= r_{u-1}/r_u >= 1+lambda,
    lambda=m/(8j^2) in (0,1/8].
This is a source-specific quantitative concentration statement, not an assumption of strong log-concavity in the entire tail.

Choose a mode a with s_{a-1}>=1>=s_a (with endpoint conditions omitted). Set l=ceil(1/sqrt(lambda)), L=2l<=8j/sqrt(m). On the right,
    s_{a+i}<=max((1+lambda)^(-i),1/2),
and on the left s_{a-1-i}>=(1+lambda)^i, for existing ratios. The right bound follows by iterating contraction until the first ratio below 1/2, after which monotonicity applies. For any v>=a, the last l factors in W_{v+L}/W_v are <=max(1/(1+l lambda),1/2); their product is <=1/2 since (1+l lambda)^l>=1+l^2 lambda>=2. Other factors are <=1. The same argument on the left gives W_{v-L}<=W_v/2 for v<=a. Shift and sum, treating out-of-range W as zero. For every integer r>=1, with Z0=|u-a|,

    Pr_B(Z0>=rL)<=2^(1-r),   E_B Z0<=3L.

There is also a far-tail estimate. The verified PC-to-Growth lemma gives r_u<=(2m+u)/(u+1). For u>=floor(j/8), theta_u<=j^2/m^2, and r_u<=24m/j, so s_u<=24j/m<1/2. Shift each term with u>j/4 back floor(j/8) positions, to an index >=floor(j/8), and sum:

    Pr_B(u>j/4)<=2^(-floor(j/8))<=j^(-3).

For the last inequality j>=256, check 2^32>263^3; then the upper endpoint (8b+7)^3 of each subsequent block grows by a factor <2. All tail bounds are finite-sum comparisons; no CLT is invoked.

## 3. Tilt from smoothing to geometric source

The actual two-level source identity (MarkedPairs.geometric_twoLevel in #105) gives
    h=floor(m/2), D_r=sourceBlock(h,r), q=sum_r D_r,
    G_r=Y K_{2r,m-1-2r}=sum_{ell=1}^{m-2r} Z^ (m-ell) Y^ell
with Z=(1+X)^2, Y=1+X^2, and G_r=0 if 2r>=m. The actual A is sum_r G_r(X)D_r(X^2). At coefficient j its posterior P_A(u) is the P_B tilt by
    h(u)=sum_r D_r[u]G_r[t]/(q[u]b(t)),
    R=A[j]/B[j], P_A(u)=h(u)P_B(u)/R.

All terms are nonnegative. Each G_r is coefficientwise <=m Z^m and <=sum_{ell=1}^m Z^(m-ell)Y^ell. The geometric identity
    2X sum_{ell=1}^m Z^(m-ell)Y^ell=Y(Z^m-Y^m)
then gives h(u)<=min(m,n/(t+1)), using
    (b(t+1)+b(t-1))/(2b(t))
    = ((n-t)/(t+1)+t/(n-t+1))/2 <= n/(t+1)
on the present range t<=j<=m/128. By Section 1, R>=m/(288j). For u<=j/4 (t>=j/2), h(u)/R<=1152; for all u, h(u)/R<=288j.

On the first event the unnormalized A expectation of Z0 is at most
    L(1+sum_{r>=1} min(1,1152*2^(1-r))) <=14L.
Indeed r=1,...,11 contribute at most 11 and the remaining sum is <=1.125. On the complementary event it is <=(j/2)*288j*j^(-3)=144/j<=1, since the entire u support has length <=j/2. Thus E_A Z0<=15L. This accounts for actual cross-slice mixing; replacing q or the lower prefix by arbitrary independent weights would not justify the mass bound.

## 4. Literal mixed-slope inequality

Write alpha_j=A[j-1]/A[j], beta_j=B[j-1]/B[j], and f(t)=t/(n-t+1). All denominators are positive in the stated range. The binomial ratio gives beta_j=E_B f(t); at t=0 the term is zero. On [0,j], |f(t)-f(t')|<=|t-t'|/m by its exact derivative (n+1)/(n-t+1)^2.

The kernel_ratio_sandwich of #105, applied to K of degree n-2 and then to its two shifted copies in YK, gives for every active G_r and t in this range
    (t-2)/(n-t+2) <= G_r[t-1]/G_r[t] <= (t+1)/(n-t-1).
For t=0,1 use zero padding; the lower bound is then nonpositive. For t>=2 each ratio is the weighted mean of the two kernel ratios at t and t-2; the lower and upper expressions are monotone in the index. K includes Z^(m-1), hence has positive coefficients here. Both outer bounds differ from f(t) by <=2/m on the present range. The same is therefore true of their nonnegative D_r-weighted mean. In particular
    |alpha_j-beta_j| <= 2/m+2(E_A Z0+E_B Z0)/m
                       <=38L/m<=304j/m^(3/2).
The factor two comes from t=j-2u. This controls the full geometric posterior, not merely the kernel-only component.

Now use the exact existing inequalities under the same induction hypothesis:
    beta_{k+1}-beta_k >= (1-beta_k)(1-beta_{k+1})/(2m-1) >=1/(8m),
    alpha_{k+1}>=(k+1)/(2m+2(k+1)) >=(k+1)/(3m).
The first is the smoothing_doublePC conclusion of #105 divided by B[k]B[k+1], with beta_j<=1/2 from the posterior binomial formula; the second is SourceEdgeSlope.geometric_upper.

The literal mixed-slope expression after clearing positive denominators is exactly
    2(alpha_k-beta_k)(alpha_{k+1}-beta_{k+1})
      <= alpha_{k+1}(beta_{k+1}-beta_k).
The absolute error estimate at both k and k+1 proves it whenever
    6*304^2*k/m^2 <= 1/(8m).
This follows from 5000000(k+1)<=m, since 48*304^2=4435968. Both posterior estimates apply: k>=max(256,d), k^2>=m, and k+1<=m/128. If the two slope differences have opposite signs the inequality is immediate as well. Hence the stated linear mixed-slope region is established mathematically.

This improves the existing growing edge only for large m; it is not a finite-range claim or a proof of the middle obstruction at all k. The relevant PC hypothesis is precisely the already available smaller-source hypothesis hpcAll in #105; it is not a new assumption to prove separately.

## 5. Exact arithmetic checks (not the proof)

The following Python standard-library script checks the transport coefficient comparison and row/column bounds directly on literal partitions, and independently checks the resulting source mass bound on recurrence coefficients. It uses integers only for inequalities. It does not pretend to test the enormous scale required by the deliberately conservative 5,000,000 constant.

~~~python
from math import comb
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def parts(m):
    if m==0:return [(0,)]
    out=[]
    def rec(j,left,prefix):
        if j==0:out.append((left,)+prefix);return
        for a in range(left//(1<<j)+1):
            rec(j-1,left-a*(1<<j),(a,)+prefix)
    rec(m.bit_length()-1,m,())
    return out

def literal(m,lam,k):
    i=sum((1<<i)*a for i,a in enumerate(lam))
    c=[comb(2*i,v) for v in range(k+1)]
    for i in range(m.bit_length()):
        e=m//(1<<i)-(lam[i] if i<len(lam) else 0)
        assert e>=0
        step=2<<i
        c=[sum(c[v-step*t]*comb(e,t)
               for t in range(min(e,v//step)+1)) for v in range(k+1)]
    return c[k]

nc=nw=0
for m in range(16,65):
    d=m.bit_length()
    for k in range(1,5):
        for ell in range(1,m//(16*k)+1):
            inc={}; B=0
            for lam in parts(m):
                x=literal(m,lam,k); B+=x; send=0
                for i,a in enumerate(lam):
                    p=1<<i; c=(ell+p-1)//p
                    if a<c:continue
                    mu=list(lam);mu[i]-=c;rem=c*p-ell
                    for j in range(i):mu[j]+=(rem>>j)&1
                    mu=tuple(mu)
                    assert sum((1<<j)*a for j,a in enumerate(mu))==m-ell
                    assert x<=2*literal(m,mu,k)
                    send+=p*a
                    inc[mu]=inc.get(mu,0)+p*a
                    nc+=1
                assert send>=m-d*ell
            for w in inc.values():
                assert w<=4*m
                nw+=1
            F=sum(literal(m,mu,k) for mu in parts(m-ell))
            assert (m-d*ell)*B<=8*m*F
print("weighted-map",nc,nw)

def block(P,m,j,k):
    C=[comb(2*j,v) for v in range(k+1)]
    F=[sum(P[j//2][u]*C[v-2*u] for u in range(v//2+1))
       for v in range(k+1)]
    for i in range(j+1,m+1):
        L=2*(i&-i)
        F=[sum(F[v-2*t] for t in range(min(L,v//2+1)))
           for v in range(k+1)]
    return F[k]

P=[[1]+[0]*32];count=0;maxrat=Fraction(0)
for m in range(1,4097):
    a,b=P[-1],P[m//2];L=2*(m&-m)
    C=[comb(2*m,k) for k in range(33)]
    A=[sum(a[k-2*v] for v in range(min(L,k//2+1)))
       for k in range(33)]
    B=[sum(b[u]*C[k-2*u] for u in range(k//2+1))
       for k in range(33)]
    P.append([x+y for x,y in zip(A,B)])
    if m%16:continue
    for k in range(m.bit_length(),min(32,m//128)+1):
        assert 288*k*A[k]>=m*B[k]
        for ell in range(1,m//(16*k)+1):
            f=block(P,m,m-ell,k)
            assert B[k]<=9*f
            maxrat=max(maxrat,Fraction(B[k],f));count+=1
print("prefix",count,"max B/F",float(maxrat))
~~~

Observed output: weighted-map 435816 111492; prefix 19057 max B/F 1.1150085291437277. The first loop tests additional small indices outside the stated source theorem as diagnostics, not as a substitute for the proof.

## 6. Verification / next research step

Local environment lacks lean, lake, elan, gh and direct git DNS access. GitHub connector used for the equivalent claim/branch/commit/PR operations. Cannot execute the prescribed local check_research.py or kernel/axiom audit; candidate Lean helpers must be checked by pinned Research CI. The new source-level proof is mathematical, not yet a Lean theorem. No protected file or terminal declaration changed. Do not close #1 or #35.

The mathematical next step is to replace the low-index binomial tail argument with a genuinely tilted lower-source mass bound when k is comparable with m or approaches the center, e.g. by tracking actual residual lower-prefix ratios in the posterior. The unconditional deletion mass comparison, including its logarithm-free incoming weight estimate, can be reused. For reverse Bernoulli, inspect the concurrent linear corrected-residual band #117/#116 separately; no additional proof of that obstruction is claimed here.
