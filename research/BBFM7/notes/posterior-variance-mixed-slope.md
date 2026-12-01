# Actual shifted-slice mixed slope via the binomial posterior variance

Refs #1, #35, #105, #113, #115, #118. Independent mathematical result, NOT a terminal proof/refutation. The smaller-source PC premise is already provided by the existing strong induction. The new Lean file proves candidate scalar and pairwise ingredients; the source-level argument below is **not kernel checked**. Constants are deliberately conservative: the point is to pay the actual cross-slice contribution on an unbounded linear scale, not to extend a numerical scan. #118 independently addresses direct source/residual PC on a linear edge; this note proves the literal mixed-slope inequality of #105 on a different explicit region and gives an unconditional mass comparison.

## 1. Exact two-level model

Write n=2m, h=floor(m/2), P_m=numB(2m), Z=(1+X)^2, Y=1+X^2, F_j=sourceBlock(m,j), A=sum_{j<m} F_j and B=F_m=Z^m numB(m)(X^2). For lower blocks D_r=sourceBlock(h,r) let Q_r=sum_{i<=r} D_i and Q=Q_h=numB(m). The exact unrolling and dyadic carry identity of #75 (also used in #105 and #113) give

    F_(m-ell) = Z^(m-ell) Y^ell Q_floor((m-ell)/2)(X^2).
    Q_r = tailFactor(h,r) P_r;
    D_r = tailFactor(h,r) B_r.

Here B_r is the smoothing/top block at parameter r. All tail coefficients are nonnegative. These identities are essential: neither A nor the lower block weights are freely rescaled.

Use b(t)=choose(n,t), q_u=Q[u], t=k-2u, and the probability weights p_u=q_u b(t)/B[k] for 0<=u<=floor(k/2), whenever k<=n and B[k]>0. Define a_u(t) by the actual shifted slices of A in #113:

    a_u(t) = sum_{ell=1}^m Q_floor((m-ell)/2)[u] [X^t](Z^(m-ell)Y^ell),
    A[k] = sum_u a_u(k-2u).

With zero-weight terms interpreted as zero, put H_u=a_u(t)/(q_u b(t)) and H=E_p H_u=A[k]/B[k]. This exact identity includes different lower coefficient indices.

## 2. Unconditional top-block share bound by multiplicative prefix deletion

For every m>=1 and every k>=0 we prove

    B_m[k] <= delta(n,k) P_m[k],
    delta(n,k)=1024*(k+n^(2/3))/n.                       (M)

We also prove the useful uniform bound B_m[k]<=2 P_m[k]/3 whenever 100k<=n. Both are unconditional (no PC). All real powers in this note have positive arguments.

The key prefix deletion operation: if B_r[v]<=d P_r[v] for all 0<=v<=u, multiplication by the common nonnegative tail gives D_r[u]<=d Q_r[u]. Thus Q_(r-1)[u]>=(1-d)Q_r[u]. This is multiplicative when iterated; replacing it by a single union bound on the excluded mass loses the induction.

For a uniform t-subset of n objects arranged in m distinguished pairs, let H_ell(t) be the probability that none of the first ell pairs is split. It is exactly [X^t](Z^(m-ell)Y^ell)/b(t). A single pair has split probability 2t(n-t)/(n(n-1))<=2t/n (zero when t=0). Hence H_ell(t)>=1-2ell k/n for t<=k. More sharply, for ell<=n/128,

    H_ell(t)>=(1-3k/n)^ell                              (1)

when 3k<=n: condition successively on the full/empty status of previous marked pairs. The remaining subset is uniform of size at most t in at least n-2ell positions, and the next split probability is at most 2k/(n-2ell)<=3k/n. This also proves the conditioning events have positive probability when 3k<n.

First prove the constant share bound by strong induction. For m=1 the only index in the range is k=0 and P_1[0]=2B_1[0]. For m>=2, 100u<=m for u<=k/2, and since 100u is even we have 100u<=2h. The induction hypothesis gives Q_(h-1)[u]>=Q[u]/3. In the terms ell=1,2, the lower prefix index is at least h-1. The union bounds above give, for any posterior u,

    P_m[k]/B[k] >= 1+(1-2k/n)/3+(1-4k/n)/3 >= 3/2.

If B[k]=0 there is nothing to prove.

Next prove (M) by strong induction on m. Write C=1024, delta=delta(n,k). It suffices to consider delta<1, so n>C^3 and k<n/C. Let L=floor(n/256), so L>=4 and 2L<=n/128. For each 1<=j<=L use both ell=2j-1,2j. Their lower prefix index is at least h-j. For each r from h-j+1 to h we have 2r>=(63/64)n/2; all v<=u<=k/2 satisfy

    C*(v+(2r)^(2/3))/(2r)
       <= (128/63)*C*(k/2+(16/25)n^(2/3))/n
       <= (2048/1575)*delta.

Here (1/2)^(2/3)<=16/25, by cubing. If delta<=51/100, the bound is strictly below 1. Applying the induction hypothesis to each prefix deletion and (1) to both masks gives

    P_m[k]/B[k] >= 1+2 sum_{j=1}^L (1-(21/16)delta)^j,

since the per-pair loss is at most (2048/1575+6/1024)delta < (21/16)delta. For x=(21/16)delta, 0<x<1, Lx>=C*n^(2/3)/512>1000. The elementary bound (1-x)^(L+1)<=1/(1+Lx) (Bernoulli inequality applied to (1-x)^(-L)) bounds the omitted geometric sum. Consequently the preceding lower bound is at least

    (32/21)*(999/1000)/delta - 1 >= 1/delta

because delta<=51/100. If instead 51/100<delta<1, each of these lower r,v also satisfies 100v<=2r (use k<=n/C). Use the already proved constant share bound at each deletion. The per-pair survival is at least (1-3/1024)^2/3>33/100. The first four pairs alone give

    P_m[k]/B[k] >= 1+2 sum_{j=1}^4 (33/100)^j > 100/51 > 1/delta.

This completes the unconditional induction, including the small n cases (delta>=1). No numeric base certificates beyond m=1 are required.

## 3. A direct PC-to-posterior variance identity

Now assume PC(n-1) of Q as in the smaller-index strong induction, n>=100 and k<=n/8. The existing smoothing_doublePC theorem gives PC(n-1) of B. Write s=k+1 and define

    L(t)=t/(n-t+1), R(t)=(n-t)/(t+1),
    U=E L, V0=E R, W=E(L R).

U=B[k-1]/B[k]. V0<=V=B[k+1]/B[k], with equality for even k and a possible extra new u for odd k. For k<=n/8, U<=1/7 and V0>=1. PC for B says

    (1-U)(V-1) <= (n-1)(1-UV).

It still holds after replacing V by V0, by monotonicity. In particular UV0<=1. The exact pointwise identity

    (n+1)(1-LR)=1+L+R+LR

gives (n+1)(1-W)=1+U+V0+W. Since W<=1, subtract the PC bound to get

    (n-1)(UV0-W)
       <= 1+U+V0+W-(1-U)(V0-1)
       = 2+W+UV0 <= 4.                                (2)

This is a small **absolute covariance** bound, not a bound on the uncentered second moment of u. It uses the real PC slack of the smoothed source rather than treating independent slice curvatures as additive.

For independent t,z drawn from this same posterior, the rational identity

    (L(t)-L(z))(R(z)-R(t))
       = (n+1)^2(t-z)^2 /
         ((n-t+1)(n-z+1)(t+1)(z+1))
       >= (t-z)^2/s^2

follows because 0<=t,z<=k. Take half the expectation over the pair. The left expectation is UV0-W; half E(t-z)^2 is Var(t). Therefore

    Var(t) <= 4s^2/(n-1),    Var(u) <= s^2/(n-1).        (3)

The scalar and pointwise identities and inequalities (2),(3)'s pairwise ingredient are in the new Lean candidate. The finite expectation assembly is mathematical here.

## 4. Uniform bound for actual posterior density and both neighbor changes

We prove the exact source mixed-slope inequality under the previous induction premise on the region

    n^(2/3)/16 <= s=k+1 <= n/2^50.                      (REG)

This implies n>=2^138, k>=1024, s>=sqrt(n), n<=64 s^(3/2); all small-n inequalities below thus follow. It overlaps the verified growing edge of #105 for sufficiently large n, so together the mixed-slope obstruction is removed on an actual fixed linear fraction of the low edge. These very conservative constants do NOT give a practical finite cutoff.

The PC hypothesis on Q implies Growth(n,Q): (u+1)q_(u+1)<=(n+u)q_u. For completeness the induction uses the PC quadratic C=b*((p+1)b-a)-c*(b+(p-1)a)>=0 (p=n-1) and identity

    (b+(p-1)a)*((p+j+1)b-(j+1)c)
       = p*b*((p+j)a-j*b)+(j+1)*C,

with (a,b,c)=(q_(j-1),q_j,q_(j+1)); at zero use a=0. Positive interval support and zero tails handle cancellation and endpoints. Hence

    (u+1)p_(u+1)<=lambda p_u,     lambda=2 k^2/n,

using the exact ratio b(t-2)/b(t)=t(t-1)/((n-t+1)(n-t+2)) and u<=k/2. Induction by reindexing gives every falling-factorial moment E(u)_r<=lambda^r. For r=floor(k/8), on u>k/4 we have (u)_r>=(k/8)^r, so

    Pr(t<k/2) <= (16k/n)^floor(k/8)
              <= 2^-floor(k/8) <= s^-8.                 (4)

For the final inequality, k>=1024; verify at k=1024,...,1031 and induct in steps of 8 using (1+8/1025)^8<2.

An exact mask telescoping provides the density upper bound without assuming lower-prefix monotonicity in u:

    2X sum_{ell=1}^m Z^(m-ell)Y^ell = Y(Z^m-Y^m).

Since all lower prefixes are bounded by Q coefficientwise, for 0<=t<=n/2

    H_u <= (b(t+1)+b(t-1))/(2b(t)) <= n/(t+1).

At t>=k/2 this is at most 2n/s. Otherwise use n. By (4),

    E H_u^2 <= 5n^2/s^2.

By (M) and n^(2/3)<=16s, delta<=17*1024*s/n<=1/2 in (REG), so H=P_m[k]/B[k]-1 >= n/(34*1024*s) >= n/(D*s), with D=65536. Cauchy-Schwarz now gives, for any function f of t,

    | E(H_u f)/H - E f | <= 3D sqrt(Var(f)).             (5)

This estimate retains the actual source weights; no per-slice sign condition is imposed.

L has Lipschitz constant <=2/n on [0,k]. For R use R*(t)=R(max(t,k/2)), with Lipschitz constant <=8n/s^2. Also |R-R*|<=n on the bad event and zero elsewhere. By (3), (4), and n<=64s^(3/2),

    sqrt(Var(L)) <= 8s/n^(3/2),
    sqrt(Var(R)) <= 24 sqrt(n)/s + n/s^4 <= 32 sqrt(n)/s.

For the second inequality use the triangle inequality on centered variables and sqrt(Var(R-R*))<=sqrt(E(R-R*)^2).

## 5. Pay the literal mixed-slope budget including all cross slices

For each u, a_u(t)=K_u[t]+K_u[t-2] exactly, as in #113. The kernel sandwich of #75/#105, preserved by nonnegative summation, is

    (n-2-i)K_u[i] <= (i+2)K_u[i+1],
    (i+1)K_u[i+1] <= (n-1-i)K_u[i].

Extend to negative indices by zero. It implies

    (n-1-t)a_u(t-1) <= (t+1)a_u(t),
    (t-2)a_u(t) <= (n+2-t)a_u(t-1).

For 0<=t<=k<=n/8 compare with L(t), obtaining the division-free bound |a_u(t-1)-L(t)a_u(t)|<=4a_u(t)/n. At t=0,1 use a_u(t-1)>=0 and the first inequality; at t>=2 use both. This also covers a_u(t)=0. Thus (5) for L gives

    |A[k-1]/A[k]-B[k-1]/B[k]|
      <= 4/n+24D*s/n^(3/2).                             (6)

For t>=k/2 (in particular t>=3), shifting the sandwich gives

    (n-t-2)/(t+2) <= a_u(t+1)/a_u(t) <= (n+1-t)/(t-1),

or the multiplied inequalities when a_u(t)=0. Subtract R(t) to get

    |a_u(t+1)-R(t)a_u(t)| <= 6n*a_u(t)/(t+1)^2
                            <= 24n*a_u(t)/s^2.

For t<k/2, including t=0,1, use the nonnegative mask upper bound from section 4 at t and t+1 to obtain

    |a_u(t+1)-R(t)a_u(t)| <= 2n^2 q_u b(t).

Summing and dividing by A[k]=H B[k], the latter error is <=2D n/s^7<=n/s^2 by (4). There is one additional boundary term when k is odd: u'=(k+1)/2 enters at t=0 for output k+1. Write u0=u'-1, where t=1 at output k. Growth gives q_(u')/q_(u0)<=(n+u0)/(u0+1)<=3n/k (if q_(u0)=0 both vanish). Its normalized B contribution is <=3p_(u0)/k because b(1)=n. Its normalized A contribution is <=n/H times that. As t=1 is bad, their sum is <=(6D+3)/s^8<=n/s^2. There is no extra boundary for even k. Therefore (5) for R yields

    |B[k+1]/B[k]-A[k+1]/A[k]|
      <= 26n/s^2+96D sqrt(n)/s.                         (7)

All terms are from the actual shifted slices; in particular the covariance of H with L,R pays the cross-slice effect left open by #113.

Since s>=sqrt(n), (6) is <=28D*s/n^(3/2) and (7) <=122D sqrt(n)/s. The absolute product times two is <=6832D^2/n<2^45/n. Meanwhile U<=1/7, V>=V0>=(n-k)/(k+1)>=n/(2s), V-1>=n/(4s), and the PC inequality gives the actual positive curvature budget

    gamma=1-UV >= (1-U)(V-1)/(n-1) >= 1/(8s).

By s<=n/2^50, 2^45/n<=1/(32s)<=gamma/4. We conclude, with a factor-four margin, the literal normalized #105 slope inequality:

    2 (A[k-1]/A[k]-B[k-1]/B[k])
      (B[k+1]/B[k]-A[k+1]/A[k]) <= gamma/4 <= gamma.

Multiplying by A[k]^2 B[k]^2 proves the required source inequality there. Positivity of A[k],B[k] follows from source support and (M). Only the smaller-source PC hypothesis is used, not a new condition on the geometric term or the mixed-slope bound itself. The endpoint with s=k+1 overlaps k+2<=n^(2/3)/8 of the existing growing-edge theorem for all sufficiently large n. This remains an extremely small fixed linear edge, not the full middle. The reverse negative-variation obstruction is separate and not proved here.

## 6. Verification, reproduction and handoff

Exact integer/rational independent checks (not a Lean certificate and not a check at the gigantic scale of REG): for m=1..128, 236 constant mass-share coefficients; for m=50..128, 1728 actual posterior moment/covariance/variance inequalities at 1<=k<=floor(n/8). No failures. The exact source recurrence was evaluated by carry-free packing, with base larger than total coefficient mass. Reference reproducer (unpacked, equivalent):

~~~python
from math import comb
from fractions import Fraction as F
P=[[1]]; checks=mass=0
for m in range(1,129):
    n=2*m; Q=P[m//2]; prev=P[-1]; J=2*(m&-m)
    d=len(prev)+2*(J-1); A=[0]*d; B=[0]*d
    for i,v in enumerate(prev):
        for j in range(J): A[i+2*j]+=v
    for u,v in enumerate(Q):
        for t in range(n+1): B[2*u+t]+=v*comb(n,t)
    P.append([a+b for a,b in zip(A,B)])
    for k in range(n//100+1):
        assert 3*B[k]<=2*P[-1][k]; mass+=1
    if m<50: continue
    for k in range(1,n//8+1):
        z=[Q[u]*comb(n,k-2*u) for u in range(k//2+1)]
        assert sum(z)==B[k]
        p=[F(v,B[k]) for v in z]; t=[k-2*u for u in range(len(p))]
        l=[F(j,n-j+1) for j in t]; r=[F(n-j,j+1) for j in t]
        U=sum(a*b for a,b in zip(p,l))
        V=sum(a*b for a,b in zip(p,r))
        W=sum(a*b*c for a,b,c in zip(p,l,r))
        assert U==F(B[k-1],B[k]) and V<=F(B[k+1],B[k])
        assert (n+1)*(1-W)==1+U+V+W
        assert (n-1)*(1-U*V)>=(1-U)*(V-1)
        assert (n-1)*(U*V-W)<=4
        var=sum(a*b*b for a,b in zip(p,t))-sum(a*b for a,b in zip(p,t))**2
        assert var*(n-1)<=4*(k+1)**2;checks+=1
assert (mass,checks)==(236,1728)
print(mass,checks)
~~~

The independent Lean file BBFM7PosteriorVariance contains candidate scalar and pairwise ingredients (covariance_budget, ratio_moment, opposite_ratio_product, pair_variance_budget). Neither (M), the finite expectation assembly, nor the full source-level (REG) theorem is formalized in that file. Local lean/lake/elan/gh unavailable; direct GitHub DNS fails. No local compile, kernel audit or CI success claimed. Board and branch operations via connector, not mandated CLI. Keep #1/#35 open. Run python3 scripts/check_research.py --base origin/main in a pinned checkout, then formalize the exact recursive mass bound and covariance assembly. For the rest of the middle one must move beyond the estimates that require small t relative to n, e.g. exploit the tilted posterior around its actual center, or prove the advance/prefix transport estimate of #115. #118 is an independent direct PC approach; no integration attempted here.


## 7. Frontier update: all-index exact covariance budget

During the present work #119 (3e02a96a441daf67d3b8dd308c65b684011a2e03)
appeared. Its weighted binary-partition deletion and concentration argument
gives a substantially better linear-edge constant than REG, and an
unconditional mass bound on its own range. Consequently the linear-edge
result above is **not** claimed as an advance over #119. The distinct
result here is a direct, sharp covariance identity that holds in the
entire middle, without a low-index tail estimate, together with the
infinite closure obstruction in Section 8.

Let n>=2, Q be any nonnegative polynomial, B=(1+X)^n Q(X^2), and B[k]>0.
Assume just PC(n-1) of B at k (for the actual source this follows from the
smaller-source induction and smoothing_doublePC). The posterior at k has
weights p_u=Q[u] choose(n,t)/B[k], t=k-2u in [0,n]. Retain L(t), R(t), U=E L,
V=E R, W=E LR from Section 3, and distinguish the **full** adjacent ratios

    U*=B[k-1]/B[k], V*=B[k+1]/B[k].

This time both U* and V* may have boundary contributions. For U* they are
from t=n+1 in the original index (equivalently t=n+1 and k-1-2u=n);
for V* from t=-1. Hence U*>=U>=0, V*>=V>=0 including all zero extensions.
Define normalized PC slacks

    S*=n-U*-V*-(n-2)U*V*,
    S0=n-U-V-(n-2)UV.

PC is exactly S*>=0; monotonicity in each nonnegative argument gives
S0>=S*. Indeed, with a=U*-U and b=V*-V,

    S0-S*=a+b+(n-2)(U*V*-UV)>=0.

Also UV<=1: if UV>1 then U+V>=2 sqrt(UV)>2 and S0<0.
The pointwise moment identity gives (n+2)W=n-U-V, so there is the
following **exact, all-index** equality and bound:

    (n+2)(UV-W)+S0 = 4 UV,
    0 <= (n+2)(-Cov(L,R)) = 4 UV-S0 <= 4-S*.       (C)

Nonnegativity follows directly from the opposite signs of the
monotone functions L and R (or their exact pair product). The exact
right side is tighter than the upper bound and includes the extra
boundary masses. This is not a local limit theorem and does not assume
a monotone lower-prefix posterior.

The same pair product from Section 3 now has the sharp uniform
denominator bound

    (n-t+1)(t+1) = (n+2)^2/4 - (t-n/2)^2 <= (n+2)^2/4.

For independent t,z drawn from the posterior, it follows that

    (L(t)-L(z))(R(z)-R(t))
       >= 16(n+1)^2(t-z)^2/(n+2)^4.

Averaging gives, for every k on positive support including the middle,

    Var(t) <= (n+2)^3/(16(n+1)^2) * (4 UV-S0)
           <= (n+2)^3/(4(n+1)^2),                 (V)
    Var(u) = Var(t)/4.

Thus the variance is O(n) over the entire support, directly from
the existing smoothing PC, with a correction for its actual slack.
The stronger low-edge bound in Section 3 can likewise use 4/(n+2).

**Sharpness and limitation.** For even n>=4 let Q[u]=1 on 0<=u<=n,
zero outside, and choose k=n. Q is globally PC(p) for p>=1
(the constant interior and boundary triples satisfy the defining
quadratic). All three adjacent coefficients of B equal 2^(n-1).
The posterior t is Bin(n,1/2) conditioned on even parity. The sums of
t and t(t-1) over even t are obtained by differentiating
((1+x)^n+(1-x)^n)/2 at x=1, giving E t=n/2 and Var(t)=n/4.
U=V=1, S*=S0=0; equality holds in the upper covariance bound
4/(n+2), and the variance bound is asymptotically sharp. Yet
gamma=1-U*V*=0. In particular there is no bound on this covariance
or variance by a finite multiple of gamma based only on lower PC
and the binomial smoothing. This explains why replacing the relative
curvature charge of #115 with an absolute concentration estimate
cannot resolve the central part of the genuine remaining mixed
slope problem.

## 8. Infinite counterexample to closing shifted slices by PC and shape alone

The sharpness example above has constant lower input. The following
stronger obstruction exhibits failure of the **actual mixed-slope
formula**, not merely of a particular estimate for it, for every
even m>=50. This is a counterexample to a proposed generalization
of #113's fixed-slice closure, **not** to RevisedConjecture7.
The lower blocks are artificial, not binary-partition blocks. They
nevertheless satisfy positivity, interval support, symmetry,
unimodality, all PC(p) with p>=1, and coefficientwise ordering.

Put n=2m, h=m/2, N=2m+4, s=m+3, M=4 h s. Define lower sequences
on 0<=u<=N, extended by zero outside:

    T[u]=1+min(u,N-u),    C[u]=M,
    D_r=T for 0<=r<h,     D_h=C.
    Q=sum_r D_r=C+hT.

All D_r and Q have the stated shape and PC properties. For any
nonnegative triple a,b,c in the interior of a concave sequence,
2b>=a+c implies ac<=b^2 by AM-GM and hence
(p+1)b^2>=b(a+c)+(p-1)ac for p>=1. T, C and Q are concave on their
support, including the apex. At the endpoints their next inner
coefficient is at most twice the endpoint, so the same inequality
holds with the zero outside. Outside the support it is immediate.
Also M>=max T=s, so D_0<=...<=D_h coefficientwise.

Use precisely the outer kernels of #113 (the same masks and upper
limits as for an actual source), Z=(1+X)^2 and Y=1+X^2:

    G_r=sum_{ell=1}^{m-2r} Z^(m-ell)Y^ell,
    A=sum_r G_r D_r(X^2),
    B=Z^m Q(X^2).

Because m is even, G_h=0. Thus A=K T(X^2), where K=sum_{r<h}G_r.
K is nonnegative and symmetric of degree n, with full support
because it contains Z^(m-1)Y. Put K_1=K(1), J=K(-1). Only one
copy of Y^m survives at -1, so J=2^m. The summand Z^(m-1)Y gives
K_1>=2^(2m-1)>=4s J for m>=50. Let

    E=(K_1+J)/2, O=(K_1-J)/2.

These are the even and odd coefficient sums of K. In particular
E=O+J and (4s-1)J<=2O. Reflection t->n-t preserves each parity and
gives mean t=m for both parity sums.

Consider k=n+1. Every lower index u=(j-t)/2 contributing to j=k-1,k,k+1
is in [0,m+1], where T[u]=1+u. Consequently the coefficients are
exactly

    2(A[k-1],A[k],A[k+1]) = ((s-1)E, s O, (s+1)E),
    2(B[k-1],B[k],B[k+1])
      = 2^(n-1) h (9s-1,9s,9s+1).

The second line uses the equal binomial parity sums and their mean t=m,
and 2M=8hs. Both sequences are positive throughout their support.
The B triple is linear and satisfies PC(p) for all p>=1. Indeed
the entire Q is PC(n-1), so the existing dyadic PC transfer applies.
The A triple also satisfies PC(p) for every p>=2: writing
r=E/O, one has r-1<=4*J/K_1<=2^(3-m)<=1/(16 s^2), with r<=2
(the last exponential comparison holds at 50 and is preserved
by increasing m). Its normalized PC slack is

    p+1-2r-(p-1)r^2(1-1/s^2)
      >= (p-1)/s^2 - 2(r-1) - (p-1)(r^2-1)
      >= [(p-1)-(3p-1)/16]/s^2 > 0.

This local A PC is not needed for the counterexample, but rules out
the explanation that its witness triple is simply not PC.

Now divide out the positive scalar factors, writing
a=(s-1)E, b=sO, c=(s+1)E, e=9s. From (4s-1)J<=2O and J>=0,

    b-a = O-(s-1)J >= O/2,     c-b >= O.

Hence

    (e-1)b-ae = e(b-a)-b >= (7/2)b,
    ce-(e+1)b = e(c-b)-b >= 8b.

The mixed-slope inequality has left side

    2(ae-(e-1)b)((e+1)b-ce) >= 56 b^2,

while its right side is b^2(e^2-(e-1)(e+1))=b^2. It fails strictly,
by a factor of at least 56. Restoring the positive scalar factors
preserves the failure.

The fixed-u outer-kernel estimate of #113 (its mathematical statement
for arbitrary nonnegative lower-block weights at each u) still
applies to these D_r, since its only dependence on the lower blocks
is nonnegative weights at the chosen u. In particular, combining
fixed-slice bounds with **even all of PC, shape, full support and
coefficientwise order for lower blocks** cannot prove the full
shifted-slice estimate. A proof must use the actual dependence
between the lower prefix and Q, e.g. exploit literal partition
deletion or control the advance term in #115 by a recursive,
relative-curvature-sensitive estimate. No original source coefficient
is changed by this example; it is not a candidate BBFM7 refutation.

## 9. Verification of the new global identity and infinite obstruction

New Lean candidates in BBFM7PosteriorVariance.lean:
exact_covariance_slack, covariance_budget_all,
global_pair_variance_budget, mixed_slope_failure_of_linear_triple,
triangular_plateau_failure. These formalize the scalar identity,
pair kernel estimate and strict algebraic obstruction; the
finite expectation and polynomial assembly remain mathematical.
Local toolchain unavailable, so no claim of Lean verification.

Additional exact arithmetic experiments: 9309 actual-source B posterior
positions (every index on positive support for 50<=m<=64), 64 parity
sharpness witnesses (even n=4..130), and 40 triangular-block
obstruction witnesses (even m=50..128, four also reconstructed by
literal polynomial convolution). These supplement the all-parameter
arguments, not replace them.

A compact independent reproducer for the infinite obstruction is:

~~~python
from math import comb
for m in range(50,129,2):
    n=2*m; h=m//2; N=2*m+4; s=m+3; M=4*h*s
    K=sum(sum(2**(2*m-l) for l in range(1,m-2*r+1)) for r in range(h))
    J=2**m; assert K>=4*s*J
    E=(K+J)//2; O=(K-J)//2
    a,b,c=(s-1)*E,s*O,(s+1)*E
    d,e,f=(9*s-1),9*s,(9*s+1)
    p=n-1
    assert a<b<c and d<e<f
    assert (p+1)*b*b>=b*(a+c)+(p-1)*a*c
    assert (p+1)*e*e>=e*(d+f)+(p-1)*d*f
    assert 2*(a*e-d*b)*(f*b-c*e)>=56*b*b*(e*e-d*f)
    if m in (50,64,100,128):
        coeff=[0]*(n+1)
        for l in range(1,m+1):
            mult=(m-l)//2+1
            for i in range(2*(m-l)+1):
                for j in range(l+1):
                    coeff[i+2*j]+=mult*comb(2*(m-l),i)*comb(l,j)
        assert sum(coeff)==K
        T=lambda u: 1+min(u,N-u) if 0<=u<=N else 0
        for k,ax,bx in zip(range(n,n+3),(a,b,c),(d,e,f)):
            ap=sum(z*T((k-t)//2) for t,z in enumerate(coeff) if (k-t)%2==0)
            bp=sum(comb(n,t)*(M+h*T((k-t)//2)) for t in range(n+1)
                if (k-t)%2==0 and 0<=(k-t)//2<=N)
            assert 2*ap==ax and 2*bp==2**(n-1)*h*bx
~~~

Conclusion as of the #119 update: the new all-index covariance
identity and the infinite counterexample to generic closure are
distinct from the existing low-edge mass/concentration results.
Neither proves the true middle mixed-slope inequality for the
binary-partition source. Reverse variation is also open. The
terminal theorem remains unproved; keep the root issue open.


For reproduction of the 9309 global posterior checks, in the reference
recurrence of Section 6 change the outer loop to range(1,65) and replace
the low-index checking loop after the m<50 guard by:

~~~python
    binom=[comb(n,t) for t in range(n+1)]
    for k,bk in enumerate(B):
        if not bk: continue
        vals=[(t,Q[(k-t)//2]*binom[t]) for t in range(k%2,n+1,2)
              if 0<=(k-t)//2<len(Q)]
        assert sum(z for t,z in vals)==bk
        p1=sum(Q[(k-t)//2]*binom[t-1] for t,z in vals if t>0)
        p2=sum(Q[(k-t)//2]*binom[t+1] for t,z in vals if t<n)
        U,V=F(p1,bk),F(p2,bk)
        Us=F(B[k-1],bk) if k else F(0)
        Vs=F(B[k+1],bk) if k+1<len(B) else F(0)
        Sstar=n-Us-Vs-(n-2)*Us*Vs
        S0=n-U-V-(n-2)*U*V
        W=(n-U-V)/(n+2)
        assert S0>=Sstar>=0 and U<=Us and V<=Vs
        assert 0<=(n+2)*(U*V-W)==4*U*V-S0<=4
        var=F(sum(t*t*z for t,z in vals),bk)-F(sum(t*z for t,z in vals),bk)**2
        assert 16*(n+1)**2*var<=(n+2)**3*(4*U*V-S0)
        checks+=1
~~~

Replace the final assertion by checks==9309. The executed variant used
carry-free integer packing of exactly the same recurrence. For the parity
sharpness diagnostics:

~~~python
for n in range(4,131,2):
    E=lambda f:sum(F(comb(n,t),2**(n-1))*f(t) for t in range(0,n+1,2))
    assert E(lambda t:t)==F(n,2)
    assert E(lambda t:t*t)-F(n*n,4)==F(n,4)
    U=E(lambda t:F(t,n-t+1))
    V=E(lambda t:F(n-t,t+1))
    W=E(lambda t:F(t*(n-t),(n-t+1)*(t+1)))
    assert U==V==1 and U*V-W==F(4,n+2)
~~~

After the concurrent #120 ratio-ordering obstruction and #121
short-mask adjacent-pair theorem, the same distinction is needed:
neither the generic counterexample here nor #120 refutes the
registered proposition, and the verified/candidate pairwise estimates
cannot simply be summed to close #105's actual full prefix.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
