# Weighted partition merging and the literal negative-variation budget

Root #1; #35 and #76. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Mathematical partial proof (analytic formalization pending), not a terminal
proof/refutation. No inductive PC, growth conjecture, or mixed-block closure
is assumed.

## 1. Results and distinction from concurrent work

Write n=2m, P=numB(n), c=center(n), A=jump(m-1)*numB(n-2),
B=(1+X)^n*numB(m)(X^2). Write p=2n+2, the exact parameter required
for the residual of n at the next doubled-PC induction step. Let
g=polyGap(p,(1+X)*residual(n)), and Vminus(k)=negVariation(g,k).

There exist absolute integers K,C,N such that for every even n>=N and
K<=k<=c-C*n:

* The LITERAL mixed-slope inequality of #105 holds strictly for A,B.
* The LITERAL reverse obstruction of #76 holds:
      Vminus(k) <= g[k].
  In fact Vminus(k)<=g[k-1]<=g[k] on this region.
* P,A,B have strict PC at parameter 2n-1 (and hence ordinary LC) there.

The first two assertions do not depend on the smaller-source or
preceding-source PC hypothesis. In particular the second assertion
controls the accumulated negative second variation itself, not just
a sufficient local quotient-PC inequality. By the verified reverse
envelope lemma it also supplies residual PC(2n+2) there.

Concurrent PR #126 (head 305096079c5180033116841478ff8e072c1873bc)
has a distinct all-depth path Fourier argument for direct source and
residual PC and mixed slopes in a similarly sized region. We do not
claim that overlapping asymptotic region as a new improvement over
#126. The new points here are the exact merge map on actual binary
partitions, its class-conditional weight identity, and the full
accumulated negative-variation estimate via third differences and
initial-prefix absorption. This estimate is not in #126 and does
not appeal to its unformalized theorem.

The constants in the assertions above are existential, NOT an
explicit numerical cutoff. No finite base up to N is certified.
The unresolved unbounded region is the O(n)-width shoulder/central
strip, after removing any independently proved central bands.
The fixed-index gap k<K is covered for the relevant source/residual PC
by the verified cubic-edge results for sufficiently large n, not by
the negative-variation theorem in this note. No claim of a terminal
proof or complete finite reduction is made.

## 2. Exact tilted multiplicity law on actual partitions

Let d run over powers of two at most n and h_d=floor(n/d).
A binary partition is a vector of counts c_d>=0 with sum_d d*c_d=n.
By BBFM/Binary/Source.lean and numerator_eq_sum in Parity.lean,

    F_c(X)=product_d (1+X^d)^(h_d-c_d),
    P(X)=sum_c F_c(X).

The A family consists exactly of c_1>=2, B of c_1=0, since n is even.
This follows from the actual bijections sum_even_split,
summand_appendTwo and summand_doublePart in EvenSplit/Recurrence.
Both classes are nonempty for n>=2. No approximate block distribution.

For any x>0 let H(X)=denB(n)=product_d(1+X^d)^h_d and
w_d=1/(1+x^d). Then F_c(x)=H(x)*product_d w_d^c_d, exactly.
Conditioned on any one of P,A,B, the tilted weight of c is proportional
to that product.

For any stride d and integer t>=1, replace 2t copies of d by t
copies of 2d, retaining all other counts. This preserves n and is
injective, with inverse given by replacing those t copies of 2d.
It pays the exact weight factor

    rho_d^t,   rho_d=w_d^2/w_(2d)=(1+x^(2d))/(1+x^d)^2.

If d=1 in A leave b=2 ones after merging; otherwise set b=0.
For B at d=1 the positive-count event is empty. In every other case
the merge gives an exact bijection of the events

    {c_d>=b+2t}  <-->  {c_d>=b, c_(2d)>=t}

within the chosen family. If 2d>n, both events are empty. Consequently

    Pr_C(c_d>=b+2t)
      = rho_d^t Pr_C(c_d>=b, c_(2d)>=t)
      <= rho_d^t.                                      (1)

This is true for every n,x,d,t, including the actual A and B mixture
weights, not just an artificial ordered-block family. It also proves
joint merge bounds by performing specified merges simultaneously:
if c_d>=2t_d for each merged stride, the new count is
c'_d=c_d-2t_d+t_(d/2), and the map is injective with fixed payment
product_d rho_d^t_d (leave the required two ones in A).

For x=e^(-lambda) in (0,1) put q_d=x^d/(1+x^d). Then
1-rho_d=2q_d(1-q_d)>=q_d. The geometric tail yields

    E_C[c_d q_d] <= 4,                                 (2)
    Pr_C(c_d>h_d/2) <= C0 exp(-c0 h_d q_d),             (3)

where c0,C0 are positive absolute constants. Indeed for (2) sum
Pr(c_d>=s) over s, grouping pairs: E c_d <= b+1+
2 sum_(t>=1)rho_d^t <=3+2/(1-rho_d), and q_d<=1/2.
For (3), for h_d>=16 the event implies c_d>=b+2 floor(h_d/8)
and rho_d^floor(h_d/8)<=exp(-c0 h_d q_d); enlarge C0 for
the bounded h_d case. This proof includes d=1 in B trivially.

## 3. Uniform saddle-point scale (actual denominator reference)

Use H only to select a reference mean and variance. Under tilt, H
is a sum of independent Bernoulli bits: at stride d there are h_d
bits with probability q_d. Write

    mu=sum_d h_d*d*q_d,
    V=sum_d h_d*d^2*q_d*(1-q_d).
    L=n*lambda       if 0<lambda<=1,
    L=n*x            if lambda>=1.

All the limits below are uniform as L tends to infinity, with either
regime allowed along the sequence. Absolute constants c0,C0 may
change at each occurrence. For lambda<=1 and L>=2, use the dyadic
stride 1/(2lambda)<d<=1/lambda, with h_d>=n/(2d).
It supplies V>=c0*n/lambda. For the upper bound use
h_d<=n/d and sum_d d exp(-lambda*d)<=C0/lambda, obtained by
splitting the dyadic sum at 1/lambda. Similarly
sum_d d^2 exp(-lambda*d)<=C0/lambda^2. For lambda>=1, the
unit stride gives V>=c0*n*x; for the upper bound,
sum_d d^a x^d<=sum_(j>=1) j^a x^j<=C_a*x for a=1,2
because x<=exp(-1). Thus

    V asymp n/lambda     (lambda<=1),
    V asymp L            (lambda>=1),
    V -> infinity.                                      (4)

The sum T3 of third absolute centered moments of all H bits is
at most 2 sum_d h_d*d^3*q_d<=C0*n/lambda^2 for lambda<=1
and <=C0*L for lambda>=1. In particular T3/V^(3/2)=O(L^(-1/2)).

An additional exact bound, needed to pay the PC and gap correction,
is

    V <= n*x/(1-x)^2.                                  (5)

To prove it, the identity product_(j=0..J)(1+x^(2^j))=
(1-x^(2^(J+1)))/(1-x) and two logarithmic derivatives give

    sum_(d<=2^J) d^2*q_d*(1-q_d)
      = x/(1-x)^2 - (2^(J+1))^2*x^(2^(J+1))/(1-x^(2^(J+1)))^2.

Use h_d<=n. All terms are nonnegative.

For the actual conditional partition c, the sum S_c has h_d-c_d
bits at stride d. Its mean and variance satisfy the exact formulas

    mu_c=mu-M_c,  M_c=sum_d c_d*d*q_d,
    V_c=V-D_c,    D_c=sum_d c_d*d^2*q_d*(1-q_d).

The expected deficits are much smaller than the saddle width:

    E M_c/sqrt(V) -> 0,  E D_c/V -> 0.                 (6)

For lambda<=1 split at W=2 log(L)/lambda (L large).
Below W, (2) and dyadic geometric sums give E M<=8W and
E D<=8W^2. Above W use c_d<=h_d<=n/d and q_d<=exp(-lambda*d).
The dyadic tails of exp(-lambda*d) and d exp(-lambda*d)
are O(exp(-lambda*W)) and O(W exp(-lambda*W)):
the first stride exceeds W, later strides double, and
s exp(-s) decreases for s>=1. These give O(n/L^2) and
O(nW/L^2). Divide by (4); W/sqrt(V)=O(log L/sqrt L).
For lambda>=1 take W=1+2 log L. Below it use the same
(2); above it n exp(-lambda*d)<=L exp(-(d-1)),
so the high-stride contributions are O(L exp(-(W-1)))
and O(LW exp(-(W-1))) by summing over all integers.
Again W/sqrt(V)=O(log L/sqrt L).
These estimates are uniform, including when x or lambda tends to 0.

## 4. Local Fourier limit through third differences

For a chosen family F=P,A,B let Q(j)=x^j F[j]/F(x).
Its characteristic function phi is the weighted average of the
conditional Bernoulli characteristic functions phi_c, with exactly
the probability law in section 2.

Choose the unique saddle mu=k (integer). For every fixed real u,

    exp(-ik*u/sqrt(V))*phi(u/sqrt(V)) -> exp(-u^2/2).    (7)

Here is a direct proof, including uniformity over both tilt regimes.
For each conditional centered bit Y, the elementary Taylor inequality
|E exp(i theta Y) - 1 + theta^2 E[Y^2]/2|
<= |theta|^3 E|Y|^3/6 follows from the third-order integral
remainder for exp. The conditional third moment sum is <=T3.
Moreover the largest individual normalized variance is at most
(T3/V^(3/2))^(2/3), by the L^3 >= L^2 moment inequality.
For theta=u/sqrt(V), each centered factor therefore tends uniformly
to 1 and the sum of squared deviations is o(1) (sum of deviations
is bounded, max tends to 0). The expansion log(1+z)=z+O(|z|^2)
then gives the product exp(-u^2 V_c/(2V)+o(1)), uniformly on
bounded u and all c. The centered phase differs from the phase
at k by -u M_c/sqrt(V). By (6) and
|exp(-a+it)-exp(-b)|<=|t|+|a-b| for a,b>=0, averaging proves (7).

Compact-frequency convergence is insufficient for curvature; the
following uniform bound controls all frequencies. For each stride,

    |1-q+q exp(i d theta)|^(h_d-c_d)
      <= exp(-2(h_d-c_d)q(1-q) sin^2(d theta/2)).

Using only that stride and splitting the average according to
c_d<=h_d/2, (3) gives the following estimates.

* If lambda<=1, |theta|<=lambda, use the stride
  1/(2lambda)<d<=1/lambda. The good-event term is bounded by
  exp(-c0 V theta^2), the bad mass by C0 exp(-c0 L).
* If lambda<=1, lambda<=|theta|<=1, use a dyadic stride
  1/(2|theta|)<d<=1/|theta|. Its q is bounded below, its
  sin^2 is bounded below by a positive absolute constant,
  and h_d>=c0 n|theta|. Thus |phi|<=C0 exp(-c0 n|theta|).
  For 1<=|theta|<=pi the same estimate holds using d=1.
* If lambda>=1, use d=1 throughout [-pi,pi], q_1 asymp x,
  h_1=n. The bound is exp(-c0 V theta^2)+C0 exp(-c0 L).

In scaled u=theta sqrt(V), the small-frequency interval has length
O(sqrt L) in both cases. For lambda<=1 the outer interval begins
at |u|>=c0 sqrt L and n/sqrt V asymp sqrt L. It follows that
for every FIXED nonnegative integer r, the scaled Fourier integrals
are uniformly integrable with weight |u|^r: the additive bad term
contributes O(L^((r+1)/2) exp(-c0 L)); the outer term is bounded by
the integral of C0 |u|^r exp(-c0 sqrt L |u|) from c0 sqrt L to infinity.
Together with (7), the Gaussian limit holds in weighted L^1 for
each such r. There is no approximation of the lower partition blocks.

Fourier inversion, applied to the exact finite coefficient law Q,
then gives for each fixed h and r=0,1,2,3

    V^((r+1)/2) Delta^r Q(k+h)
      -> (1/(2*pi)) integral_R (-i*u)^r exp(-u^2/2) du. (8)

Here Delta is forward difference. The multiplier
sqrt(V)(exp(-i*u/sqrt(V))-1) is bounded by |u|;
the fixed shift contributes a phase tending to 1.
The limits are respectively a0, 0, -a0, 0 with
a0=1/sqrt(2*pi). We will use bounds through r=3 rather than merely
the curvature asymptotics of a local CLT.

## 5. Entire mixed-slope determinant (all shifts already summed)

For F=P,A,B let a_F=Q(k-1)/Q(k), b_F=Q(k+1)/Q(k).
By (8),

    a_F,b_F=1+o(V^(-1/2)),
    gamma_F=1-a_F*b_F=(1+o(1))/V.                     (9)

For the second identity, with D_j=Q(j+1)-Q(j), use
gamma=-(D_k-D_(k-1))/Q(k)+D_(k-1)*D_k/Q(k)^2;
the product is o(1/V). The original neighboring ratios are
x*a_F and b_F/x. Since the identical denominator saddle was used
for A and B, the normalized literal mixed-slope condition is exactly

    2*(a_A-a_B)*(b_B-b_A) <= gamma_B.

Its left side is o(1/V), while gamma_B=(1+o(1))/V>0.
Thus it holds strictly, uniformly as L->infinity. This is the full
source determinant, including all cross-index terms; no sign
assumption or fixed-shift inequality has been imposed.

Also (5) and (9) give strict PC(2n-1) for P,A,B. For completeness,
with u=x*a_F and v=b_F/x, the normalized PC slack at p' is
p'*(1-u*v)-(1-u)*(v-1). In the small-tilt regime
(1-x)*sqrt(V) asymp lambda*sqrt(V) asymp sqrt L, so
(1-u)*(v-1)=(1+o(1))*(1-x)^2/x.
The same holds when lambda>=1, using a_F,b_F->1 and 1-x bounded
below. Since (2n-1)/V >= (2-1/n)*(1-x)^2/x by (5),
strict PC follows uniformly.

## 6. Literal reverse gap and its first difference

All indices in this argument, including the neighbors in the gap,
are strictly below c, so (1+X)*residual(n) has exactly the coefficients
f_j=P[j], by the protected residual_identity. Set f_{-1}=0.
Use p=2n+2 and g_j=f_j-envelope(p,f_j,f_(j+1))
-envelope(p,f_(j-1),f_j) (with zero back term at j=0).
For a positive triple, set u=f_(j-1)/f_j, v=f_(j+1)/f_j.
An exact algebraic simplification is

    g_j/f_j =
       (1-u*v)/((1+u)*(1+v))
       - u*(1-u)^2/((p-2)*(1+u)^3)
       - v*(1-v)^2/((p-2)*(1+v)^3).                  (10)

For a fixed saddle k, put a_l=Q(k+l-1)/Q(k+l),
b_l=Q(k+l+1)/Q(k+l), gamma_l=1-a_l*b_l.
Write G_l=g_(k+l)/f_(k+l). At any fixed l, (8)-(10) give

    G_l = x/((1+x)^2*V)
          - (1-x)^2/((p-2)*(1+x)^2) + o(x/V).         (11)

Here are details of uniformity near x=0 and x=1. Substitute
u=x*a_l, v=b_l/x in (10), to rewrite G_l as

    x*gamma_l/((1+x*a_l)*(x+b_l))
    - x*a_l*(1-x*a_l)^2/((p-2)*(1+x*a_l)^3)
    - b_l*(x-b_l)^2/((p-2)*(x+b_l)^3).

As a_l,b_l=1+o(1/sqrt V), both denominators are bounded away from 0.
The first term is x/((1+x)^2 V)*(1+o(1)). The correction is its
value at a_l=b_l=1 plus O((|a_l-1|+|b_l-1|)/(p-2)),
with absolute Lipschitz constants on 0<=x<=1, 1/2<=a_l,b_l<=2.
For lambda>=1 this error is o(1/n)=o(x/V) by (4).
For lambda<=1, sqrt V/n=O(1/sqrt L), so the error is o(1/V).
The correction at a=b=1 is exactly (1-x)^2/((p-2)(1+x)^2).
By (5), its ratio to the leading term is <=n/(p-2)=1/2.
In particular for all sufficiently large L,

    G_l >= c0*x/V >0.                                (12)

To obtain the crucial signed monotonicity for small lambda,
use (8) through r=3. For consecutive fixed l, the changes of
a_l and b_l are O(1/V), since a_l=1-D_(k+l-1)/Q(k+l)
and b_l=1+D_(k+l)/Q(k+l). The exact representation of gamma
used in section 5 gives gamma_(l+1)-gamma_l=O(V^(-3/2)):
the second-difference numerator changes by the third difference
O(V^-2), Q is asymp V^-1/2 and its relative change is O(V^-1/2).
The product term is a product of two O(V^-1/2) terms whose
individual changes are O(V^-1). Using the rewritten (10),

    |G_(l+1)-G_l|=O(V^(-3/2))                         (13)

when lambda<=1: x is bounded below, the first term has the
indicated gamma-change bound and denominator changes O(1/V).
The correction changes by O(1/(p V)), which is O(V^-3/2)
since sqrt(V)/p=O(1/sqrt L).

Equations (12)-(13) imply, at saddle k and for consecutive fixed l,

    g_(k+l+1)/g_(k+l)
       = exp(lambda)*(1+O(1/sqrt V)) > 1             (14)

for all sufficiently large L and lambda<=1. The last inequality
uses lambda sqrt V>=c0 sqrt L, not an assumed monotone gap.

For lambda>=1, (11)-(12) imply G_l/G_0=1+o(1)
for fixed l (the common leading expression is >=c0 x/V).
It follows that g_(k+l)/g_k=x^(-l)*(1+o(1)).
In this regime x<=exp(-1), so both strict monotonicity and strict
convexity hold at the saddle, for all sufficiently large L:

    g_(k+1)>g_k>0,
    Delta_back^2 g_k/g_k
        = 1-2x+x^2+o(1)>0.                          (15)

The last estimate is uniform even as x tends to zero, because the
two backward ratios are x and x^2 times 1+o(1).
Together (14)-(15) give actual monotonicity away from a fixed
central shoulder and convexity over the initial large-tilt portion.
The known gap-decrease witness #106 is not contradicted, since
its normalized center distance stays bounded.

## 7. Pay the accumulated negative variation, not only local PC

We now turn uniform asymptotics into a statement for every n,k in
the stated domain. Since H has nonnegative independent Bernoulli
factors, mu(lambda) is strictly decreasing from H degree/2 to 0.
Every summand F_c has degree deg(H)-n, because sum d*c_d=n;
its common center is c. Hence mu(0)=c+n/2. Every 0<k<=c has a
unique positive saddle lambda_k with mu(lambda_k)=k.

For lambda>=1, mu<=n sum_d x^d<=n*x/(1-x),
so L=n*x>=(1-e^-1)*k. For lambda<=1, V_H(0)<=
(n/4) sum_(d<=n) d <= n^2/2, and V_H(lambda)<=V_H(0).
Since mu(0)-mu(lambda)=integral_0^lambda V_H(t) dt,
the condition k<=c-C*n implies lambda_k*n>=2C+1.
Thus for all k>=K0 and k<=c-C*n, L is as large as desired by
choosing absolute K0,C. The saddle condition holds for all
intermediate indices, with the same constants, since lambda_j
decreases with j. Increasing C ensures the neighbor indices
needed by all differences stay strictly below c.

Choose a fixed K0 large enough for (12), (14), (15) and the
local ratio estimates at all these indices. For all sufficiently
large n, the saddles of the finitely many indices K0..K0+4
have lambda>=1: mu(1)>=n/(1+e) tends to infinity.
Also for these indices, n*q_1<=j, so x_j<=j/(n-j).
From (8)-(9), with K0 chosen sufficiently large uniformly,
f_(j+1)/f_j>=1/(2x_j)>=(n-j)/(2j), and
g_j>=c0 f_j*x_j/V_j>=c1 f_j/n by (4),(12).

For the initial prefix 0<=j<=K0, every f_j is positive and
nondecreasing (verified numB_shape). Since envelope(p,a,b)
is nonnegative and <=2*min(a,b) for p>=3 and a,b>=0,
|g_j|<=5*f_j, including the zero boundary. Extend g to zero
at negative indices. Therefore

    negVariation(g,K0)
      <= sum_(j<=K0) |g_j-2g_(j-1)+g_(j-2)|
      <= 20*(K0+1)*f_(K0).

By (15), no negative second variation is added at
K0+1,..,K0+4 for n sufficiently large. Set J=K0+4.
The three growth steps from K0 to J-1 give
f_(J-1)>=c2*n^3*f_(K0) (c2 depends only on fixed K0).
Hence g_(J-1)>=c3*n^2*f_(K0), eventually exceeding the entire
initial negative-variation bound. Thus

    negVariation(g,J) <= g_(J-1).

For any J<k<=c-C*n, put d_j=g_j-g_(j-1).
By (14)-(15), d_j>=0 for J<=j<=k, and
max(0,-Delta_back^2 g_j)=max(0,d_(j-1)-d_j)<=d_(j-1).
Sum and telescope exactly:

    negVariation(g,k)
      <= negVariation(g,J)+sum_(j=J+1..k)d_(j-1)
      <= g_(J-1)+g_(k-1)-g_(J-1)
      = g_(k-1)<=g_k.

The same holds at k=J by its base estimate. This is exactly
VariationBoundary.negVariation (ReverseBernoulli.polyGap p
((1+X)*residual n)) k <= polyGap p ... k.
Taking K=J proves section 1. This uses no preceding LC/PC premise
except the already unconditional source unimodality for the finite
initial-prefix bound. In particular it does not infer monotonicity
at a dyadic shoulder where the actual gap need not be monotone.

## 8. Exact diagnostic and formalization status

The all-t weight identity (1) was checked with Python Fraction
on 14,582 actual binary partition profiles over even n=2..64,
four rational tilts (1/4,1/2,3/4,1) and three partition classes:
384 class/tilt cases, 11,080 exact tail identities AND inequalities,
zero failures. This is only supplemental evidence for the exact
bijection; no finite bound or Fourier theorem is inferred from it.

Reproducer:

    from fractions import Fraction as F
    from collections import defaultdict
    from functools import lru_cache

    @lru_cache(None)
    def profiles(n,d):
        if d==1: return ((n,),)
        return tuple(p+(c,) for c in range(n//d+1)
                     for p in profiles(n-c*d,d//2))

    cases=identities=profiles_seen=0
    for n in range(2,66,2):
        ds=[1<<j for j in range(n.bit_length())]
        cs=profiles(n,ds[-1]); profiles_seen+=len(cs)
        for x in [F(1,4),F(1,2),F(3,4),F(1)]:
            w=[1/(1+x**d) for d in ds]
            rho=[w[j]**2/w[j+1] for j in range(len(ds)-1)]
            ws=[]
            for c in cs:
                v=F(1)
                for a,b in zip(c,w): v*=b**a
                ws.append((c,v))
            for cls in ('all','A','B'):
                sub=[(c,v) for c,v in ws if cls=='all'
                     or (cls=='A' and c[0]>=2) or (cls=='B' and c[0]==0)]
                mass=sum(v for c,v in sub); assert mass>0; cases+=1
                for j,d in enumerate(ds[:-1]):
                    b=2 if cls=='A' and j==0 else 0
                    if cls=='B' and j==0:
                        assert all(c[0]==0 for c,v in sub); continue
                    tail=defaultdict(F); image=defaultdict(F)
                    for c,v in sub:
                        for h in range(1,max(0,(c[j]-b)//2)+1):
                            tail[h]+=v
                        if c[j]>=b:
                            for h in range(1,c[j+1]+1): image[h]+=v
                    for h in range(1,n//(2*d)+2):
                        assert tail[h]==rho[j]**h*image[h]
                        assert tail[h]<=rho[j]**h*mass
                        identities+=1
    print(profiles_seen,cases,identities)
    # 14582 384 11080

The independent Lean contribution BBFM7PartitionTiltMerge.lean
implements the actual Part n merge, injectivity, count balance,
weight payment, finite mass bound, and all-parameter geometric
tails in the A/B/full classes. These are Lean candidates only:
local Lean/Lake/elan/gh are absent; direct GitHub git/DNS fails.
The pinned-toolchain Research CI and axiom audit are required.
Sections 3-7 are a mathematical argument, NOT Lean-checked code.
In particular the tail-to-moments, uniform Fourier, finite-difference
and accumulated-prefix proof remain to be formalized. No protected
source modified. Do not merge unverified Lean or close #1/#76.

Next mathematical target: lambda*n bounded (central-scale shoulder).
For that regime the Gaussian limit used here is not justified:
the highest strides have nonvanishing normalized variances.
A genuine central-scale strict curvature or direct compensated
reverse argument is still needed, rather than extrapolating (8).
