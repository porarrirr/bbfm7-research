# Actual source signed curvature at the N=128..208 saddle

Root #1; task #314, claim 7300525597. Independent continuation of #344,
#349, #149, #322, #325, #329, #334, #339. The purpose is to certify the
mathematical source connection in the already covered parameter range,
not to announce a smaller threshold.

## Statement and scope

Let P=numB(2m), z=exp(-lambda), 0<lambda<=1/8, N=m*lambda in [128,208].
Put L=1/lambda, w_i=2^i, m_i=floor(m/w_i), t_i=lambda*w_i,
p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)). The finite sums below are
over all actual levels, stopping when m_i=0. Set

    mu=sum 2 m_i w_i p(t_i), V=sum 2 m_i w_i^2 v(t_i).
    h_j=z^j P[j]/P(z).

For the actual original numerator, at an integer k=mu-4L, k>=1,
the mathematical signed-arc certificate of #344, independently
replayed here, gives the following strictly positive lower bound:

    pi V^(3/2) (2 h_k-h_(k-1)-h_(k+1))
       >= 601881613375653 / 20000000000000000000 > 3/100000.

In particular the stated saddle positions have strict log-concavity
(by arithmetic-geometric mean and detilting). This assertion is a
mathematical interval-certificate conclusion, NOT a kernel-verified
Lean theorem. It uses the signed comparison, not the weaker absolute
error envelope of #349. No assertion about deleted-root families,
other tilts, N>208, or the terminal proposition is made by this note.

## 1. Actual source law and moments, no free probabilistic input

Use the literal normalized joint law from #325 (exact head
7b7c7db614a8406f6c88aacb042f673854fcdd58, Research 46572389172 success).
At each level, l_i=m_i-j_i, 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2);
the conditional bit list has 2(m_i-l_i) bits of stride w_i and l_i
bits of stride 2w_i. Its joint weight is proportional to the product
of r_i^l_i where r_i=1-2v(t_i). Hence the complex normalized source
equals the average of the literal conditional characteristic product.
The *same* law yields, exactly,

    X=lambda*(mu-mu_J)=sum 2 t_i (p(t_i)-p(2t_i)) l_i >=0,
    lambda^2 (V_J-V)=sum t_i^2 (4v(2t_i)-2v(t_i)) l_i.

No equality to an independently generated law is being imposed.
The path supports, moment identities, and exact source inversion
are provided by #325 and #318. Write s=theta sqrt(V), beta=theta/lambda,
a_J=V_J/V and b_J=(mu_J-k)/sqrt(V).

The shifted Gaussian on this path is cos(b_J s) exp(-a_J s^2/2).
The actual complex Fourier phase is its signed Bernoulli-product
counterpart averaged under this law. The ratio lower bound comes
from every group's minimum:

    lambda^2 V_J >= sum m_i t_i^2 min(2v(t_i),4v(2t_i)).

A box lower bound v_l for lambda^2 V/N and upper v_u follow from
m_i >= N/t_i-1 and m_i <= N/t_i. The pivot u is lambda times the
largest dyadic <=L, so 1/2<u<=1. Since lambda<=1/8 and N>=128, the
relative levels -3 through 6 all exist (t_6<=64). The bound
a_min from their group minimum divided by v_u is therefore valid
for EVERY supported path, not just a high-probability event.

For the expected positive variance shift D use E l_i <=
min(m_i,3/(2p(t_i))) from #292. Summing the positive part of each
explicit coefficient proves E a_J <= 1+D/(v_l N).

## 2. Signed displacement with exact conditional domination

The conditional excess e_i above the minimum possible lag satisfies
Pr(e_i>=h | past)<=r_i^h, by reflection of the actual source block
weights and monotonicity of the continuation prefix. The exact floor
transition gives l_i<=(l_(i-1)+1)/2+e_i (root l_0=e_0).
The geometric tail bounds give E[p_i e_i | past]<=1/2 and
E[(p_i e_i)^2 | past]<=1: use r_i<=1-p_i and the finite tail sums
bounded by r/(1-r), r(1+r)/(1-r)^2. Thus E[p_i l_i]<=3/2,
||p_i l_i||_2<=5/2 by iterating the affine inequality; p decreases
with the dyadic stride. This is consistent with the stronger
verified #292 moment endpoints. On t<=1/4096, p>=1/3 and
||l_i||_2<=8.

For each interval box choose the upper coefficient A_j for
2t(p(t)-p(2t)), upper ratio r_j, and cap K_j=floor(N_upper/t_lower).
For selected j=-12..h, h in {1,2,3,4}, sequential inverse-CDF
domination by independent capped geometrics G_j is justified:
conditional actual excess tails are no larger than those of G_j,
even after conditioning on all prior choices. Use fresh uniforms
to choose each actual conditional excess and the matching G_j.
Only these comparison variables are independent; the actual
lags are not. For K_j>=4096 the comparison is the *untruncated*
geometric, with its untruncated mean and variance. Add fictitious
fine levels if necessary (all their coefficients are nonnegative).

The exact iteration gives the nonnegative dominator Z plus a
remainder R with ||R||_2<1/40:

    0<=X<=Z+R,
    Z=10^-8 + sum_(j>h through 6) A_j N_upper/t_lower
       +sum_(j=-12..h) A_j
       +sum_(i=-12..h) G_i sum_(j=i..h) A_j 2^(-(j-i)).

Indeed a(t)=2t(p(t)-p(2t))<=min(t,t^2/2), by p in [0,1/2]
and |p'|<=1/4. For the omitted fine levels t<=1/8192 the L2 cost
is <=4/(3*4096^2), and the predecessor cost is <=8*17/8192.
The combined sum is <1/40. The omitted coarse displacement is
at most 4*208 exp(-64)<10^-8, using l_i<=N/t_i.

For S=4, 0<=x<=z implies (x-S)^2<=S^2+max(0,z(z-2S)).
Take Y=min(X,Z), use X-Y<=R and Minkowski. Then

    ||X-S||_2 <= sqrt(S^2+
      (E Z^2-2S E Z+sqrt(E Z^2 E[(Z-2S)^2]))/2)+1/40 = A (upper).
    E[(X-S)_+] <= (E Z-S+||Z-S||_2)/2+1/40 = An (upper).
    ||(X-S)_+||_2 <= ||Z-S||_2+1/40 = Ap (upper).

The actual square is NOT monotone in X. The above endpoint inequality
and the positive-part identity are required. They justify the signed
square/one-sided phase payments without treating domination as an
equality of means or independent actual coordinates. The exact moments
of G=min(geometric(r),K) are

    E G = r(1-r^K)/(1-r),
    E G^2 = r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2.

The independent comparison law has variance equal to the sum of the
coefficient squares times these geometric variances. The rational
checker takes the minimum of the four valid upper bounds separately.

## 3. Exact integrated Gaussian (not the unshifted Jensen surrogate)

For d>0, define J0=integral over R of exp(-d s^2) cos(b s),
J1=integral over R of s exp(-d s^2) sin(b s), and
J2=integral over R of s^2 exp(-d s^2) cos(b s).
The ordinary Gaussian Fourier transform gives
J0=sqrt(pi/d) exp(-b^2/(4d)). The integrable derivatives of
sin(b s)exp(-d s^2) and s cos(b s)exp(-d s^2) give

    2d J1 = b J0,
    2d J2 = J0-b J1.

Both primitives tend to zero at both infinities. Thus, using evenness
and d=a/2,

    integral_0^infty s^2 exp(-a s^2/2) cos(b s) ds
       = sqrt(pi/2) a^(-3/2) (1-b^2/a) exp(-b^2/(2a)).

This is exact even for negative signed curvature. The new
ExactShiftedGaussian module uses pinned Mathlib's
fourierIntegral_gaussian and integral_eq_zero_of_hasDerivAt_of_integrable,
not differentiation under an integral. The repaired #344 Bernstein
inequality with r=1/sqrt(a), x=b^2/a implies for a>=16/25

    integral_0^infty ... >= sqrt(pi/2) [1-3(a-1)/2-13 b^2/5].

The ActualGaussianIntegral module applies it to the actual finite
jointExpect: the minimum group variance is explicit, clipping only
unsupported lag sequences to establish integrability, then exact
finite-sum interchange and actual mean/variance identities. Thus
the lower bound for the full Gaussian signed curvature is

    G = sqrt(pi/2) [1-3D/(2 v_l N)-13 A^2/(5 v_l N)].

No Gaussian Fourier identity or separate law is now a mathematical
premise. The Lean candidate theorem still takes an explicit
deterministic reserve inequality; its finite interval replay remains.

## 4. Actual signed low arc and recovered damping

Use #329's kernel-verified signedBernoulli (head c33cff0e, Research
46571425357 success) and #334's one-sided rotated product telescope
(head b2691999, Research 46573380812 success). For a logistic bit
p=p(t), y=beta*t, we have pt<=1-2p, by exp(t)>=1+t.
For 0<=beta<=9/32, the centered bit has nonnegative real part
and nonpositive imaginary part. For the real part,
Re>=1-2p-(1-p)(p y)^2/2>=0 because p y<=1-2p<=1.
For the imaginary part, on 0<=y<=4 its derivative is
-2p(1-p) sin(y/2)sin((1-2p)y/2)<=0 and it starts at zero.
For y>=4, (1-p)y>=2 and sin(p y)>=p y/2 by the small centered
angle, so (1-p)sin(p y)>=p while p sin((1-p)y)<=p.
This proves the signs for all strides, not just y<=1.

The actual phase is (4-X) beta. Its positive side is at most
4*(9/32)=9/8<pi. The adverse first imaginary error therefore
uses max(0,-sin((4-X) beta))<=beta*(X-4)_+. The actual source
one-sided theorem in ActualSignedArc128 uses exactly the signed
bit list and actual mean deficit, not a free X. The remaining
real and imaginary-pair errors cost U+T^2/2, where U,T are the
sums of fourth and cubic costs. The pointwise signed errors
from #329 are v|1-2p| |y|^3/6 and
max(v(1-3v),3v^2) y^4/24. The group maxima provide the bounds

    T <= B3 s^3/(6 (v_l)^(3/2) sqrt(N)),
    U <= B4 s^4/(24 v_l^2 N).

For the cubic coefficient also use v(1-2v), increasing on
[0,1/4]; for the fourth use min(v,max(...)), with the first
quadratic maximized by clipping 1/6 to the variance interval.
All coefficients are computed for two original bits and one
merged bit separately, then their maximum is used.

For beta in a slab [alpha,B], choose relative levels j>=-3
with B t_upper<=2. Write f(x)=1-x^2/6+x^4/120-x^6/5040.
On [0,2], sin x/x>=f(x)>0 and f is decreasing (alternating
Taylor and elementary derivative). Group angular lower payments
o=2 v_lower f(B t_upper/2)^2, g=4 v2_lower f(B t_upper)^2
give exponent at least beta^2 t^2/2 times
m_i min(o,g)+(m_i-l_i)(o-g)_+.
At most k omitted factors cost k*(9/32)*beta^2: each individual
bit obeys t^2 v(t)<=4/e^2<9/16 and 1-cos y<=y^2/2.
The resulting baseline exp(-d s^2) uses the lower floors
and upper v_u; the extra one-level factor W=exp(-c(m_i-l_i))
uses c=alpha^2 t_lower^2(o-g)_+/2. Its mean is bounded by
exp(-c*m0)+(1-exp(-c*m0))*min(1,L0/m0), with
m0=N_lower/t_upper-1 and L0=min(N_upper/t_lower,3/(2p_lower)).
This follows by the chord of the exponential on l_i/m_i in [0,1]
and the actual unconditional lag first moment. For E W^2 use 2c.
Take the minimum of these one-level bounds, never their product.
For the cross error, E[W(X-4)_+]<=min(An,Ap sqrt(E W^2)).
This is valid under arbitrary dependence. The partition-function
identity of #349 could give a different stronger envelope, but
is not needed for the N=128 signed certificate.

## 5. Tail and omitted-level audit

Fine relative levels j<-12 satisfy t<=1/8192 and
sum t<=1/4096, sum t^2<=4/(3*8192^2),
sum t^3<=8/(7*8192^3). Their variance upper payment is <=1/8192,
cubic/fourth payments <=2 sum t^2 and 4 sum t^3,
positive variance shift <=8 sum t^2.
For j>6, the first t is in [64,128], and doubling gives
ratios <=2^r exp(-64) in the terms t^r exp(-t), r<=3.
Using e>8/3 bounds the upper variance tail by
512 exp(-64)<10^-8; the cubic and fourth tails by
16*128^2 exp(-64), 32*128^3 exp(-64), respectively.
Combined with their fine payments these fit the 10^-6 pads.
The positive variance shift coarse cost is <=
8*208*128 exp(-128); combined with the fine cost this fits 10^-5.
These pads apply even when the actual depth is arbitrarily large.

For beta in [9/32,2] use the same angular slabs with zero
omissions. For theta in [2 lambda,1], choose the smallest dyadic
w with w theta>=1, so w theta in [1,2], lambda w<=1.
v(lambda w)>=3/16 and v(2lambda w)>=8/81.
The group exponent is >1/8 since sin(w theta/2)>=5/12
and sin(w theta)>=4/5. At m/w>=128, floor(m/w)>=7m/(8w).
Hence |psi|<=exp(-m theta/20)<=exp(-sqrt(N)*s/25).
For 1<=theta<=pi, on l_0<=m/2 the unit bits alone pay exp(-m/16);
the actual complement is <=exp(-m/8) by its conditional geometric
tail. Thus |psi|<=2 exp(-m theta/64)<=2 exp(-sqrt(N)*s/80).
The start s is >=8 sqrt(v_l N). No Fourier aliases are omitted.

The exact multiplier M(s)=2V(1-cos(s/sqrt(V))) is nonnegative
and <=s^2 with s^2-M(s)<=s^4/(12V). Since lambda<=1/8,
V>=64 v_l N. Pay the lattice difference against the absolute
Gaussian envelope, not its signed value. The Gaussian outer tail
beyond beta=9/32 uses the same recovered original-group damping
with o=2v_lower,g=4v2_lower and deterministic a_min/2.
The full signed curvature lower is therefore exactly the G-error-
tail-lattice budget computed in #344's script.

For every finite slab, use nonnegative moment integrals enlarged
to [alpha sqrt(N_lower*v_l), B sqrt(N_upper*v_u)].
The Gaussian arc upper is the smaller of a tail difference and
the chord-in-squared-frequency payment (split at the midpoint).
The Gaussian tail recurrence follows by integration by parts;
Mills upper and lower are e^(-d a^2)/(2 d a) and
a e^(-d a^2)/(1+2 d a^2). The latter follows by bounding
the residual integration-by-parts integral by the tail/a^2.
The integral of s^r e^(-d s) on [a,infty) is exactly the
finite binomial/factorial expansion after s=a+x.
The ordinary pi constants used in rounding satisfy
886/1000<sqrt(pi)/2<887/1000 and 1253/1000<sqrt(pi/2);
for example the elementary Machin arctangent series bounds
3.1415<pi<3.1416 suffice.

## 6. Independent exact replay and coverage

Re-executed the standard-library Python Fraction reproducer in
joint-gaussian-recovered-damping.md on this session's container,
using the same four commands as #344. Independently added an
exact area audit at each batch: append the accepted closed boxes
(a,b,N,U,lower) and assert sum((b-a)*(U-N)) equals
(ihi-ilo)/(2*ucells)*(end-start) if no failed terminal leaves.
This checks area in addition to the recursive partition
construction; accepted boxes are disjoint in their interiors
by the recursion. The original grid and every bisection are
closed, hence boundary points are included.

Executed results (attempts / accepted leaves / failed leaves /
covered area / exact minimum):

    0..32:   640 / 640 / 0 / 10 / 5769281168720766933/100000000000000000000
    32..64:  710 / 675 / 0 / 10 / 3132656488092209/5000000000000000000
    64..96:  752 / 696 / 0 / 10 / 601881613375653/20000000000000000000
    96..128: 640 / 640 / 0 / 10 / 156032569884292643/25000000000000000000

Total 2742 attempted, 2651 accepted, 91 unsuccessful internal
boxes bisected, zero failed leaves, exact area 40 = (1-1/2)*(208-128).
The minimum occurs on the accepted box
u in [99/128,199/256], N in [130,131]. Each command prints RESULT
with zero failed leaves and completes its area assertion. The
exponential enclosure uses the exact positive Taylor sum on [0,1],
geometric remainder and outward-rounded repeated squaring; sqrt
uses integer isqrt; all comparisons and boundaries are Fraction.
No floating acceptance decisions. This is external reproducible
certificate evidence over the full closed rectangle, NOT Lean
kernel replay or a claim about the weaker absolute error in #349.

## 7. Lean evidence boundary and next obligation

#344 initial exact-head CI (46572263869, job 142386025327) failed:
missing noncomputable on two real definitions and an unsolved
-x/2+x/2=0 in the exponential cancellation. Both fixed on the
new branch. New modules ExactShiftedGaussian, ActualGaussianIntegral,
ActualSignedArc128 are uncompiled Lean candidates. Reused byte-identical
#325, #329, #334 verified modules, and #339's repaired pinned head
0d9cfae420d874e62ab53df8fefa532853203f17 (its own CI pending when
copied). The full analytic derivation above makes the mathematical
connection explicit, but Lean must still prove the uniform outward
box enclosures, primitive integration and tail transports in one
source endpoint, and replay the 2651 leaves. No terminal proof claim.
Local Lean/Lake/gh absent and direct git DNS fails, so the mandatory
local verifier cannot run. Require current-head Research verification
and independent review; keep #314 and #1 open.
