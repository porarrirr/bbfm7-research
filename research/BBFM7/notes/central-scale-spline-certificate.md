# Explicit central-scale certificate via actual dyadic paths and six-uniform splines

Root #1; related #35, #76, #103, #105, #116, #126, #131 and #133.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This is a new **explicit mathematical partial proof with exact finite
arithmetic evidence**, not a Lean-certified terminal theorem. The
analytic proof and finite certificate have not been formalized in Lean.
The all-depth identity below uses the verified #105 two-level identity
(3c5554930c84434e416e120d9f04f24dc0f4d6c6); no result of the
unverified Fourier or strong-chord candidates is assumed.

## 1. Result, with an explicit row threshold

Write P_m=numB(2m), c=center(2m), H=2^floor(log2 m),
A_m=jump(m-1)*P_(m-1), B_m=(1+X)^(2m) P_floor(m/2)(X^2).
For EVERY m>=2^14 (all binary mantissas and carry patterns), the
following hold.

For F=P_m,A_m,B_m and q=0,1,2, let F_q be its formal coefficient
sequence F/(1+X)^q. When F=P_m use instead the literal corrected
quotients R_0=P_m, R_1=residual(2m), R_2=secondResidual(2m).
For every integer k satisfying

    |k-(c-q/2)| <= 3H,

the three relevant coefficients are positive and

    1-F_q[k-1]*F_q[k+1]/F_q[k]^2 > 1/(200 H^2).          (C)

They satisfy strict PowerConcaveAt(p) for every real p>=3200.
For the actual A_m and B_m (and also their formal q=1,2 quotients),
write u_F=F_q[k-1]/F_q[k], v_F=F_q[k+1]/F_q[k]. Then

    1-u_B v_B - 2(u_A-u_B)(v_B-v_A) > 1/(200 H^2).       (M)

Thus the exact full-source mixed-slope inequality of #105 holds
with positive slack, including all large carry rows. This proves
the actual source LC, the source and residual doubled-PC
requirements, and the mixed-slope requirement throughout this
central-scale strip, independently of lower-source PC or reverse
variation. It does not claim the global reverse-variation
sufficient condition itself.

The new region includes the non-Gaussian shoulders H<|k-c|<=3H,
beyond #103's unconditional source band H. Unlike the existential
threshold in #126, this cutoff and width are numerical. It does
NOT yet meet #126's unknown outer boundary D*m; the intervening
strip and all remaining finite rows still need proof. No claim
that m<2^14 has been certified is made.

## 2. Exact source paths and uniform lag moments at X=1

Put m_i=floor(m/2^i), i=0..d=floor(log2 m), l_i=m_i-j_i.
Iterating #105's literal sourceBlock_twoLevel and
prefixNumerator_eq_blocks gives the exact expansion

    P_m(X) = sum_paths product_i
             (1+X^(2^i))^(2j_i) (1+X^(2^(i+1)))^l_i,
    0<=j_0<=m, 0<=j_i<=floor(j_(i-1)/2).

All summands have degree 2c; A is precisely the subfamily j_0<m,
B the subfamily j_0=m. At X=1 the normalized path weights within
EACH family are proportional to 2^(-sum_i l_i).
All path factors are actual source factors, not surrogate masks.

Condition on earlier choices. The minimum allowed lag at i>=1 is
L_i=m_i-floor(j_(i-1)/2), so L_i<=(l_(i-1)+1)/2. At i=0 the
minimum is 0 for P, 1 for A, and the choice is fixed at 0 for B.
The weight of the later completions is antitone in the current
lag, since a larger lag decreases the next cutoff and all weights
are nonnegative. Shifting the numerator of a conditional tail
sum by s therefore gives

    Pr(l_i-L_i>=s | earlier choices)<=2^(-s), s>=0.      (L)

This immediately yields E l_i<=3, uniformly in every family and
every level: the conditional excess has expectation <=1,
and E l_i <=(E l_(i-1)+1)/2+1.

A sharper uniform moment, essential to the numerical cutoff, is

    E r^l_i <= (2-r)^(-3), 1<=r<2.                       (MG)

For the excess, (L) gives E r^excess<=1/(2-r), by comparison with
a geometric distribution. The initial bound is immediate also
for A, using r(2-r)^2<=1. For the induction put u=sqrt(r). Then

    E r^l_i <= u/(2-r) E u^l_(i-1)
              <= u/((2-u^2)(2-u)^3) <= (2-u^2)^(-3).

The final scalar inequality is exact:

    (2-u)^3-u(2-u^2)^2=(u-1)^2(8-u^3-2u^2)>=0

for 1<=u<sqrt(2). Neither independence of lags nor a smaller
source shape hypothesis is assumed.

## 3. Cut the exact path at a fixed coarse resolution

Use N=128, Delta=1/N, s=d-7>=7, M=m_s in [128,255],
and delta_i=2^i/H. Then delta_s=Delta. Condition on the choices
through i=s-1. The entire remaining polynomial is exactly

    prefixNumerator(M,a)(X^(2^s)),
    a=floor(j_(s-1)/2).

Its centered normalized characteristic function on scale H
is the characteristic function of the coefficients of
prefixNumerator(M,a), centered at c_M, with spacing Delta.
Denote this function by C_(M,a)(t).

On the good event l_(s-1)<=64, the cutoff a>=M-32. This event
has complement probability epsilon<=1000(10/19)^65<10^(-15),
by (MG) with r=19/10. It also implies j_0>=1, because a path
with j_0=0 has every later j_i=0 and l_(s-1)>=256.

Define the same reference fine kernel for ALL paths with row M:

    K_M(t)=cos(t Delta/2)^(2M) sinc(t Delta/2)^6,
    sinc(u)=sin(u)/u.

It is the characteristic function of 2M centered Bernoulli
bits of spacing Delta and six independent centered continuous
uniforms of width Delta. For the chosen family and q, let G(t)
be the convex mixture of K_M(t) C_(M,a)(t) with the actual
conditional cutoff weights on the good event. We never need
to approximate these weights: the finite certificate treats
ALL convex combinations of the 33 possible cutoffs.

For a valid path, q<=2 simply removes q unit bits. Its centered
characteristic function (centering at c-q/2) is denoted by phi_j,q.
Let phi_q=E[1_valid phi_j,q] over the entire family. For q=0 every
path is valid; for q=1,2 invalid means j_0=0. The good event is
valid, and discarding/re-normalizing its complement costs at
most 2epsilon in a characteristic-function comparison.

## 4. Explicit low-frequency approximation

For |t|<=T=256 put

    E(t)=min(1, min_(1<=r<=6) C_r (6/(5|t|))^r),
    (C_1,...,C_6)=(61/100,7/10,28/25,27/10,38/5,33).

The value at zero is 1. The finite exact certificate checks,
for every M=128..255 and a=M-32..M, that the zero-extended
normalized coefficient array p of prefixNumerator(M,a) obeys

    N^r sum |difference^r p| <= C_r, 1<=r<=6.

Taking its finite Fourier transform, multiplication by
(1-exp(it/N))^r corresponds to the r-th difference. Since
sin x>=x-x^3/6>=5x/6 for 0<=x<=1, this proves
|C_(M,a)(t)|<=E(t) on |t|<=T. In particular |G(t)|<=E(t).

The fine path's exact centered factors, before q removal, are

    product_(i<s) cos(t delta_i/2)^(2m_i-2l_i)
                  cos(t delta_i)^l_i.

Relative to the all-zero-lag fine path, each lag replaces two
bits of spacing delta_i by one of spacing 2 delta_i. The
difference of the two centered characteristic factors is
|cos(t delta_i)-cos(t delta_i/2)^2|=sin^2(t delta_i/2).
A telescoping product estimate (all factors have modulus <=1)
and E l_i<=3 therefore bound the weighted good-path error by

    E(t) * (t^2/4) sum_(i<s) E l_i delta_i^2
       <= E(t) t^2 Delta^2/4.

Removing q unit bits changes a valid characteristic function
by at most q t^2/(8H^2). This estimate is for the difference
of two products, not a division by a possibly zero factor.

Compare the all-zero-lag fine kernel to K_M. For 0<=x<=1,

    0<=-log cos x-x^2/2<=x^4/3,
    0<=-log sinc x<=x^2/5.

For the first inequality, tan x<=2x from sin x<=x,
cos x>=1-x^2/2>=1/2, and integrate
(tan x-x)'=tan^2 x. For the second use sinc x>=1-x^2/6
and -log(1-y)<=y/(1-y).
All factors in this comparison are positive on |t|<=T.
The two quadratic log terms differ in absolute value by at most

    (t^2/4) * |sum_(i<s) m_i delta_i^2 - M Delta^2|
      <= (t^2/4)*(Delta^2+2/H).

Indeed sum delta_i=Delta-1/H, sum delta_i^2<=Delta^2/3,
m_i=m/2^i minus a number in [0,1), and
m/H is in [M Delta,(M+1)Delta).
The fine cos log remainder has magnitude <=t^4 Delta^3/84
(using sum delta_i^3<=Delta^3/7 and m/H<2);
the coarse binomial cos remainder has magnitude <=t^4 Delta^3/12.
Both remainders are nonpositive, so their difference costs
at most the larger bound. The six sinc factors cost
3 t^2 Delta^2/10. Since exp is 1-Lipschitz on the nonpositive
reals, the same bound applies to the characteristic functions.

Combining all these explicit estimates, including epsilon,
and using q<=2, gives uniformly for every family,

    |phi_q(t)-G(t)| <= E(t) [
        (4 Delta^2/5+1/(2H)+1/(4H^2)) t^2
        + Delta^3 t^4/12 ] + 2*10^(-15).                (LF)

## 5. High-frequency and signed-error bounds

For valid paths the number of bits of spacing delta_i is
2j_i+l_(i-1), except i=0 where it is 2j_0 (minus q after
quotienting), and the final stride has l_d bits. In particular
the count at any ordinary level is >=2m_i-2l_i-q.
For T<=|t|<=4H/3 choose a dyadic stride delta_i so
2/3<=|t|delta_i<=4/3. With theta=|t|delta_i, b=cos(theta/2)
we have b>=7/9, b^(-2)<=81/49<2. From (MG),

    |phi_q(t)| <= b^(2m_i-q) (2-b^(-2))^(-3)
              <= 100 exp(-|t|/8).

For the last step use log cos x<=-x^2/2,
m_i>=m/2^i-1, (m/H)*|t|theta/4>=|t|/6,
exp(theta^2/4)<2, and (49/17)^3<24.
For 4H/3<|t|<=pi H use the unit-bit level, bound its absolute
cosine by cos(2/3), and use
exp(-4m/9)<=exp(-|t|/8). Thus the same bound holds over the
whole remaining lattice Fourier range, including q removal.

The continuous reference tail must also be paid, since a
local Fourier limit alone does not control second differences.
In the fundamental period |t|<=pi N,

    |G(t)|<=exp(-t^2/(4N))

from the binomial cos factor. For |t|>=T within this period,
t^2/(4N)>=128+(|t|-T).
For the other periods write t=u+2*pi*N*j, |u|<=pi N, j!=0.
The coarse factor is periodic in absolute value and the
binomial factor has the same absolute value. Moreover

    |sinc(t/(2N))|^6 <= |u/t|^6.

On the fundamental interval the checked sixth difference
bound, with sin x>=2x/pi for 0<=x<=pi/2, gives
|u|^6 |C_(M,a)(u)|<=33*(pi/2)^6<=2112.
Thus

    integral_(all other periods) |t|^r |G(t)| dt
       <= 3*2112*46 / 384^(6-r), r=0,1,2.

Here integral exp(-u^2/(4N)) du=2 sqrt(pi N)<46,
pi N>384, and the sum of the two-sided odd-integer inverse
powers of degree >=4 is <3 by the integral test.
This bound includes every alias, not only the first.

The invalid q paths have probability <=2^(1-m) by (L).
For k>=0 the absolute coefficient of their formal inverse
series is at most (k+1) times their mass, since q<=2.
The same bound applies to the actual central correction:
the identities for residual and secondResidual give
(1+X)^q R_q=P_m-centralCorrection, and
|centralCorrection[c]|<=4^m while
P_m(1)>=2^(2m+2 floor(m/2))>=2^(3m-1) by the full path.
Thus amplitude/P_m(1)<=2^(1-m). This correction is paid
even at triples crossing the center, not just below it.
For all triples in |k-(c-q/2)|<=3H the indices are between
0 and 2c+1, since c>=4H for these rows. Also c<=m^2:
c=sum_i m_i 2^i<=m(1+floor(log2 m))<=m^2 for m>=2.
After normalization by F(1)/2^q and multiplication by H^3,
the invalid and central-correction terms contribute at most
256 m^5 2^(-m)<10^(-12) to any of the value/first/second
difference quantities below (already true for m>=128).

## 6. Pay all three approximation errors, explicitly

Write h(k)=2^q F_q[k]/F(1), using the literal corrected
quotient when F=P_m. Set

    x=(k-(c-q/2))/H,
    b=H h(k),
    d1=H^2 (h(k+1)-h(k-1))/2,
    d2=H^3 (h(k-1)-2h(k)+h(k+1)).

Let g be the continuous density of the reference mixture G.
Its exact kernel is a six-uniform B-spline applied to
the coefficients of (1+X)^(2M) prefixNumerator(M,a),
normalized by its mass and centered at c_M+M. Fourier
inversion for the valid lattice distributions uses multipliers
1, -i H sin(t/H), 2H^2(cos(t/H)-1), with Fourier interval
[-pi H,pi H]. The reference density and derivatives use
1,-it,-t^2 on the real line. Both integrals are absolutely
convergent, as shown above. The lattice multipliers are
bounded by |t|^r, and their differences from the continuous
ones are <=|t|^(r+2)/(6H^2) for r=1,2.

For clarity, all numerical bounds on the low Fourier integrals
are certified by rational upper Riemann sums. The envelope
E(t) is nonincreasing on [0,T]. On a step of length 1/64
with endpoints a,b, integrate t^r E(t) by the upper bound
E(a)b^r/64. Rounding every summand UP on a grid of
denominator 10^12, the resulting totals are bounded by

    I_0=2, I_1=2, I_2=31/10, I_3=83/10,
    I_4=37, I_5=445, I_6=25000.

The scalar reproducer below verifies these inequalities with
rational arithmetic. With H>=2^14, the positive-half LF
integral for multiplier r is at most

    L_r = (4 Delta^2/5+1/(2H)+1/(4H^2))*I_(r+2)
          + Delta^3 I_(r+4)/12
          + 2*10^(-15)*T^(r+1)/(r+1).

Add the multiplier error I_(r+2)/(6H^2) if r>=1,
the actual high-frequency bound

    100 exp(-32) sum_(j=0..r) C(r,j) T^(r-j) j! 8^(j+1),

the reference fundamental tail

    exp(-128) sum_(j=0..r) C(r,j) T^(r-j) j!,

and the alias bound from Section 5. Divide the sum by 3
(using pi>3 and even absolute integrands; this overcounts
the already two-sided alias integral). Finally add 10^(-12)
for the invalid and correction terms. The scalar reproducer
bounds exp(-32) by the reciprocal of the first 120 terms of
exp(32), so the constants are rigorously rational. The error
bounds obtained are less than

    0.00008249, 0.00022544, 0.00131447,

respectively (rounded upward for display). In particular,
even after an additional 10^(-15) for rounding the finite
spline controls, the errors fit within

    |b-g(x)|<=1/10000,
    |d1-g'(x)|<=1/4000,
    |d2-g''(x)|<=1/750.                                 (ERR)

All bounds are explicit and apply simultaneously to the
three actual families, both corrected residuals, all m in
the theorem domain, and every permitted x.

## 7. A finite exact continuous-interval certificate, not a point scan

The reference spline is explicit. Put

    B6(y)=1/120 sum_(j=0..6) (-1)^j C(6,j)(y+3-j)_+^5.

This is the density of six independent centered uniforms
of width one, obtained by six convolutions (or by integrating
the finite difference of the degree-five truncated power).
If p is the mass-normalized coefficient array of
(1+X)^(2M) prefixNumerator(M,a), C=c_M+M, then

    g_(M,a)(x)=N sum_j p_j B6(N x-(j-C)).

On every interval x=(r+t)/N, 0<=t<=1, the spline has
degree five, and its two derivatives have degree four and
three. Elevate all of them to degree five in the Bernstein
basis. This puts the triple (g,g',g'') at EVERY point of
the interval in the convex hull of six explicit control
triples. For each component with d=r-(j-C), d=-3..2,
the degree-five control coefficients of 120 B6(t+d) are

    a_i=sum_(v=0..d+3) (-1)^v C(6,v)
                  (d+3-v)^(5-i) (d+4-v)^i, 0<=i<=5.

The differentiated and elevated controls follow by
first and second differences of these six numbers, then
the elementary degree-elevation identity. Multiply by
N^(r_order+1)/120 for derivative order r_order.
The supplied code constructs exactly these integers.
Normalized p_j are rounded DOWN to denominator 10^30;
the maximum absolute error on any control coordinate
is checked to be <10^(-15).

For each M and knot interval r=0..383, the exact finite
certificate takes ALL 33 possible cutoffs a and ALL six
control triples of each, then considers arbitrary independent
additive errors bounded by the three ERR tolerances.
Every perturbed control has positive b. Write x_i=-d1_i/b_i,
y_i=d2_i/b_i. For that M and interval, the code constructs
rational L,U,K with the following simultaneous bounds:

    L<=x_i<=U,  |x_i|<=4,  |y_i|<=16,
    x_i^2-y_i >= K,
    K-(9/4)*(U-L)^2 >= 1/100.                           (CERT)

The lower score bound and upper score bound are rounded
outward to denominator 10^5. For the curvature lower bound
use min of the squared endpoints (zero if the interval
contains zero) minus the upward-rounded second ratio.
The sign of each numerator determines the appropriate
denominator endpoint. All pass/fail comparisons are integers.

This is a certificate for the full continuous interval, not
a finite scan of k for larger m. Every reference mixture at x
is itself a convex combination of these control triples,
using the Bernstein weights and the actual (unknown but
nonnegative) cutoff weights. An actual triple within ERR
can be represented by adding its same error triple to every
control in that combination. Rounding of reference controls
was already included in the error budget in Section 6.

Executed exact output:

    RESULT [25344, 9732096, 49152]
    (962103791, 128, 0, -101, 248, 240800000)
    398195 1227114

Counts: 25,344 sixth-and-lower difference norm comparisons;
9,732,096 perturbed-control comparisons; 49,152 interval
margin comparisons. Minimum certified margin
962103791/(4*10^10)>1/100; maximum outward score magnitude
3.98195, maximum second-ratio magnitude 12.27114.
No violations. The tests cover all M and allowed a, not just
powers of two or typical paths.

## 8. Exact closing algebra on the real coefficient grid

For a convex combination of positive-middle control triples,
renormalize the weights by multiplying each weight by its
middle coefficient and dividing by the combined middle
coefficient. The two normalized derivatives are now
weighted averages of the individual normalized derivatives.
For arbitrary weights summing to one, the variance of
a score in [L,U] is at most (U-L)^2/4: multiply
(x_i-L)(U-x_i)>=0 by the weights and sum, then complete
the square at (L+U)/2.

Consequently the combined continuous-style curvature
(d1/b)^2-d2/b is at least K-(U-L)^2/4.
Both A and B scores are in the same interval (negated when
x is reflected), so their score discrepancy is <=S=U-L.

The EXACT finite-difference identities, with a=H h(k-1)
and c'=H h(k+1), are

    a/b=1-(d1/b)/H+(d2/b)/(2H^2),
    c'/b=1+(d1/b)/H+(d2/b)/(2H^2),
    H^2(1-a c'/b^2)=(d1/b)^2-d2/b-(d2/b)^2/(4H^2).

The correction is at most 64/H^2. By CERT, therefore,

    H^2(1-u_F v_F) > 2 S^2+1/200.

In particular all triples are positive: b>0,
both neighbor ratios are >=1-4/H-8/H^2>0.
This proves (C) for every family, and strict PC(p>=3200)
since (1-u_F)(v_F-1) <=16/H^2.
For the mixed-slope expression the exact signed identity is

    H^2 (u_A-u_B)(v_B-v_A)
      = (d1_A/b_A-d1_B/b_B)^2
        - (d2_A/b_A-d2_B/b_B)^2/(4H^2)
      <= S^2.

Thus (M) follows with the stated strict slack. This is the
literal mixed determinant after clearing the positive
middle coefficients; the complete actual A/B mixtures
are paid. No separate block log-concavity assumption
or induction hypothesis is used.

## 9. Lean and research status

The independent candidate module
Swarm/Contributions/BBFM7CentralSplineBudget.lean contains
lag_moment_scalar, variance_range, mixture_curvature,
finite_grid_turan, finite_grid_mixed, pc_budget and
strict_grid_budget. These isolate the elementary scalar and
weighted finite-sum closing steps. The actual path probability
argument, Fourier inequalities and finite spline certificates
are mathematical/Python evidence, NOT Lean theorems yet.

The container has no lean/lake/elan/gh and direct git
transport fails DNS; the branch and board operations use
connector equivalents rather than the required board CLI.
No protected or existing source modified. The pinned
research verification and kernel/axiom audit are required.
The previous #126 CI failed; this mathematical argument
does not depend on its unverified Lean contribution.

Next: explicitly tilt the same finite coarse profiles to
handle the outer shoulders where the untilted density becomes
too small; make #126's bulk threshold explicit so the
regions can meet; reduce the finite threshold and formalize
both analytic arguments. The root remains open. A passing
CI for scalar helpers alone would not verify the analytic
theorem or settle BBFM7.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
