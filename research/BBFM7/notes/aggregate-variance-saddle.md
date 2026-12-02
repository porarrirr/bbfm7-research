# Aggregate retained variance reduces the direct positive-core saddle cutoff

Root #1; related #35, #76, #86, #105, #126, #134, #135, #136, #138, #139, #140.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Mathematical partial proof candidate with executed exact rational arithmetic,
not a terminal or Lean-verified analytic result.

## 1. Result and comparison with concurrent work

Write P_m=numB(2m), c=center(2m), H=2^floor(log2 m), and C_m=core m
in the exact positive-core identity P_m=zeroBlock(2m)+(1+X)^2 C_m
of #86. Let F=P_m, C_m, or (1+X)C_m. For z=exp(-lambda), lambda>0,
use the full-path reference mean mu and variance V as in #126/#139.
Set (N,L)=(m*lambda,1/lambda) if lambda<=1, and (m*z,1) otherwise.

For every integral reference saddle k=mu,

    N>=2^16  =>  F[k]>0,
                 1-F[k-1] F[k+1]/F[k]^2 >= 1/(16V) >= 1/(16m^2).   (T)

This is a positive relative margin in the ACTUAL positive core or
source, without previous-source PC, mixed-slope or reverse variation.
The stronger margin 1/(2V) at N>=2^21 in the concurrent #139 is
not superseded there. The new content is reducing the effective
threshold by a factor of 32 compared with #139 (and by 2^64 compared
with #138's direct curvature cutoff). The corresponding upper end
of the lower-half bulk moves from c-22m to c-17m. Neither a global
mixed-slope inequality nor the strong PC/negative-variation thresholds
of #138 are proved here.

The main improvements over the real-part Lindeberg estimate in #139
are a sharper second moment of the conditional geometric lag, the
exponentially improving inter-level lag moment at large strides, and
a reserve made from the AGGREGATE surviving reference variance. The
two imaginary factors are paid jointly, retaining the cross term
rather than doubling both square terms. For high frequencies use
the exact local unit-pair/double-bit groups in every path, even when
the lag is large. These estimates do not rely on finite sampling of
large m.

Combining the mathematical cubic edge from #139 with (T) gives
Margin(16m^2) throughout the noncentral lower region 0<=k<=c-17m
and its reflected counterpart for C_m when

    m >= 1+32*(2^18+2)^3.

This is still enormous, and the central-scale shoulder between the
radius 4H from #134/#136 and this bulk boundary remains. The existing
Lean positive-core terminal reduction is only invoked as a possible
route, not as an assertion that its global hypothesis is satisfied.

## 2. Exact positive path law and sharper large-stride lag moments

The source identity is the iterated actual two-level identity of
verified #105 (sourceBlock_twoLevel and prefixNumerator_eq_blocks).
Put w_i=2^i, m_i=floor(m/w_i), j_(i+1)<=floor(j_i/2),
0<=j_i<=m_i, and l_i=m_i-j_i. Each path contributes

    prod_i (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.

All have degree 2c. The unique j_0=0 path is zeroBlock(2m).
All remaining paths contain at least two unit factors. By the exact
core identity, summing them after removal of two or one unit factors
gives C_m or (1+X)C_m respectively. Write q=0,1,2 for the number
removed; for q>0 restrict to j_0>=1. This has no signed errors.

At z>0, p_i=z^w_i/(1+z^w_i), Q_i=p_i(1-p_i),
r_i=(1+z^(2w_i))/(1+z^w_i)^2=1-2Q_i.
Within each of the three families the positive path weight is
proportional to prod_i r_i^l_i; removing q factors multiplies
all selected paths by the same (1+z)^(-q).
Conditional on the earlier choices, minimum lag L_i is zero at
the first level and at later levels is <=(l_(i-1)+1)/2.
Completion weights are antitone in l_i, since raising l_i can
only remove valid later paths. Therefore the conditional excess
e_i=l_i-L_i has Pr(e_i>=s | past)<=r_i^s for every integer s>=0.
This proof holds also when the top upper limit is truncated at m-1.

Geometric tail sums give, for every 0<p<=1/2 and r=1-2p(1-p),

    E(p*e | past) <= p*r/(1-r) <= 1/2,
    E((p*e)^2 | past) <= p^2*r*(1+r)/(1-r)^2 <= 3/4.       (G)

The latter strengthens #139's constant 1. The scalar inequality
r(1+r)<=3(1-p)^2 follows from the exact factorization

    3(1-p)^2-r(1+r)
      =(1-2p)(1+2p-3p^2+2p^3)>=0.

The second factor is nonnegative because p(2-3p)>=0.
The first-moment inequality follows from the identity (1-r)/2-p*r=p^2*(1-2p)>=0.
The recurrence and p_i<=p_(i-1) give

    E p_i l_i<=3/2,
    ||p_i l_i||_2 <=9/4,                                    (M)

by induction: sqrt(3/4)<=7/8, and
(9/4)/2+1/4+7/8=9/4. At level zero the norm is <=7/8.

The critical sharper estimate is for i>=1. With x=z^(w_i/2),

    p_i/p_(i-1)=x(1+x)/(1+x^2) <= (5/4)x,

since 5x^2-4x+1=(2x-1)^2+x^2. Applying Minkowski to
p_i l_i <= (p_i/p_(i-1))*p_(i-1)l_(i-1)/2+p_i/2+p_i e_i
now yields

    ||p_i l_i||_2 <= 7/8 + (45/32) exp(-lambda*w_i/2)
                            + (1/2) exp(-lambda*w_i).      (S)

Thus the expensive large strides have a norm near 7/8,
not the uniform 9/4. This matters even when lambda tends to 0
and the number of available scales tends to infinity.

For the aggregate bad-event estimate also use the stronger
conditional exponential moment: r_i<=exp(-p_i) gives
E exp(a*p_i e_i | past)<=1/(1-a) for 0<=a<1.
Iterate the recurrence
p_i l_i <=1/2+sum_(j<=i) 2^(-(i-j))*p_j e_j.
Taking conditional expectations successively (not assuming
independence) and using -log(1-u)<=2u for u<=1/2 gives

    E exp(p_i l_i/2)
      <= exp(1/4)*prod_(t>=0)(1-2^(-t-1))^(-1)
      <= exp(9/4)<10.                                      (E)

The moment computations below are unconditional in the actual
tilted path family.

## 3. Reference and conditional moments

The reference full path uses 2m_i bits at w_i, so
mu=sum 2m_i w_i p_i and V=sum 2m_i w_i^2 Q_i.
For N>=2^16,

    N L^2/2 <= V <= 2 N L^2  (lambda<=1),
    N <= V <=5N             (lambda>1),      V<=m^2.       (V)

Here is a proof of the simultaneous bounds. When lambda<=1,
Q(t)=exp(-t)/(1+exp(-t))^2 decreases in t>=0, and
sum_(dyadic w) w Q(lambda w)<=2 integral_0^infty Q(lambda t)dt
=1/lambda, using the disjoint intervals [w/2,w]. This gives
the upper bound. For the lower bound let w* be largest dyadic
<=L and u=w*/L in (1/2,1]. At w*,2w*,4w* the floor ratio
m_i w_i/m is >=15/16 (all levels exist since N>=2^16).
If u>=3/4, the two first levels alone give V/(N L^2)>=
(15/8)((3/4)(3/16)+(3/2)(8/81))>1/2, since Q(u)>=3/16,
Q(2u)>=8/81. If u<3/4, use all three levels with
Q(u)>=1/5, Q(2u)>=5/36, Q(4u)>=1/24; the bound is
(15/8)((1/2)(1/5)+5/36+2/24)>1/2.
These elementary estimates follow from e<11/4, e^2<8,
e^(3/4)<9/4, e^(3/2)<5, e^3<21 and monotonicity of Q.
When lambda>1, z<3/8, the unit variance >=N; using
sum_(w>=2 dyadic) w z^w <= 2z^2/(1-2z^2) gives V<5N.
Finally Q_i<=1/4 and sum_(w<=m dyadic) w<2m imply V<=m^2.

Write mu_j,V_j for each actual conditional independent-bit
mean and variance after the q deletions. The exact path
replacement (two stride-w bits -> one stride-2w bit) yields

    0<=mu-mu_j=sum 2 w_i l_i(p_i-p_(i+1))+q p_0,
    |V_j-V|<=4 sum w_i^2 p_i l_i +1/2.                    (P)

For the variance use Q_(i+1)<=Q_i and
|4Q_(i+1)-2Q_i|<=4Q_i<=4p_i. This improves the factor 6
in the prior bound.

Put B=1+log N, W=L B, A=(7/2)B+73/4.
We have m exp(-lambda W)<=L (also when lambda>1:
m*z=N and lambda>1). Above W, l_i<=m/w_i and
sum exp(-lambda w_i)<=2 exp(-lambda W),
sum w_i exp(-lambda w_i)<=4W exp(-lambda W).
The first such stride lies in (W,2W] and the subsequent
terms decrease with ratios <=exp(-lambda W) or 2exp(-lambda W).
Below W, sum w_i<=2W and sum w_i^2<=4W^2/3.
Also sum_(dyadic w) w exp(-a*w)<=2/a by disjoint intervals.
Use (S) (with the sharper zero-level estimate there) in (P):
the L2 mean deficit from w<=W is at most

    (7/4)*sum w + (45/16)*sum w exp(-lambda*w/2)
                    +sum w exp(-lambda*w)
      <= (7/2) W+ (53/4)L.

Above W its deterministic bound is 4L, and q*p_0<=1<=L.
Thus ||mu_j-mu||_2<=A L. Use (M) in the variance bound
to get E|V_j-V|<=8W^2+16WL+1/2<=11W^2 since B>=8.
In normalized units, by (V),

    ||mu_j-mu||_2/sqrt(V) <= (10/7) A/sqrt(N),
    E|V_j-V|/(2V) <= 11 B^2/N.                           (D)

For each actual path let B_r be the sum over its bits of
p times stride^r. The bit count at a stride w is <=4m/w,
also at the final stride (include the previous-level lag).
For lambda<=1 the dyadic sum of w^a exp(-lambda w) is
bounded by L^a (a^a exp(-a)+(a-1)!/log 2): for the
unimodal function exp(a x-exp x), omit a maximizing sample
on the grid of spacing log 2 and integrate over disjoint
intervals from each other sample toward the maximizing
one (the function is >= the smaller endpoint on each).
Using e>27/10 and log 2>2/3 for a=2,3 gives bounds
33L^2/16 and 35L^3/8, respectively. Thus B_3<=33NL^3/4,
B_4<=35NL^4/2. When lambda>1, the dyadic ratios beyond
w=4 give sum w^2 z^w<=z+4z^2+18z^4<7z/2 and
sum w^3 z^w<=z+8z^2+80z^4<9z for z<=3/8.
Hence B_3<=14N, B_4<=36N in this regime. In both regimes,

    B_3/(6V^(3/2)) <= 4/sqrt(N),
    B_4/(6V^2) <=12/N.                                   (J)

These deterministic moment bounds do not truncate any high stride.

## 4. A shared variance reserve for every product telescope

Set W0=8L, S=sum_(w_i<=W0) w_i^2<=4W0^2/3, and V0 the
part of reference V from these strides. Then V0>=49V/50.
For lambda<=1 the tail divided by 2mL is bounded by
8exp(-8)/(1-2exp(-8))<1/300 (first u=w/L>8, u exp(-u)
decreases and subsequent ratios <=2exp(-8)).
By (V), the relative tail <=4/300<1/50.
For lambda>1 the omitted strides start at 16 and the relative
tail is <=32 z^15/(1-2z^16)<1/50 for z<=3/8.

The aggregate lost variance proxy is

    R=2 sum_(w_i<=W0) w_i^2 p_i l_i.

It dominates the actual variance of the removed original
unit bits in those levels. Jensen with weights w_i^2/S
and (E) gives E exp(R/(4S))<=10. Hence for good paths
defined by R<=V/8,

    Pr(bad) <=10 exp(-V/(32S))
             <=10 exp(-3N/16384).                         (A)

This is one aggregate event, not a union over fine levels.
On good paths the remaining reference unit bits at strides
<=W0 have variance >=V0-V/8-1/2, including the actual
q deletions. Omitting ANY two more individual bits loses
at most 32L^2. By (V) and N>=2^16 the variance still
remaining is >=5V/6 (since V>=N L^2/2, L>=1).
For |theta|<=1/W0 every reserve bit has phase |w theta|<=1.
Its characteristic modulus is <=exp(-2Q sin^2(w theta/2));
sin(t/2)>=23t/48 gives an exponent >=(9/20) Q t^2.
The same bound holds when the centered factor is replaced
by its real part, or by its Gaussian exp(-Q t^2/2).
Consequently in all products of these factors with at most
two omissions we preserve the deterministic damping

    exp(-3 s^2/8), s=theta sqrt(V),                        (RES)

because (9/20)*(5/6)=3/8. No independence of the lag
coordinates is needed.

## 5. Improved all-path high-frequency bound

When lambda<=1 use w* as in (V). At that level each of
the m_i groups is either a pair of stride-w* bits or one
stride-2w* bit. For |t|=|theta|w*<=1 the pair has modulus
<=exp(-t^2/8) since Q_i>=3/16 and sin(t/2)>=23t/48.
The double bit also has modulus <=exp(-t^2/8), since
Q_(i+1)>=1/10 (argument <=2) and sin t>=5t/6 on [0,1].
Even after q unit deletions, at least m_i-1 groups remain.
With m_i-1>=15m/(16w*), w*>=L/2, V<=2mL, this gives,
ON EVERY PATH (also bad),

    |phi_j(theta)| <= exp(-s^2/40),  |theta|<=1/w*.       (F1)

For 1/w*<=|theta|<=1 choose largest dyadic w<=1/|theta|.
It is <=w*, and w|theta| in (1/2,1]. The same group proof
gives <=exp(-15m|theta|/256)<=exp(-m|theta|/32).
For 1<=|theta|<=pi use the first-level unit bits on
l_0<=m/2. At least 3m/4 unit bits remain after deletion,
Q_0>=3/16, sin^2(theta/2)>=1/16. The complement has
probability <=exp(-m/8) by the exact top tail. Since pi<4,
the averaged bound is <=2 exp(-m|theta|/256).
Combining both cases,

    |phi(theta)| <=2 exp(-sqrt(N)|s|/512),
                        |theta|>=1/w*.                   (F2)

The dividing point satisfies sqrt(V)/w*>=sqrt(N/2).

For lambda>1 use the unit bits throughout the full lattice
interval [-pi,pi] on l_0<=m/2: Q_0>=z/2,
sin(theta/2)>=|theta|/pi, pi^2<10, and at least 3m/4
unit bits survive. As V<=5N, this yields the per-path
bound exp(-s^2/80) there, while Pr(l_0>m/2)<=exp(-N/4)
since p_0>=z/2. Thus

    |phi(theta)| <= exp(-s^2/80)+exp(-N/4).                (F3)

On the low-frequency zone |theta|<=1/(8L), equations
(F1),(F3) control the bad-event contribution to the real
Gaussian comparison by
20 exp(-3N/16384) exp(-s^2/80), plus 2exp(-N/4) in
the lambda>1 case. In particular we do NOT integrate an
undamped bad mass over a zone of length proportional to m.

## 6. Real-part Lindeberg comparison without truncation

We reproduce the real-part mechanism used independently in
#139, with the improved aggregate reserve (RES) and moments.
Center every conditional Bernoulli bit b at its own mean,
with characteristic factor f_b, variance v_b, probability p_b
and stride w_b. Real Taylor inequalities give for any theta

    |Im f_b| <= p_b w_b^3 |theta|^3/6,
    |Re f_b-exp(-v_b theta^2/2)| <=p_b w_b^4 theta^4/6.

Indeed centered absolute moments of order >=2 are <=p_b w_b^r;
use the sine third-order and cosine fourth-order remainders
and exp(-x)-(1-x)<=x^2/2 for x>=0.

On a good path, telescope product f_b against product Re f_b.
Taking real parts, the chosen imaginary factor must multiply
an imaginary part of the preceding product. Telescope that
product once more. Every other factor is unchanged or a real
part; at most two factors are omitted. Thus by (RES) the
real difference is bounded by exp(-3s^2/8)*(sum |Im f_b|)^2/2.
A single telescope gives the imaginary bound
exp(-3s^2/8)*sum |Im f_b|. Replacing real factors by their
matching Gaussians costs exp(-3s^2/8)*B_4 theta^4/6.
Set delta=mu_j-mu; the phase exp(i delta theta) costs at
most exp(-3s^2/8)*(delta^2 theta^2/2+
 |delta theta|*B_3 |theta|^3/6). Finally the conditional
Gaussian variance may be replaced by V with cost
exp(-3s^2/8)*|V_j-V|theta^2/2, because both variances
are at least 5V/6 on good paths.

Consequently for the centered characteristic function of
the actual family psi(s), at |theta|<=1/(8L) the good-event
contribution to |Re psi(s)-exp(-s^2/2)| is bounded by

    exp(-3s^2/8) / N *
       [(A^2+11 B^2) s^2 + ((40/7)A+12) s^4 + 8 s^6].   (ERR)

Use (D),(J) and expand the square of
|delta theta|+B_3|theta|^3/6. For the pure phase square retain the exact
bound ||delta||_2^2/V<=2*A^2/N from (V), not the rational rounding
10/7 used for its square root. The cross term is bounded
by the L2 norm of delta times the deterministic B_3
bound. Do not use (a+b)^2<=2a^2+2b^2, which would
double the phase budget. This comparison uses all strides
and therefore has no truncation phase or discarded-bit error.

## 7. Explicit integration and positive relative margin

Let g=sqrt(pi/2)>6/5 and h(j)=z^j F[j]/F(z).
At integral reference mu=k, lattice Fourier inversion gives

    b'=pi sqrt(V) h(k) = integral_0^(pi sqrt(V)) Re psi(s) ds,
    d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))
       = integral_0^(pi sqrt(V)) Re psi(s) 2V(1-cos(s/sqrt(V))) ds.

The target Gaussian integrals with weights 1,s^2 both equal g.
The latter discrete multiplier is between 0 and s^2, with
error <=s^4/(12V); its Gaussian integral error is <=1/N
by V>=N/2 and g<2.

Use I(r)=integral_0^infty s^r exp(-3s^2/8) ds for even r,
I(0)<29/20 (pi<22/7), I(r)=(4/3)(r-1) I(r-2).
Integrate (ERR) on the whole half-line. The bad term
is bounded by 20 exp(-3N/16384) J(r), where
J(0)<8, J(2)<320 are the integrals for exp(-s^2/80).
The start s0=sqrt(V)/(8L) of the remaining frequency range
is at least sqrt(N/2)/8 for lambda<=1 and sqrt(N)/8
otherwise, hence respectively >=22 and >=32 at N>=2^16.
For r=0,2 the high-frequency integral, up to the dividing
point in (F1) or over all of (F3), is bounded by the
maximum of

    exp(-12) integral_0^infinity (22+t)^r exp(-t) dt,
    exp(-12) integral_0^infinity (32+t)^r exp(-4t/5) dt.

This uses s^2/40>=12+(s-22) for s>=22, and
s^2/80>=12+(4/5)(s-32) for s>=32.
The remaining tail in (F2) starts at s>=sqrt(N/2)>180
and has rate sqrt(N)/512>=1/2, so it costs at most
2 exp(-90) integral_0^infinity (180+t)^r exp(-t/2) dt.
The Gaussian tail beyond s0 is bounded by
exp(-242) integral_0^infinity (22+t)^r exp(-22t) dt.
The rare-unit event in lambda>1 contributes at most
3 exp(-N/4)(8 sqrt(N))^(r+1) over the full lattice interval
(pi sqrt(V)<8sqrt(N)). The bounds are uniform for every
N>=2^16: the polynomial-over-N expressions in (ERR)
decrease as functions of N, since A and B are positive
affine functions of log N with log N>2; the exponential
terms and N^a exp(-N/4) decrease there as well.

The rational scalar script in the companion note verifies
all these budgets with N0=2^16, log 2<7/10,
exp(-j)<(10/27)^j, and exact exponential polynomial integrals.
Executed upper bounds (decimal displays rounded upwards):

    |b'-g| < 0.207772 < 1/4,
    |d'-g| < 1.025602 < 21/20.

In particular b'>0. Since g>6/5, d'>=b'/10 and d'<=3b':
indeed g-21/20>(g+1/4)/10 and
g+21/20<3(g-1/4). Thus for
t=(2h(k)-h(k-1)-h(k+1))/h(k) we have
1/(10V)<=t<=3/V<=1.
All coefficients of F are nonnegative by the positive path
construction. AM-GM gives

    1-h(k-1)h(k+1)/h(k)^2 >= t-t^2/4
                                 >= 3/(40V)>=1/(16V).

The tilt cancels in the Turan ratio. This is precisely (T)
for all actual paths including all binary carry patterns.

## 8. Coverage and limitations

For m>=4N0 restrict lambda to [N0/m, log(m/N0)], N0=2^16.
The effective N is >=N0 on this interval. The reference mean
is continuous strictly decreasing from c to 0 (derivative -V).
At the large-tilt endpoint it is <=2m*z/(1-z)<4N0=2^18.
At the small-tilt endpoint, the reference deficit from c is
sum_i m_i w_i tanh(lambda*w_i/2). The strides w<=m/N0
contribute at most m because tanh x<=x and sum w<=2m/N0;
there are at most 16 remaining strides, each contributing
at most m. Hence all integer indices 2^18<=k<=c-17m
have an admissible saddle and the new core margin.

The independent cubic edge result in #139 would cover the
remaining k<=2^18 when m>=1+32(2^18+2)^3, still infeasible
for exhaustive finite closure. With that mathematical result,
and core symmetry about c-1, the noncentral region has
relative margin 1/(16m^2). The central certificate of
#134/#136 can also be applied to positive core by restricting
j_0>=1 (all conditional tail and mixture estimates remain
valid, no invalid series), conditional on those analytic
proofs passing independent review. This leaves the shoulder
between radius 4H and the new c-17m boundary, plus finite
rows and actual Lean formalization. Neither a strong PC
parameter nor a bound on the literal reverse variation
is implied by this weaker direct relative margin alone.
This deliberate direct-core route targets the verified
terminal reduction of #86 instead of solving every sufficient
condition in the older route.

The local exact reproducer also checks 3,000 scalar moment
inequalities and 6,270 actual tilted source/core lag-moment
inequalities on diverse finite dyadic rows. These diagnostics
are not used to infer the infinite-parameter theorem.

Lean candidate BBFM7AggregateVarianceSaddle.lean records
the new sharp scalar moment, dyadic inter-level ratio,
aggregate reserve budget and the final scalar integral
payment. The path law, probability estimates and analytic
comparison have not been Lean-formalized. Local lean/lake/gh
are absent; direct git DNS failed. Board/branch operations
use the connector instead of the prescribed CLI. No protected
or existing source files modified. Run
python3 scripts/check_research.py --base origin/main
on the pinned toolchain and independently review the analytic
proof; a green scalar CI does not verify (T). Keep #1/#35/#76
open. See aggregate-variance-saddle-reproducer.md for the
executed exact arithmetic.
