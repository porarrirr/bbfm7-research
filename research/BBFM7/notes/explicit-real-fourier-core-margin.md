# Explicit noncentral positive-core margin by real-part Fourier payment

Root #1; related #35, #76, #86, #105, #126, #134, #135.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: mathematical partial proof with explicit numerical constants, independent
integer/rational checks, and elementary Lean candidates. The analytic theorem
is NOT kernel-certified; this is not the registered terminal proof.

## 1. Result

Put P_m=numB(2m), c=center(2m), H=2^floor(log2 m), and
C_m=core m in the exact positive-core identity of #86:

    P_m = zeroBlock(2m) + (1+X)^2 C_m.

For F=P_m, C_m, or (1+X)C_m, choose z=exp(-lambda), lambda>0.
Let w_i=2^i, m_i=floor(m/w_i), p_i=z^w_i/(1+z^w_i), and
let the full-path reference have mean and variance

    mu=sum_i 2m_i w_i p_i,
    V=sum_i 2m_i w_i^2 p_i(1-p_i).

Define the effective parameter N and length L by

    lambda<=1: N=m lambda, L=1/lambda;
    lambda>1:  N=m z,      L=1.

The new explicit theorem is:

    N>=2^21, mu=k an integer
    => F[k]>0 and
       1-F[k-1] F[k+1]/F[k]^2 >= 1/(2V) >= 1/(2m^2).       (1)

This applies to every carry pattern; no smaller-source PC/LC, source
mixed-slope, or reverse-variation hypothesis is used. In particular it
quantifies the noncentral core conclusion that was only existential in
#126/#135. The main novelty is to compare just the REAL Fourier
integrals for density and centered second difference. The cubic phase
error is charged quadratically, with damping retained after one or two
factors are omitted, without truncating the high strides.

The positive core also has the independent explicit cubic-edge margin

    m-1 >= 32(k+2)^3, k>=1
    => 1-C_m[k-1] C_m[k+1]/C_m[k]^2 >= 1/(2(k+2)).         (2)

Consequently for every m>=1+32(2^23+2)^3, the entire lower region
0<=k<=c-22m of the positive core has relative margin at least
1/(2m^2), and by reflection so does its upper counterpart
(with center c-1). This threshold is extremely large (about 2^74);
it is not a practical finite-row certificate. The central band of
#134 gives a complementary mathematical margin inside 3H of the core
center, but the shoulder between these regions remains open.
We do NOT claim to have closed the original conjecture.

## 2. Exact positive path law and improved lag moments

The exact path identity is obtained by iterating the verified
sourceBlock_twoLevel and prefixNumerator_eq_blocks of #105.
At each i there are choices 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2);
write l_i=m_i-j_i. The summand is

    product_i (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.

The path j_0=0 has every j_i=0 and is precisely zeroBlock(2m).
Every other path has at least two unit bits. The actual C_m is the
sum of those valid paths with two unit factors removed, by the
positive-core identity and cancellation. Likewise (1+X)C_m removes
one unit bit. In what follows q=0,1,2 is the number of removed
unit factors, and for q=1,2 the path family is restricted to j_0>=1.
There is NO signed remainder, central correction, or invalid-path error.

At the positive tilt z the path weights are proportional to

    product_i r_i^l_i,
    r_i=(1+z^(2w_i))/(1+z^w_i)^2=1-2p_i(1-p_i).

Removing q unit factors multiplies every valid path's value at z
by the same factor (1+z)^(-q), so the conditional path law is unchanged.

Conditional on earlier choices, let L_i be the minimum allowed lag
(0 at i=0; for i>=1, L_i<= (l_(i-1)+1)/2). The sum of future
completion weights is antitone in the current lag. Shifting a tail
sum by an integer s gives, also for the truncated valid family,

    Pr(l_i-L_i>=s | past) <= r_i^s.                       (3)

Writing E_i=l_i-L_i, the geometric tail sums and 0<p_i<=1/2 imply

    E[p_i E_i | past] <= p_i r_i/(1-r_i) <= 1/2,
    E[(p_i E_i)^2 | past] <= p_i^2 r_i(1+r_i)/(1-r_i)^2 <= 1.

Indeed r_i<=1-p_i and r_i<=1, and direct multiplication proves
the two scalar inequalities (first difference p_i^2(1-2p_i)).
Since p_i<=p_(i-1),

    p_i l_i <= (p_(i-1) l_(i-1))/2 + 1/4 + p_i E_i.

Induction on expectations and the L2 triangle inequality give

    E[p_i l_i] <= 3/2,   ||p_i l_i||_2 <= 5/2.            (4)

The initial case has L_0=0. These improve the moment estimates
used in #126, including in regimes where p_i is very small.

A stronger exponential moment is useful. Put Y_i=p_i E_i.
By (3), r_i<=exp(-p_i), hence Pr(Y_i>t | past)<=exp(-t)
and E[exp(aY_i)|past]<=1/(1-a) for 0<=a<1 (integrate the tail).
Iterating the last displayed lag recursion gives
p_i l_i <= 1/2+sum_(j<=i) 2^(-(i-j)) Y_j.
Use the conditional exponential moment successively, without
assuming independence. Because -log(1-u)<=2u for 0<=u<=1/2,

    E exp(p_i l_i/2) <= exp(1/4) product_(r>=0)(1-2^(-r-1))^(-1)
                      <= exp(9/4)<10,
    Pr(p_i l_i>=t) <= 10 exp(-t/2).                     (5)

The elementary constants used below follow, for example, from
27/10<e<11/4, 2/3<log 2<3/4, 3<pi<22/7.

## 3. Explicit variance and higher moment bounds

The reference variance always satisfies V<=m^2, by
2m_i w_i^2 p_i(1-p_i)<=m w_i/2 and sum_i w_i<=2m.

For lambda<=1 we claim

    N L^2/2 <= V <= 4 N L^2.                             (6)

For the upper bound use sum_(dyadic w) w exp(-w/L)<=2L:
integrate exp(-x/L) over the disjoint intervals [w/2,w].
For the lower bound let w* be the largest dyadic <=L,
u=w*/L in (1/2,1]. At w*,2w*,4w*, the floor ratio
m_i w_i/m is at least 15/16, since N>=2^21. All these
levels are present. If u>=3/4, use the first two levels:
their Bernoulli variances are at least 3/16 and 8/81, respectively
(e<3 and e^2<8). Their contribution divided by N L^2 is at least

    (15/8)((3/4)(3/16)+(3/2)(8/81)) > 1/2.

If u<3/4, use all three levels, whose variances are at least
1/5, 5/36, 1/24 (e^(3/4)<9/4, e^(3/2)<5, e^3<21).
The lower bound is (15/8)((1/2)(1/5)+5/36+2/24)>1/2.

For lambda>1, z<3/8, and the unit variance
2m z/(1+z)^2>=N. The dyadic upper sum
sum_(w>=2) w z^w <= 2 z^2/(1-2z^2)
gives V<5N. Thus

    N <= V <= 5N   (lambda>1).                         (7)

For any actual path after unit deletions, let B_r be the sum
of p times stride^r over its individual Bernoulli bits.
The bit count at a dyadic stride w is at most 4m/w (including
the final stride), because the count before deletion is
2j_i+l_(i-1)<=2m_i+m_(i-1)<=4m/w.
Consequently for r=3,4:

    lambda<=1: B_3<=9 N L^3, B_4<=18 N L^4;
    lambda>1:  B_3<=14 N,    B_4<=36 N.                 (8)

For the first pair, the sum of a nonnegative unimodal function
over a grid of spacing log 2 is bounded by its maximum plus
its integral divided by log 2. Indeed omit a maximizing sample
and use consecutive disjoint grid intervals toward that sample,
where the function is at least the smaller endpoint value.
Apply this to exp(a x-exp(x)), a=2,3, with grid x=log(w/L).
Its integral is (a-1)! and its maximum a^a exp(-a).
Using log 2>2/3 and e>8/3 bounds the two sums by
(9/4)L^2 and (9/2)L^3. For the second pair, dyadic ratios
beyond w=4 give sum w^2 z^w<=z+4z^2+18z^4
and sum w^3 z^w<=z+8z^2+80z^4, each at most
(7/2)z and 9z respectively when z<=3/8.

Let mu_j,V_j be actual conditional mean/variance after deletion.
Set B=1+log N when lambda<=2, B=1+(log N)/2 when lambda>2,
and W=L B. In all cases m exp(-lambda W)<=L.
For w<=W, (4) and the dyadic sums of w and w^2 give
the following bounds; for w>W use l_i<=m/w and
sum exp(-lambda w)<=2 exp(-lambda W),
sum w exp(-lambda w)<=4W exp(-lambda W).
These last estimates follow from the first stride in (W,2W]
and consecutive geometric ratios, since lambda W>=1+log N
in the first two regimes and is at least 2+log N in the last.

Each lag replaces two w bits by one 2w bit, so exactly

    mu-mu_j = sum_i 2 w_i l_i (p_i-p_(i+1)) + q p_0 >=0,
    |V_j-V| <= 6 sum_i w_i^2 l_i p_i + 1.

Use ||p_i l_i||_2<=5/2 for the first and E[p_i l_i]<=3/2
for the second. The low-stride mean bound is 10W and the
high-stride bound 4L, with <=1 for the deletion.
The variance bound is 12W^2+24WL+1.
Since B>=8 for N>=2^21, we obtain

    ||mu_j-mu||_2 <= 11W,
    E|V_j-V| <= 16W^2.                                  (9)

These are unconditional in the actual tilted path family.

## 4. Good-event damping that survives replacement of two factors

Let theta be the Fourier variable and s=theta sqrt(V).
We first work on |theta|<=1/(8L).
Use the following useful levels and call a path good if
l_i<=m_i/16 at every useful level:

    lambda<=1:    w_i<=6L;
    1<lambda<=2:  w_i=1,2,4;
    lambda>2:     w_i=1.

The reference variance at useful levels is at least
7V/8, 15V/16, 7V/10 in the three cases. For the first,
the tail w>6L has variance <=24 exp(-6) N L^2<=N L^2/16<=V/8:
use t exp(-t) decreasing for t>6 and the geometric ratio
of consecutive dyadic terms. For the second, the tail w>=8
has variance <=32m z^8<=32N(3/8)^7<V/16.
For the third, z<1/7 and the nonunit variance divided by
the unit variance is at most
2z(1+z)^2/(1-2z^2)<=128/329<3/7.

On a good path, at least 7/8 of the reference unit bits
at each useful level remain after up to two unit deletions:
2j_i-q*1_(i=0)>= (7/4)m_i because m_i>=16.
The useful bit variance is therefore at least 49V/64,
105V/128, 49V/80, respectively. Omitting any two individual
bits loses at most 18L^2, 8, 1/2 of the useful variance,
respectively. Using (6),(7), the remaining useful variance
is at least 3V/4, 3V/4, 3V/5. All useful phases satisfy
|w_i theta|<=1. The exact modulus inequality

    |1-p+p exp(it)| <= exp(-2p(1-p) sin^2(t/2))

and sin(t/2)>=23t/48 for 0<=t<=1 give a damping
exp(-9 v theta^2/20) per useful bit of variance v.
The same bound applies to the real part of its centered
characteristic function and to the matching Gaussian
factor exp(-v theta^2/2). Thus in ANY product formed by
replacing centered bit factors by their real parts or
matching Gaussian factors, and omitting at most two
factors, we retain damping

    exp(-s^2/3)  (lambda<=2),
    exp(-s^2/4)  (lambda>2).                            (10)

This is essential: the phase and fourth-order errors can be
integrated over a whole Gaussian envelope.

The bad probability is explicit by (5):

    lambda<=1:    P_bad<=20 exp(-N/2^17);
    1<lambda<=2:  P_bad<=30 exp(-15N/2^21);
    lambda>2:     P_bad<=10 exp(-N/64).                  (11)

In the first case useful p_i>=1/512, m_i>=15m/(16w_i),
so p_i m_i/32>=N/2^17 at the largest useful stride, and
the lower-stride lower bounds double. Sum the resulting
geometric exponential bounds. In the second, z>1/8 and
p_i>=z/1024 at w<=4; the same floor bound gives exponent
at least 15N/2^21 and there are three levels. In the last,
p_0>=z/2.

For the bad paths we do not discard damping entirely.
When lambda<=1 choose w* as in (6). Every path's local
factors at this level are 2j_i unit-w bits and l_i
double-w bits (less q if i=0). For w*theta<=1 each factor
has modulus at most exp(-(w*theta)^2/32): the unit variance
is >=3/16 and the double variance >=1/16, and use
sin(t/2)>=3t/8 and sin(t)>=5t/6 for t<=1.
There are at least m_i-2>=m/(2w*) such factors.
Since V<=4NL^2, the whole modulus is at most exp(-s^2/512).
For 1<lambda<=2, use the unit level, z>=1/8; the variances
of its unit and double bits are at least z/2 and z/16.
The corresponding exponent per bit is >= z theta^2/16.
There are >=m/2 factors, and V<=5N, so modulus <=exp(-s^2/160).
These estimates hold on *every* path, including bad ones.
The Gaussian exp(-s^2/2) is also bounded by both envelopes.
For lambda>2 simply bound the bad-path real difference by 2.

## 5. Real Lindeberg estimate: charge the cubic phase quadratically

Conditional on any path, center each Bernoulli bit at its
own mean. Denote the characteristic factor by f_b, its
variance by v_b, and its stride by w_b and success probability
by p_b. Taylor's theorem on the real line (no complex log)
gives for all real theta

    |Im f_b| <= p_b w_b^3 |theta|^3/6,
    |Re f_b - exp(-v_b theta^2/2)| <= p_b w_b^4 theta^4/6.

Indeed E|X_b|^r<=p_b w_b^r for r>=2 and E X_b=0;
the cosine error is <= E X_b^4 theta^4/24 and the
Gaussian second-order error <=v_b^2 theta^4/8.

The real part of product f_b differs from product Re f_b
only by terms having at least two imaginary factors.
Explicitly telescope product f minus product Re f one
factor at a time. Taking real parts makes the singled
out imaginary factor multiply the imaginary part of the
preceding product. Telescope that product once more.
The other factors are unchanged or replaced by real parts,
so at most two factors are omitted. Hence on good paths
(10) bounds the real error by
exp(-d s^2) (sum |Im f_b|)^2/2 (d=1/3 or 1/4).
A single telescoping gives the imaginary-part bound
exp(-d s^2) sum |Im f_b|, and the real-to-Gaussian
product error exp(-d s^2) B_4 theta^4/6.

The actual phase centered at the reference mean introduces
exp(i(theta)(mu_j-mu)). Its real error costs at most
delta^2 theta^2/2 plus |delta theta| times the imaginary
bound, delta=mu_j-mu. The Gaussian variance replacement
costs exp(-d s^2) |V_j-V| theta^2/2, by the mean value
theorem since both variances are at least the useful
good-path variance. Combining these gives exactly

    |Re(exp(i delta theta) product f_b)-exp(-s^2/2)|
    <= exp(-d s^2) [
         (|delta theta|+B_3 |theta|^3/6)^2/2
         + B_4 theta^4/6 + |V_j-V| theta^2/2 ].          (12)

This estimate differs from the earlier complex-error
local limit: there is NO O(N^-1/2) cubic-phase cost in
the real integral. No truncation of high strides is needed.

Average (12), use (8),(9), (6),(7), and
(a+b)^2<=2a^2+2b^2. The good-event contribution is bounded by

    lambda<=1:
        exp(-s^2/3) [272 B^2 s^2+12 s^4+25 s^6]/N;
    1<lambda<=2:
        exp(-s^2/3) [130 B^2 s^2+6 s^4+9 s^6]/N;
    lambda>2:
        exp(-s^2/4) [130 B^2 s^2+6 s^4+9 s^6]/N.

For example in the first case ||delta||_2/sqrt(V)<=16B/sqrt(N),
B_3/(6V^(3/2))<=5/sqrt(N), and E|V_j-V|/(2V)<=16 B^2/N.
In the other cases the corresponding constants are 11,3,8.
For the bad-event contribution multiply (11) by twice the
all-path envelopes in Section 4. All estimates are uniform
in m, the actual family, q, and the tilt in the indicated regime.

## 6. Entire high-frequency domain

For lambda<=1 and 1/(8L)<=|theta|<=1 choose the largest dyadic
w<=min(L,1/|theta|); then 1/16<=w|theta|<=1.
The same local-factor argument in Section 4 gives damping
exp(-m w theta^2/64)<=exp(-m|theta|/1024).
For 1<=|theta|<=pi use the unit bits on l_0<=m/2:
there are at least m/2 after deletion, p_0>=1/4,
and sin^2(theta/2)>=1/8. The complement is bounded
directly by (3) at the first level, <=exp(-m/8).
Thus throughout the high range

    |phi(theta)| <= 4 exp(-m |theta|/1024)
                  <= 4 exp(-sqrt(N)|s|/2048).            (13)

For lambda>1 use the unit bits on l_0<=m/2,
with variance at least z/2 and sin(theta/2)>=|theta|/pi.
The bad probability is <=exp(-N/4), again by (3).
A conservative bound throughout the high range is

    |phi(theta)| <= exp(-s^2/320)+3 exp(-N/16).          (14)

Here phi is the tilted characteristic function, whose
absolute value is unaffected by centering.

## 7. Certified numerical integrals and direct relative margin

Write h(t)=z^t F[t]/F(z) and suppose the reference mean mu=k
is integral. Put g=sqrt(pi/2)>6/5.
By lattice inversion and reflection of the real part,

    pi sqrt(V) h(k)
      = integral_0^(pi sqrt(V)) Re(phi(s/sqrt(V)) exp(-ik s/sqrt(V))) ds,

    pi V^(3/2) (2h(k)-h(k-1)-h(k+1))
      = the same integral with multiplier 2V(1-cos(s/sqrt(V))).

The target reference integrals with multipliers 1 and s^2
are both g. The actual second multiplier lies between 0
and s^2, and differs from s^2 by <=s^4/(12V). Hence the
multiplier replacement on the Gaussian costs <8/N.

For reproducible scalar arithmetic let
I_a(r)=integral_0^infinity s^r exp(-s^2/a) ds, r even.
I_a(0)=sqrt(pi a)/2 and I_a(r)=a(r-1) I_a(r-2)/2.
Use the rational upper values I_3(0)<8/5, I_4(0)<9/5,
I_512(0)<21, I_160(0)<12, I_640(0)<23 (and I_4(0)<2
when convenient). Integrate the polynomial bounds of
Section 5 over the whole positive half-line.

For the bad-event term use 40 exp(-N/2^17) I_512(r),
60 exp(-15N/2^21) I_160(r), or
20 exp(-N/64) N^((r+1)/2), respectively. The last follows
since the low-frequency range ends at
s_0=sqrt(V)/(8L)<sqrt(N).

For the high-frequency contribution with lambda<=1,
s_0>=sqrt(N)/24, split the exponential in (13) in half
and integrate the remaining exponential on the whole half-line:

    4 exp(-N/98304) r! (4096/sqrt(N))^(r+1).

For lambda>1, s_0>=sqrt(N)/8 and pi sqrt(V)<9sqrt(N).
The bound from (14) is

    exp(-N/40960) I_640(r)
      + 3 exp(-N/16) (9 sqrt(N))^(r+1).

The reference Gaussian tail beyond s_0 is at most
exp(-N/2304) I_4(r) in all regimes.
All these bounds decrease for N>=2^21; in particular
(1+log N)^2/N and (1+(log N)/2)^2/N decrease there,
by differentiation. For terms N^a exp(-b N) the derivative
is negative for N>a/b, which holds at this threshold.

At N=2^21 bound B by 1+3*21/4 or 1+3*21/8,
and exp(-x) by (10/27)^floor(x).
The exact rational script accompanying this note verifies
the total error, including the Gaussian tail and multiplier
replacement. The maximum over the three regimes is

    r=0: <0.088467 <1/10;
    r=2: <0.430565 <9/20.

Consequently b'=pi sqrt(V) h(k) is positive,
b'<=g+1/10, and d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))
>=g-9/20. Since g>6/5, d'>(4/7)b'. Thus

    2h(k)-h(k-1)-h(k+1) >= (4/(7V)) h(k).

All h are nonnegative (positive core, NOT a signed quotient).
By AM-GM,

    h(k-1)h(k+1) <= ((h(k-1)+h(k+1))/2)^2
      <= (1-2/(7V))^2 h(k)^2 <= (1-1/(2V)) h(k)^2,

where the last inequality holds for V>=2, as here.
The exponential tilt cancels exactly in this ratio. This
proves (1), not merely the existence of an unknown N.

## 8. Positive-core cubic-edge margin

Set M=m-1, K=k+2, t=K^2/M, and use the exact positive
unrolling

    C_m = sum_(j=1..m) tailFactor(m,j)(1+X)^(2j-2) numB(j)(X^2).

For each j the even-variable factor has coefficients
between 0 and b(j)(2m)^l at degree l, and constant b(j).
Indeed each literal partition term of numB(j) is a
product of at most 2j elementary dyadic binomial factors,
and tailFactor after removing the even dilation contributes
m-j geometric uniform factors. Each factor is 0/1 with
constant one, so at degree l there are at most (2m)^l
weak-composition choices (histograms of words of length l).
Use s=j-1 and the monotone weights w(s)=b(s+1).
With the leading and scaled binomial moments L_r,S_r
from the verified #105 BBFM7LeadingMomentBound and
BBFM7CubicEdgeTransfer modules (parameter M, weight w),
the exact coefficient comparison is

    S_r<=L_r<=C_m[r]<=sum_l (2m)^l L_(r-2l).

For r<=k+1, the generic leadingMoment_upper gives
(1-t/2)L_r<=S_r, and the generic moment_drop_bound gives
S_(r-2l)<=S_r (K/M)^(2l). (The factor 2 from its binomial
moment is canceled by the powers of two in scaledMoment.)
Therefore after multiplying by 1-t/2 and summing the
geometric bound with ratio y=2m K^2/M^2<=4t,

    (1-5t) C_m[r] <= (1-t/2)(1-4t) C_m[r] <= S_r.

All hypotheses of those moment lemmas hold when M>=32K^3;
in particular 2r<=M and t<=1/(32K). The verified
scaledMoment_margin gives
S_(k-1) S_(k+1)<=(1-1/K) S_k^2 and S_k>0.
Finally

    (1-5t)^2(1-1/(2K))
      >= 1-10t-1/(2K) >= 1-1/K.

Combining gives (2). This is an all-index positive-core
edge result, not the fixed-k existential argument of #135.

## 9. Explicit geometric coverage and exact disputed witness

For m>=4*2^21, choose lambda in
[2^21/m, log(m/2^21)]. At every such tilt N>=2^21.
The reference mean decreases continuously and strictly
from c to 0, with derivative -V. At the upper endpoint
mu<=2m z/(1-z)<4*2^21=2^23.
At the lower endpoint the deficit from the center is
sum_i m_i w_i tanh(2^21 w_i/(2m)).
For the strides w_i<=m/2^21 use tanh x<=x and sum w_i
<=2m/2^21: total deficit <=m.
There are at most 21 higher strides (dyadic powers in
(m/2^21,m]), each contributes <=m. Thus deficit <=22m.
Every integer 2^23<=k<=c-22m is an eligible reference mean.
For m>=1+32(2^23+2)^3 the entire remaining low-index
region is covered by (2); the endpoint k=0 is trivial.
Both margins are >=1/(2m^2). The core symmetry follows
from its actual path products, all centered at c-1.
This gives an explicit noncentral core margin.
It also gives ordinary source LC on the explicit Fourier
region by (1) for P_m; the existing cubic source edge
covers the remaining small indices for the same m threshold.

Do not conclude that the shoulder is closed. In the
central strip the #134 candidate gives a mathematical
margin inside 3H, and the verified #86 reduction would
absorb a global margin 1/(200m^2) for sufficiently large
m (the arbitrary-degree partition-count theorem with
degree 3 suffices once m>=52,428,800). Our region and
#134 still leave a nonempty shoulder 3H<|k-(c-1)|<22m+1,
as well as uncertified finite rows and formalization.

Separately, independently reproduced the purported
mixed-slope counterexample (m,k)=(2458,14). The exact
protected recurrence truncated at degree 15 gives the
same two triples as #135 (see reproducer):
for the precise literal #105 left and right determinants
L,R, 0<18L<R<19L. Thus L/R~0.05508345, not >1.
This corrects the reported witness; it is not a proof
that the universal slope inequality holds. In any case
the present route does not require that condition.

## 10. Evidence and verification status

Executed independent exact checks:
- 4,776 actual conditional excess moment checks (both
  first and second moments);
- 520 tilted family/level lag checks (source and positive
  core; first and second moments);
- 5,376 actual core edge-margin comparisons in the
  theorem domain, through m=4096;
- all rational scalar Fourier error inequalities in Section 7;
- the disputed literal determinant at (2458,14).

The finite diagnostics are not used as an all-index proof.
The new Lean file BBFM7RealFourierMargin.lean contains
candidate scalar lag, centered-gap, integral-ratio and edge
budget lemmas. The path-law, analytic estimates, and
source-level theorem are not Lean-formalized. The environment
has no lean/lake/elan/gh and direct git DNS fails; GitHub
connector equivalents were used for board and commits.
No protected sources changed. The pinned
python3 scripts/check_research.py --base origin/main
is required before merging. Root #1 stays open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
