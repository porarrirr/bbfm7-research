# Explicit dyadic saddle bounds and the literal reverse-variation prefix

Root #1; related #35, #76, #86, #105, #126, #131, #133–#136.
Independent mathematical partial proof candidate. This note does NOT assert
a kernel-verified analytic theorem or a terminal proof. All constants below
are deliberately conservative. In particular the finite closure threshold
is far beyond feasible enumeration. The remaining shoulder is not closed.

## 1. Quantified results

Write P_m=numB(2m), c=center(2m), W=P_m(1), H=2^floor(log2 m).
Use the literal A,B of VariationAndSlopeObstructions, and the positive core
of #86, namely (P_m-zeroBlock(2m))/(1+X)^2.

The first new estimate uses an unchanged reserve of actual independent
Bernoulli bits when comparing products. This retains Gaussian decay in
the quantitative Lindeberg error, rather than an undamped local CLT.

For a reference full-path saddle z=exp(-lambda), lambda>0, define
N=m lambda for lambda<=1, N=m z for lambda>=1. At an integral reference
mean k and N>=2^80, P_m, core, A_m, B_m have positive middle coefficient,
and their normalized Turan margin is >=3/(4V), where V is the reference
variance. They satisfy strict PC at p>=3m. The actual unweighted mixed
slope determinant (with the literal #76 indexing) is also strict in
this region. No previous-source PC, reverse variation or new hypothesis.

Distinct second result, on the actual reverse gap: for
N0=2^96, K=4N0, D=98, L=K+2 and m>=2^(12000 L^2), at EVERY
0<=k<=c-D*m the literal corrected gap

    C=(1+X)*residual(2m), g=polyGap(4m+2,C)

is positive and its zero-padded backward second difference is positive.
In particular the accumulated negative second variation is exactly zero,
and the original VariationBudget(4m+2,C,k) holds on that entire prefix.
This is not merely a local quotient-PC implication. The threshold can
be reduced dramatically with sharper edge estimates; no feasible finite
certificate for it is claimed.

Section 8 gives an explicit upper bound on accumulated negative variation
on the entire lower half (including the correction at the center).
Section 9 states precisely the additional central payoff available if
the separate, not yet formalized spline estimates of #134/#136 hold.
The central shoulders between their radius and D*m remain open.

## 2. Exact paths and lag estimates

Use the sourceBlock_twoLevel and prefixNumerator_eq_blocks identities
of #105. Put w_i=2^i, m_i=floor(m/w_i), i=0..d=floor(log2 m).
By iterating the two-level identity (the exact path expansion also in
#126), P_m is the sum of

    F_j(X)=prod_i (1+X^(w_i))^(2j_i) (1+X^(2w_i))^(m_i-j_i),

over 0<=j_0<=m and 0<=j_i<=floor(j_(i-1)/2). A selects j_0<m,
B selects j_0=m. The unique path j_0=0 has all j_i=0 and is exactly
zeroBlock(2m). Thus the positive core is precisely the sum of all
j_0>=1 paths after removal of two unit bits. This uses no signed
inverse series. The degree of every original path is 2c.

Let l_i=m_i-j_i, p_i=z^w_i/(1+z^w_i),
r_i=(1+z^(2w_i))/(1+z^w_i)^2=1-2p_i(1-p_i)<=exp(-p_i).
Within each of these actual path families the weights at z are
proportional to prod_i r_i^l_i; the core's factor (1+z)^(-2)
is common to all its paths. Later completion weights decrease with
the current lag because the allowed next cutoff decreases. Consequently
the conditional excess E_i=l_i-L_i, where L_i is the minimum allowed
lag, satisfies Pr(E_i>=s | past)<=r_i^s by shifting the positive
weighted tail down by s. At the initial step L_0 is 0 (P, core),
1 (A), or l_0 is fixed at 0 (B). Restricting the upper end of the
initial lag range for core does not change this tail argument.
For i>0, L_i<=(l_(i-1)+1)/2.

For Y_i=p_i E_i, the conditional tail is <=exp(-t) at Y_i>t,
so E Y_i<=1 and E exp(Y_i/2)<=2 (integrating the tail).
Since p_i<=p_(i-1)<=1/2, the lag recursion gives

    p_i l_i <= 1 + sum_(a<=i) 2^(-(i-a)) Y_a.

The sum of the geometric weights is <2. Jensen with half these
weights and remaining weight at zero yields

    E[p_i l_i]<=3,
    E exp(p_i l_i/4)<=2 exp(1/4)<3,
    Pr(p_i l_i>=t)<=3 exp(-t/4).                         (L)

These estimates hold uniformly for P, core, A, B; no independence
between lags is required.

## 3. Reference variance and damped quantitative Fourier comparison

Let T=prod_i(1+X^(w_i))^(2m_i) be the full path. Its tilted
independent Bernoulli sum has mean mu and variance V:

    mu=sum 2m_i w_i p_i,
    V=sum 2m_i w_i^2 p_i(1-p_i).

For lambda<=1 choose w*=largest dyadic <=1/lambda, a source stride
because N>=2. Then w*>=1/(2lambda), m_i*>=3m/(4w*) for N>=4,
and p_i* in [1/4,1/2]. For lambda>=1 take w*=1. For N>=16,

    m/(8lambda) <= V <= 2m/lambda       (lambda<=1),
    3N/4 <= V <= 6N                    (lambda>=1).    (V)

For the first upper bound use the disjoint intervals [w/2,w] and
the decreasing function f(t)=exp(-lambda t)/(1+exp(-lambda t))^2:
sum_w w f(w)<=2 int_0^infty f(t)dt=1/lambda.
For lambda>=1, z<=3/8, unit bits give the lower bound, while
V<=2m sum_(w>=1 integer) w z^w<=2m z/(1-z)^2<=6N.
Also V<=m^2 by p_i(1-p_i)<=1/4, sum_i w_i<2m.
The exact dyadic variance identity

    x/(1-x)^2 - 4x^2/(1-x^2)^2 = x/(1+x)^2

telescopes to V<=2m z/(1-z)^2. These are simultaneous bounds
on the SAME reference variance.

For a selected positive family F, let h(j)=z^j F[j]/F(z)
and phi(theta)=sum h(j)exp(i*j*theta).
The core F is the actual nonnegative quotient, not the uncorrected
formal inverse. Conditional on a path, phi is an independent-bit
product. Removing q=2 unit bits for core (q=0 otherwise) preserves
the exact tilt law above. At each stride a lag replaces two bits
of weight w_i and probability p_i by one bit of weight 2w_i
and probability p_(i+1). The absolute difference of the two
characteristic factors is <=4 p_i w_i |theta|, by subtracting 1
and using |exp(it)-1|<=|t|. Product telescoping is valid as every
factor has modulus <=1. Removing two bits costs <=2|theta|.

Put R=2 log(N)/lambda in the first regime, R=1+2 log(N)/lambda
in the second. At w<=R, (L) gives sum w E[p_i l_i]<=6R.
At w>R, l_i<=m/w_i gives sum w E[p_i l_i]<=2m exp(-lambda R)
<=R (sum the doubling exponential tail). By (V),
R/sqrt(V)<=6 log(N)/sqrt(N) in both regimes. The total undamped
expected replacement error is <=180 log(N)|s|/sqrt(N),
where s=theta sqrt(V), including q removal.

Here is the crucial damping improvement. On the good event
l_i*<=m_i*/2, at least m_i*-2>=3m_i*/4 of the ORIGINAL reference
bits at w* are retained in every path, including q removal.
Designate that many common bits in the reference and path
products, and telescope the changes in the other factors only.
There is no independence assumption about the choice of paths:
the common factor is the same deterministic characteristic
factor to this fixed power for every good path. Its modulus is

    <= exp(-2*(m_i*-2)*p_i*(1-p_i*) sin^2(w* theta/2)).

In this expression p_i* denotes the probability at i*, so the
product p_i*(1-p_i*) means p_(i*) times (1-p_(i*)).
For lambda<=1, |theta|<=1/w*, sin(|theta|w*/2)>=|theta|w*/3.
For lambda>=1, |theta|<=pi and sin(|theta|/2)>=|theta|/4,
p_0(1-p_0)>=z/3. The reserve exponent is >=s^2/256 by (V).
For example in the first regime it is >=m_i* w*^2 theta^2/32
>=3m theta^2/(256lambda)>=3s^2/512.
By (L), bad probability <=3 exp(-N/64) in both regimes.
Thus the damped lag-replacement error is bounded by

    180 log(N)|s| exp(-s^2/256)/sqrt(N) + 6 exp(-N/64).

For the reference-to-Gaussian comparison, center each bit and
replace it by the characteristic function of a centered normal
with the SAME variance. For a centered Bernoulli bit of weight
w and probability p<=1/2 the third absolute moment is <=p w^3.
Taylor's formula and 0<=exp(-x)-(1-x)<=x^(3/2) for x>=0 show
that the one-bit comparison costs <=p w^3 |theta|^3.
The sum of these third-moment budgets is <=128 V^(3/2)/sqrt(N):
for lambda<=1 it is <=(16/3)m/lambda^2 (integrate 2t exp(-lambda t)
over [w/2,w]); for lambda>=1 it is <=24N (use the integer
geometric power sum of w^2 z^w). Apply (V).

In EVERY term of this product telescope at least 2m_i*-1>=
3m_i*/2 bits at w* remain, some already Gaussian. The Gaussian
factor's modulus is bounded by the same Bernoulli exponential
bound because 2 sin^2(x/2)<=x^2/2. The preceding reserve proof
therefore gives exponent >=s^2/128 for this comparison.
At mu=k integral, the resulting explicit bound on the centered
actual characteristic function psi(s)=exp(-ik theta)phi(theta) is

    |psi(s)-exp(-s^2/2)|
      <= [180 log(N)|s| exp(-s^2/256)
          +128|s|^3 exp(-s^2/128)]/sqrt(N)
          +6 exp(-N/64).                               (E)

It holds on |theta|<=1/w* in the first regime and on the entire
lattice Fourier interval in the second. This is an actual damped
product estimate; it does not infer a quantitative cutoff from
qualitative convergence alone.

Outer range in the first regime: if 1/w*<=|theta|<=1 choose
the smallest dyadic w with w|theta|>=1, so w<=w* and
w|theta|<=2. If 1<=|theta|<=pi take w=1. At either selected
level p_i>=1/4, m_i>=m/(2w); the good-event factor has
at least 3m_i/4 bits even after q removal. Since the sine
magnitude is >=1/4, (L) gives

    |phi(theta)|<=4 exp(-m|theta|/1024)
                <=4 exp(-sqrt(N)|s|/2048).              (T)

The dividing point satisfies sqrt(N)/4<=sqrt(V)/w*<=
4 sqrt(N). The low-frequency range in either regime has
|s|<=12 sqrt(N). These estimates include every lattice frequency,
not just a neighborhood of zero. Extend psi by zero off its
lattice interval. Outside the low-frequency region use (T)
(where applicable) and the Gaussian tail.

## 4. Explicit local curvature and mixed slopes

The half-line integrals of the first two terms of (E), weighted
by s^r for even r=2a, are bounded exactly by

    [180 log(N) a! 256^(a+1)/2
      +128 (a+1)! 128^(a+2)/2] / sqrt(N).

Since log(N)/sqrt(N) decreases for N>=16 and log(2)<1,
for N>=2^80 these are <1/1000 at r=0,2.
For N>=2^96 they are <1/500 also at r=4.
Odd r are bounded by the corresponding neighboring even sums.
The additive bad term integrates to <=6 exp(-N/64)
(12 sqrt(N))^(r+1)/(r+1) for r<=4, less than 2^(-100)
at these thresholds; for example use exp(-x)<=8!/x^8.
All outer tails are <2^(-100): their lower limit is at least
sqrt(N)/4>=256 and their exponential rate in (T) is >=1;
integrate s^r exp(-s) explicitly, using exp(-256)<2^-256.
The same bound applies to the Gaussian tail. The actual absolute
half-line weighted error is therefore <1/500 at r=0,2 for
N>=2^80 and <1/250 at r=1. At N>=2^96 it is <1/250
for even r<=4 and <1/125 for odd r<=3.

Let a0=1/sqrt(2*pi), so 1/3<a0<1/2. Lattice inversion
at k=mu, with multipliers 1, sqrt(V)(exp(+-is/sqrt(V))-1),
and 2V(1-cos(s/sqrt(V))), yields

    |sqrt(V) h(k)-a0| < 1/100,
    V |h(k+-1)-h(k)| < 1/100,
    |V^(3/2)(2h(k)-h(k-1)-h(k+1))-a0| < 1/100.         (F)

For the first difference subtract the odd Gaussian integral;
the multiplier error is <=s^2/(2sqrt(V)). For the second
the error is <=s^4/(12V). The weighted Gaussian half-line
integrals through order 4 are <=4. The bounds above, pi>3
and V>=N/8 pay all these errors with the stated slack.

Put t=(2h(k)-h(k-1)-h(k+1))/h(k). From (F),
9/10<=Vt<=2. The exact identity

    1-h(k-1)h(k+1)/h(k)^2
      = t-t^2/4+(h(k-1)-h(k+1))^2/(4h(k)^2)

gives delta>=3/(4V) as V>=10. Neighbor ratios in the tilted
law differ from one by <1/(25 sqrt(V)) because sqrt(V) h(k)>1/4;
all three coefficients are positive. Exponential detilting
preserves the Turan ratio. The original lower/upper ratios
u,v are z times and 1/z times these tilted ratios respectively.

The bound (1-z)sqrt(V)>=sqrt(N)/8 follows from (V):
1-exp(-lambda)>=lambda/2 for lambda<=1 and >=1/2 otherwise.
Hence

    (1-u)(v-1) <= (1-z)^2/z * (1+32/sqrt(N))^2
                < (9/8)*(1-z)^2/z
                <= 3m*delta

by the exact telescoping variance bound. This proves strict
PC at p>=3m with slack, not merely a small error. Since V<=m^2,
the positive core has the literal relative Margin factor 2m^2
at these indices (in the notation of #86).

For the actual A,B q=0, both ratio pairs are compared to the
same reference z and V by (F). Thus
|u_A-u_B|<=2z/(25sqrt(V)) and
|v_B-v_A|<=2/(25z sqrt(V)).
Their doubled product is <=8/(625V)<3/(4V)<=delta_B.
This proves the exact mixed slope inequality IN THIS DOMAIN;
no statement about all k or a globally false sufficient condition
is needed.

Coverage: mu(lambda) is continuous strictly decreasing from c to 0,
derivative -V. For any N0 which is a power of two and m>=4N0,
restrict lambda to [N0/m, log(m/N0)]. Both regimes then have N>=N0.
At the upper endpoint mu<=2m z/(1-z)<4N0. At the lower endpoint
the deficit c-mu=sum_i m_i w_i tanh(lambda w_i/2) is <=
m(1+log2 N0): below 1/lambda sum w<=2/lambda; above it
there are exactly log2 N0 dyadic levels. Every integer
4N0<=k<=c-(2+log2 N0)m is therefore covered. For direct
curvature take N0=2^80; for the variation proof below take 2^96.

## 5. Explicit convexity of the literal reverse gap

Use p=4m+2 and C=(1+X)*residual(2m). At the saddle and bounded
neighboring indices below c, C[j]=P_m[j] exactly. Define b_j=
h(k+j)/h(k), h from P_m, and t=1/sqrt(V) (new t notation).
By (E), (T) with N>=2^96, inversion for each backward difference
of order r<=4 gives

    |Delta^r b_j| <= 8 t^r, r=1,2,3,4.

Indeed the multiplier is bounded by |s|^r; the absolute Gaussian
half-line integrals through r=4 are <4, the error is <1/125,
and the denominator sqrt(V)h(k)>1/4. This bound is uniform in
the shifted index. For -3<=j<=1 it implies |b_j-1|<=32t,
in particular 0.99<=b_j<=1.01.

Put G_j=z^(k+j) g_(k+j)/(P_m(z) h(k)). By the exact rational
gap formula in #131/#133 (or by clearing the two envelope
denominators directly),

    G_j = z b_j D_j / ((b_j+z b_(j-1))(z b_j+b_(j+1)))
        - (1/(4m)) [
          z b_(j-1)b_j (b_j-z b_(j-1))^2/(b_j+z b_(j-1))^3
          + b_j b_(j+1) (z b_j-b_(j+1))^2/(z b_j+b_(j+1))^3 ],

where D_j=b_j^2-b_(j-1)b_(j+1).

First pay the positive gap itself, not just the error. At j=0,
D_0>=3/(4V); denominators are between .99(1+z) and 1.01(1+z).
Since t/(1-z)<=8/sqrt(N), the two squared linear factors
have absolute values <=1.01(1-z) before squaring.
The first term is >=(3/4)/(1.01)^2 * z/((1+z)^2 V).
The correction is <=(1.01/.99)^3*(1-z)^2/(4m(1+z)^2)
<= (11/20) z/((1+z)^2 V) by the variance telescope.
Their difference is >=(1/8)z/((1+z)^2 V)>=z/(32V).

Next bound both discrete derivatives of G with explicit constants.
For a sequence with |Delta^r f|<=A (R t)^r, r=0,1,2,
call (A,R) its bounds on the needed index window. Products have
bounds (A B,R+S), by the exact backward product identities

    Delta(fg)_j = Delta f_j g_j + f_(j-1) Delta g_j,
    Delta^2(fg)_j = Delta^2 f_j g_j
        +2 Delta f_(j-1) Delta g_j + f_(j-2) Delta^2 g_j.

The same rules with r=0,1 are used on smaller subwindows.
D_j=b_j(2b_j-b_(j-1)-b_(j+1))
    +(b_j-b_(j-1))(b_(j+1)-b_j);
so |Delta^r D|<=512 t^(r+2) for r<=2 by the r<=4
bounds on b (each product costs at most 2^r times its
two individual bounds 8*8). The denominators d,e>=1/2
have |Delta^r d|,|Delta^r e|<=16 t^r for r=1,2.
Using Delta(1/d)_j=-(Delta d)_j/(d_j d_(j-1)) and one
more product rule gives reciprocal bounds 2,64t,4160t^2.
The two linear factors have |Delta^r L|<=16(1-z)t^r
for r<=2, because L=(1-z)b_j+z Delta b_j or
L'=-(1-z)b_j-Delta b_(j+1), and t<=1-z.
Consequently use rate 128 for each of b, D, reciprocals
and linear factors, with amplitudes 2,512t^2,2,
and 16(1-z), respectively.

The harmonic product has amplitude 4096 z t^2 and rate 512.
The sum of the correction products has amplitude
8192 z t^2 and rate 896: each has seven factors and
amplitude 8192(1-z)^2 before multiplying by 1/(4m) and
the weights z,1; use (1-z)^2/(4m)<=z t^2/2.
Thus

    |Delta G_0| <= 2^24 z t^3,
    |Delta^2 G_0| <= 2^34 z t^4.

The de-tilted backward second difference has the sign of

    G_0 - 2z G_-1 + z^2 G_-2
     = (1-z)^2 G_0 + 2z(1-z) Delta G_0 + z^2 Delta^2 G_0.

The absolute ratios of the last two terms to the positive
first term are <=2^33/sqrt(N) and <=2^45/N, respectively.
Their sum is <1 for N>=2^96. This proves literal
Delta_back^2 g(k)>0, and g(k)>0, at every such saddle.
Every estimate preserves the factor z even when z is arbitrarily
small. The window [-3,1] is below c by the coverage bound.

## 6. Uniform explicit payment of the fixed-index prefix

The cutoff K=4*2^96 is finite in the coefficient index, not in
the row. A qualitative fixed-index limit alone would leave
an unspecified cutoff. Here is an explicit (very poor) bound.

Let n=2m, d_n=floor(log2 n), b(n)=P_m[0].
In the uniform binary-partition law let a_1 be the count of ones.
For each d=2^i>1, fix all counts except 1 and d. Their combined
weight s is fixed and the d-count is uniform from 0 to floor(s/d).
Hence E[a_1-d*a_d | fixed counts] < d. Summing over d gives
E a_1/n<=3/(1+d_n).

The literal partition summand has n-a_1 unit bits and <=2n bits
in total. At index j>=1, the all-unit contribution is
choose(n-a_1,j). Any contribution using a nonunit bit uses at
most j-1 bits, so their total count is <=j(2n)^(j-1).
The falling factorial product, with negative factors truncated
to zero, gives the exact bounds

    1-j*E a_1/n-j^2/(2n)
      <= t_j := P_m[j]/(b(n)*n^j/j!)
      <= 1+j*j!*2^(j-1)/n.

At j=0, t_0=1. Set L=K+2, epsilon=1/(1000 L).
For n>=2^(12000 L^2) these bounds give |t_j-1|<=epsilon
for every j<=K+1. The lower error terms are each <=epsilon/4;
the upper bound follows from L!<=L^L<=2^(L^2) and
n>=1000 L^2 L! 2^L. All these coefficients are below c.
For j<=K use u=P[j-1]/P[j] (u=0 at zero), v=P[j+1]/P[j].
The ratios satisfy u=(j/n)(1+err), v=(n/(j+1))(1+err),
with |err|<=3epsilon. Thus
.99/(j+1)<=1-u*v<=1.01/(j+1),
u<=2L/n and 1/v<=2L/n. In particular

    9/(10n) <= (1-u*v)/((1+u)(1+v)) <= 11/(10n).

For x>=0, x(1-x)^2/(1+x)^3<=min(x,1). The normalized
gap correction is at most (1+2L/n)/(2n) and nonnegative.
Therefore, for all j<=K,

    P_m[j]/(3n) <= g_j <= 2 P_m[j]/n.

For j>=1 the ratio g_(j-1)/g_j<=6u<=12L/n<1/2.
With zero padding this proves Delta_back^2 g_j>0 also
for j=0,1 and every fixed prefix j<=K. No induction PC is used.

## 7. Original VariationBudget on the entire noncentral prefix

Combine sections 5 and 6 with N0=2^96, D=98, K=4N0.
At m>=2^(12000 L^2), for every integer 0<=k<=c-D*m,
all preceding second differences of g are nonnegative and
g_k>0. Thus its total absolute second variation up to k
is exactly Delta_back g_k by telescoping with zero padding.
Equivalently its accumulated negative second variation is zero.
The literal inequality

    variation g k <= 2*g k + diff g k

follows. This is the exact VariationBudget of main's
BBFM7ReverseBernoulli, at p=4m+2 (equivalently substitute
m-1 for the previous row in #76). This result covers every
index in an unbounded lower prefix with an explicit threshold,
not an assertion about a finite sample.

## 8. Explicit total negative-variation bound on the lower half

An independent explicit central density lower bound and global
difference estimates suffice for an upper bound on the actual
remaining variation. Set Cstar=2^(8(D+4)), nu=2^(-2*Cstar*(D+4)-2),
eta=nu/2, A0=2^48 and B0=16 A0^2/eta^3.
Assume m>=max(2^(12000 L^2),2*Cstar,2/nu).

At lambda=Cstar/m, at least log2 Cstar high dyadic levels
have lambda w>=1, and each contributes >=m/6 to c-mu
(m_i w>=m/2, tanh(1/2)>1/3). Thus mu<=c-(D+4)m.
Take integer k0=c-D*m-4. It lies in the covered saddle
domain: c>=m(d+1)/2, so k0>=K under the row threshold.
Its saddle has lambda<=Cstar/m by monotonicity of mu.
By (F), sqrt(V)h(k0)>1/4 and V<=m^2. Symmetry and Jensen
give P(z)/W>=z^c, hence

    P[k0]/W >= exp(-Cstar*(D+4))/(4m) >= nu/m.

The verified source shape (unimodality) gives the same bound
up to c. The central correction's absolute amplitude is
|P(-1)|; only the all-zero top path survives at -1, and its
uniform mass fraction <=2^-m by the conditional tail at z=1.
Thus C[j]/W>=eta/m on k0<=j<=c, since 2^m>=m^2
and m>=2/nu.

At z=1, the same path tail (L) proves on the whole lattice
interval |phi(theta)|<=4 exp(-m|theta|/256).
For |theta|>=2/m select the smallest dyadic w with w|theta|>=1
(or w=1 above |theta|=1), which exists and has w<=4/|theta|.
On l_i<=m_i/2 at least m_i bits remain; p_i=1/2 and
sine magnitude>=1/4. Good and bad exponents are at least
m/(64w) and m/(32w) respectively. Below 2/m the stated
bound exceeds 1. Inversion using |exp(it)-1|<=|t| gives
|Delta^r P_j|/W<=4*r!*256^(r+1)/m^(r+1), r<=4, at
every index with zero extension. The central correction costs
at most 2^r*2^-m, so for C the bound A0/m^(r+1) holds
for all r<=4. (At m>=128, 2^r 2^-m<=1/m^(r+1).)

For j in the remaining lower strip put b_j=m C[j]/W,
h=1/m. Then b>=eta and |Delta^r b|<=A0 h^r for
r<=4 on the required window. Use the rational expression of
section 5 with z=1; now G=m*g/W. Denominators d,e>=eta
and derivative bounds 2A0 h^r; reciprocal bounds up to order
2 are <=B0 h^r by the same two product identities
(1/eta, 2A0/eta^2, 2A0/eta^2+8A0^2/eta^3).
D has bounds B0 h^(r+2), and L,L' have B0 h^(r+1).
The four-factor harmonic product therefore has second difference
<=16 B0^4 h^4; the two seven-factor correction products
cost <=98 B0^7 h^4 even discarding 1/(4m). Summing yields
|Delta^2 g_j|/W<=128 B0^7/m^5. All needed indices lie
in [k0,c], including those touching the signed correction.
Only D*m indices can contribute after section 7. Therefore

    negVariation(g,k) <= 128 D B0^7 W/m^4, 0<=k<c.     (NV)

This is an unconditional explicit bound at the mathematical
level, but by itself not the literal variation budget on the
remaining central strip. It requires a positive pointwise gap.

## 9. Central payment and the precise remaining frontier

The proposed analytic and finite spline certificates #134 and
#136 give delta_P>1/(200H^2) on the central radius 4H
(the union of their intervals), if their proofs are correct.
They are NOT kernel-verified source-level estimates. As a
separate conditional corollary of those mathematical results
and (NV), the literal variation budget holds on that band with
explicit threshold as follows.

For c-4H<=k<c, C differs from P in the triple only at k=c-1.
At m>=1000/nu, its effect on the neighbor ratio is <=
(m/nu)2^-m<=1/(1000m^2), since 2^m>=m^5 for m>=128.
For m>=10000 A0^2/eta^2, both ratios for C differ from 1
by <=A0/(eta m), and those for P are <=2 by the derivative
and lower bounds (P>=C-2^-m W, or directly P>=nu W/m).
Hence delta_C>=1/(400m^2). The harmonic normalized gap is
>=1/(3600m^2); the correction is <=A0^2/(2eta^2 m^3).
Thus g_k>=eta W/(7200m^3). At m>=7200*128*D*B0^7/eta,
(NV) is <=g_k. The identity
variation(g,k)=Delta g(k)+2 negVariation(g,k) proves the
literal VariationBudget in that band, conditional on the
not-yet-formalized spline estimates just cited.
The new saddle/variation-prefix proof of sections 2–7
does not depend on #134 or #136.

Remaining: the unbounded shoulder c-D*m<k<c-4H;
mass-weighted/full-core curvature rather than merely unweighted
slope proximity; major sharpening of the explicit thresholds
before feasible finite closure; formalization of the analytic
bounds and finite certificates. Even for the partial quantified
results here, the huge row thresholds make direct exhaustive
checking of the omitted finite rows infeasible. No completion
percentage or terminal theorem is claimed.

## 10. Reproducibility and verification status

The exact scalar-budget diagnostic in the companion note was
executed independently. Its finite checks do not test the
astronomical row domain. The new Lean module contains only
the discrete jet product and saddle-to-Turan algebra candidates,
not the path probability law, Fourier estimates or variation
theorems. Local lean/lake/elan/gh absent; git DNS fails.
GitHub connector was used in place of board CLI, branch and
push. No protected paths or existing Lean modules changed.
Pinned verification (python3 scripts/check_research.py --base
origin/main), independent review, source-level formalization,
and eventual endpoint audit remain mandatory. Keep root #1
and variation issue #76 open.

A separate exact recurrence diagnostic also confirms #135's
correction to #86's reported mixed-slope obstruction:
at literal m=2458,k=14, 0<18L<R<19L for the formula in main
VariationAndSlopeObstructions (L/R about .05508345), not >1.
This is not a proof of global mixed-slope and does not enter
any of the above arguments.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
