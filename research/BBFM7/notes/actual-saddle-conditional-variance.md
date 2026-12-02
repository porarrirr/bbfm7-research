# Actual-saddle conditional lag variance and the small-tilt bridge at 320

Root #1; related #86, #105, #126, #139, #140, #141, #147, #149, #151.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: mathematical partial proof candidate with exact rational interval
certificates. No analytic source-level Lean proof or terminal theorem is
claimed. This contribution is independent of the curvature claims of the
other analytic PRs; their results are used only for the final region union.

## 1. Results

Put P_m=numB(2m), C_m=core m in the literal positive decomposition of #86,
and F=P_m, (1+X)C_m or C_m, respectively q=0,1,2. Let z=exp(-lambda),
w_i=2^i, m_i=floor(m/w_i), p_i=z^w_i/(1+z^w_i), v_i=p_i(1-p_i).
The reference full-path mean and variance are

    mu=sum_i 2m_i w_i p_i,  V=sum_i 2m_i w_i^2 v_i.

In contrast to previous reference or shifted-reference saddles, our saddle
is the ACTUAL tilted mean k=mu_F(z)=z F'(z)/F(z), when it is integral.

The first certificate, using a single real Gaussian comparison, proves

    1-F[k-1]F[k+1]/F[k]^2 >= 1/(16 V) >= 1/(16 m^2)

in any of the following regimes:

    0<lambda<=1/16, N=m lambda>=1024;
    0<lambda<=1,    N=m lambda>=4096;
    lambda>1,       N=m z>=1536.

The thresholds are unbounded above. 3456 exact rational cells cover these
regimes, including the infinitely many fine-level classes and every dyadic
carry. This is an independent actual-saddle result, not a claim to dominate
the stronger large-tilt row thresholds of #147/#148/#151.

The second and more important certificate compares to the mixture of the
ACTUAL conditional Gaussians. It proves

    0<lambda<=1/1024, 320<=N=m lambda<=512, k=mu_F(z) integral
       => F[k]>0 and
          1-F[k-1]F[k+1]/F[k]^2 >= 1/(64 V) >= 1/(64 m^2).    (T)

All 5888 continuous parameter cells passed. This overlaps the shifted
saddle of #149, and moves its mathematical outer boundary from c-19m/2
to c-37m/4 for m>=2^19, using the other paper-level outer results.
No smaller-source LC/PC, mixed-slope or reverse-variation premise is used.

## 2. Exact path law and conditional VARIANCE

Iterate the verified sourceBlock_twoLevel and prefix sum of #105. The
literal paths are 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2), with l_i=m_i-j_i.
The polynomial of a path is

    prod_i (1+X^w_i)^(2m_i-2l_i) (1+X^(2w_i))^l_i.

The unique j_0=0 path is the all-ones summand. For q>0 restrict to j_0>=1
and remove q unit bits. This gives the two literal positive quotients.
The tilt has weights proportional to prod_i r_i^l_i,
r_i=1-2p_i(1-p_i). Removing unit bits multiplies every valid path value
by the same (1+z)^(-q).

Given the past, the smallest allowable lag L_i is
ceil((l_(i-1)-bit_(i-1))/2), where bit_(i-1)=m_(i-1)-2m_i is 0 or 1;
L_0=0. Put E_i=l_i-L_i. The nonnegative future-completion weights C(l)
are antitone in l: increasing l only removes future admissible paths.
The conditional excess has weights r_i^e C(L_i+e) up to an integer cap.
Shifting the numerator tail by t, without changing its denominator, gives
the stronger conditional tail RATIO

    Pr(E_i>=s+t | past) <= r_i^t Pr(E_i>=s | past), s,t>=0.   (R)

This remains true with the top cap l_0<=m-1 in the positive quotients.

For any such excess E with mean a, tail summation gives a<=r/(1-r) and

    E[E^2] = a+2 sum_(s,t>=1) Pr(E>=s+t)
             <= (1+2r/(1-r))*a.

Writing A=r/(1-r), the difference between A(1+A) and the resulting
variance upper bound is (A-a)(1+A-a)>=0. Hence

    Var(E | past) <= r/(1-r)^2.                             (G)

For a normalized excess p_i E_i, its conditional mean is in [0,g_i],
its conditional standard deviation is <=h_i, with

    g_i=r_i/(2(1-p_i)),  h_i=sqrt(r_i)/(2(1-p_i)),
    g_i<=1/2, h_i^2<=1/2.

Set A_i=E[p_i l_i], S_i=sd(p_i l_i). At the first level A_0<=g_0 and
S_0<=h_0. The mean recursion and the law of total variance give

    A_i <= g_i+p_i/2+(p_i/(2p_(i-1))) A_(i-1),
    S_i^2 <= h_i^2+
       ((p_i/(2p_(i-1))) S_(i-1)+p_i/4+g_i/2)^2.          (S)

Indeed L_i-l_(i-1)/2 lies in a fixed interval of length 1/2, so its
standard deviation is <=1/4. The conditional mean of the normalized
excess lies in an interval of length g_i. Apply the triangle inequality
for standard deviation to these two terms and the previous lag.
This argument does not assume independence of lags. It proves uniformly

    A_i<=3/2, S_i<=5/4,

since p_i<=p_(i-1) and p_i<=1/2. The previous second-moment bound
||p_i l_i||_2<=5/2 is not needed for the centered phase.

For deterministic row caps, 0<=p_i l_i<=p_i m_i gives also

    A_i<=p_i m_i,
    S_i<=p_i m_i/2,
    S_i^2<=p_i m_i A_i.                                    (C)

These are important at high strides; replacing every stride by a
single logarithmic cutoff wastes the rapidly vanishing p_i there.

The conditional mean after q deletions is exactly

    mu_J = mu - sum_i 2w_i(p_i-p_(i+1)) l_i - q p_0.

At k=E mu_J=mu_F, the phase delta=mu_J-k has mean zero and

    ||delta||_2 <= sum_i 2w_i(1-p_(i+1)/p_i) S_i.           (M)

In particular the possibly large mean of the lag sum is absent.
The conditional variance satisfies exactly

    V_J = V + sum_i 2 w_i^2(2 v_(i+1)-v_i) l_i-q v_0.

These are statements about the actual source/core, not surrogate
distributions.

## 3. Uniform interval budgets

For lambda<=1 put L=1/lambda, N=m lambda, x_i=w_i/L.
For lambda>1 put L=1, N=m z, x_i=w_i.
In both cases let v_l<=V/(N L^2)<=v_u. In the low case, with N>=N0,
m_i<=N/x_i, and if N is also <=U use that upper cap in (S).
The code sums the bounds

    A_i/N <= min(A_i/N0,p_i/x_i),
    S_i/sqrt(N) <= min(S_i/sqrt(N0),
                       sqrt(S_i p_i/(2 x_i)),sqrt(A_i p_i/x_i)).

On finite cells N<=U, also use p_i sqrt(U)/(2 x_i). For the high case
replace p_i/x_i by p_i/(z x_i), evaluated as z^(w_i-1)/(1+z^w_i)/x_i,
which is nonsingular at z=0. The intermediate quantities A_i,S_i in
the code are outward upper bounds. These min bounds follow from (C)
and the product of the two bounds S_i and p_i m_i/2.

For the low case, let u=w*/L in (1/2,1] with w* the largest dyadic
<=L. If lambda=u/2^h, use levels x=u 2^j, j>=-h. Partition u into
closed rational intervals. Treat h=0,...,9 separately, and all h>=10
together with the global (A,S) bounds at j=-10. Keep j<=6. At all
checked N every kept level up to j=6 exists, since x<=64<N.
The lower reference variance uses the floor ratio 1-x/N0; the upper
one ignores floors. For high lambda use w=1,2,4,...,64, z in [0,3/8],
and lower floor ratio 1-z w/N0. All kept levels again exist.

Define the normalized bounds

    A >= ||delta||_2/sqrt(V),
    W >= E|V_J-V|/V,
    B >= sum_bits E|centered_bit|^3/(6 V^(3/2)),
    C >= sum_bits stride^4*p/(6 V^2).

For the real single-Gaussian certificate, use (M), and sum
2 x^2 |2v(2x)/p(x)-v(x)/p(x)| A_i/N for the variance discrepancy,
then divide by v_l and pay the two unit deletions (at most lambda^2/N
before dividing by v_l). The bit moment sums are bounded by
sum x^2 max(2p(x),8p(2x)) and
sum x^3 max(2p(x),16p(2x)), normalized by the appropriate N and v_l.
For high lambda divide the terms by z using the nonsingular expressions.
The exact ratio 2v(2x)/p(x)-v(x)/p(x) is
2y(1+y)/(1+y^2)^2-(1-p), y=exp(-x). Thus no vanishing p is divided out.

For omitted fine levels j<-J (J=10), sum x^r <=2^(-J r)/(2^r-1).
Use 1-p(2x)/p(x)<=x, following from the logarithmic derivative of p.
Their variance upper bound is 2^(-J-1), phase numerator <=
(5/2)/sqrt(N0)*sum x^2, variance-discrepancy numerator <=9/N0*sum x^2,
and bit moment numerators <=4 sum x^2 and 8 sum x^3. For j>=7,
x>=64. Since p<=exp(-x), the high phase numerator tail is at most
4 sqrt(96) exp(-32), using the cap sqrt((3/2)p/x); all other omitted
sums are bounded by 12*64^3 exp(-64). In the high-tilt regime use
z^(w-1)<=(3/8)^(w-1) for w>=128. These bounds are within the explicit
1e-10 phase and 1e-16 other paddings, using e>8/3. The same bounds
also cover the smaller bit moment and positive variance discrepancy
budgets used below.

## 4. Deterministic Fourier damping

Write s=theta sqrt(V), beta=|theta| L. For any path, a level at x has
m_i groups, each two bits of width w_i or one bit of width 2w_i.
The conditional bit modulus is <=exp(-2v sin^2(w theta/2)).
Replacing a bit by its real part or its matching centered Gaussian
preserves that modulus upper bound. For beta<=T, retain any levels
with x*T<=2. A group pays exponent at least beta^2 x^2 times

    min(v(x)(1-(T*x)^2/24)^2,
        2v(2x)(1-(T*x)^2/6)^2).

This follows from sin t>=t(1-t^2/6) on [0,2].
After floors and division by V/(N L^2), subtract at most o/(2N)
from the group sum for o omitted bits. Indeed each omitted bit's
potential exponent bound is <=beta^2 x^2 v(x)/2<=beta^2/2.
This also holds for the high-tilt dyadic strides w with z<=3/8, since
w^2 z^w<=1 for w=1,2 and the subsequent dyadic ratios <=4 z^w<1.

For the real single-Gaussian small-tilt certificate, use T=1/4,1/2,1
with j<=2,1,0 respectively and o=4 (q deletions and at most two
telescope omissions). The resulting damping exponents are d,d_1,d_2,
giving exp(-d s^2) etc. The deterministic conditional Gaussian
variance is also at least 2d V, as is V itself. No exceptional path
needs to be excluded in this case.

For beta>=1 and |theta|<=1, choose the largest dyadic w<=1/|theta|.
Then x<=1 and 1/2<w|theta|<=1. Each unit or double bit at this level
has modulus <=exp(-(w theta)^2/16), using v(x)>=3/16,
v(2x)>=8/81 and sin bounds. At least m_i-2>=m/(2w) such factors
remain. Thus the modulus is <=exp(-m|theta|/64).
For 1<=|theta|<=pi, the event l_0<=m/2 retains >=m-2 unit bits;
their modulus is <=exp(-m/16). Its complement has probability
<=exp(-m/8) by (R) and p_0>=1/4. Hence throughout the outer range
the unconditional bound is 2 exp(-sqrt(N)|s|/(64 sqrt(v_u))).
This treats the entire lattice Fourier interval.

For high tilt take the good event l_0<=m/16. Its bad probability
is <=exp(-N/16) by (R), r_0<=exp(-2v_0), v_0>=z/(11/8)^2.
The unit level pays 15/16 of its full unit-group damping before
deletions. Add the group damping at w=2,4 for beta<=1/4, with four
omissions paid. In the higher-frequency interval beta>=1/4, at least
(7/4)m unit bits remain on the good event; sin(theta/2)>=theta/pi,
v_0>=64z/121, so the modulus is <=exp(-N theta^2/6).
All bad contributions in an integral of order r=0,2 are bounded
by 2 exp(-N/16) (6 sqrt(N))^(r+1)/(r+1), since v_u<=3.
This expression decreases above the checked high threshold.

## 5. The single real Gaussian estimate (three unbounded regimes)

For a centered Bernoulli bit f, elementary Taylor bounds give
|Im f|<=p w^3 |theta|^3/6 and
|Re f-exp(-v w^2 theta^2/2)|<=p w^4 theta^4/6.
Telescope the product against the product of real parts. The real
part of the difference has a further imaginary factor from the
preceding product; telescope again. At most two factors are omitted,
so all remaining factors have the common envelope from Section 4.
The imaginary part costs one sum of imaginary factors, the real
Gaussian replacement costs the sum of fourth-order errors.
The exact conditional phase exp(i delta theta) then costs a
phase-square term and a cross term with the imaginary bound.
Comparing conditional Gaussian variance to V by the mean value
theorem yields, after expectation over the actual paths,

    |Re psi(s)-exp(-s^2/2)| <= exp(-d s^2) [
       (A^2+W) s^2/2+(A B+C) s^4+B^2 s^6/2 ]              (E)

on beta<=1/4 (and on the high good event, with the bad mass
paid separately). Here psi is the actual centered characteristic
function at k=mu_F. Cauchy-Schwarz gives E|delta|/sqrt(V)<=A.
The variance comparison retains the same damping because both
endpoint variances are >=2d V. No independence of path means
or of the lag variables is used.

Put h(j)=z^j F[j]/F(z), b'=pi sqrt(V) h(k),
d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1)). Fourier inversion writes
these as integrals over [0,pi sqrt(V)] of Re psi, with multipliers
1 and 2V(1-cos(s/sqrt(V))) respectively. The latter is in [0,s^2]
and differs from s^2 by <=s^4/(12V). Gaussian reference integrals
for both are g=sqrt(pi/2). Let I_d(r)=integral_0^infty s^r exp(-d s^2) ds.
Use I_d(0)=sqrt(pi/d)/2 and I_d(r)=(r-1) I_d(r-2)/(2d).
The low-frequency error for r=0,2 is bounded by
(A^2+W)I_d(r+2)/2+(A B+C)I_d(r+4)+B^2 I_d(r+6)/2.
The two medium ranges in the low tilt case start at
sqrt(N v_l)/4 and sqrt(N v_l)/2. Pay each Gaussian tail starting
at a by exp(-d a^2/2) I_(d/2)(r); pay the remaining outer linear
exponential tail by splitting the exponent in half and integrating.
Pay the reference tail from sqrt(N v_l)/4 and the grid multiplier
error (<8/N for r=2). For high tilt the medium/high actual tail uses
d_m=1/(6v_u) and starts at sqrt(N v_l)/4; include the bad mass
bound above. All these terms are evaluated at the lower threshold
N0: the capped bounds and floor estimates hold uniformly for
N>=N0, the tail estimates decrease with N, and the high bad term
decreases in this range.

Exact integer upper endpoints, denominator 10^18:

    regime                 boxes      |b'-g|         |d'-g|
    lambda<=1/16,N>=1024    1792  176522633607910849 1074725544014541075
    lambda<=1,N>=4096       1408  113563186873642042  751986093152422658
    lambda>1,N>=1536         256  108582638962372797  807508761559342866

All density errors are <9/50 and all curvature errors <27/25.
Since g>6/5, d'>(g-27/25)>(g+9/50)/12>=b'/12 and b'>0.
AM-GM at the actual saddle gives
h(k-1)h(k+1)/h(k)^2 <= (1-1/(24V))^2, and V>=1, so the relative
Turan margin is at least 1/(16V). The tilt cancels from this ratio.
The upper bound V<=m^2 follows from v<=1/4, m_i<=m/w_i and
sum w_i<2m.

## 6. Integrated actual Gaussian mixture: the interval 320..512

Now lambda<=1/1024, N in [320,512]. Every level j=-10,...,6 exists.
Use the same exact moment recursion, additionally capping A_i,S_i
with the upper N endpoint U. Include fine/high omitted paddings
as in Section 3. Define A as there, but bound E(V_J/V) by
av=1+W_+, where W_+ pays only the POSITIVE part of 2v(2x)-v(x).
The unit deletion reduces variance, so it can be discarded here.
The deterministic conditional variance ratio has lower bound
a_min from the sum of x min(2v(x),4v(2x)) times the floor ratios,
minus 1/(2^21 N) (two removed unit bits), divided by v_u.

Use the more precise conditional bit moments:
third absolute centered moment w^3 v(1-2v), fourth centered moment
w^4 v(1-3v). Thus the real Taylor comparison to its matching
Gaussian has error <=w^4 v theta^4/24, because
v(1-3v)/24+v^2/8=v/24. In the code B bounds the normalized
third moment with this exact expression, and C the normalized
sum w^4 v/(24 V^2). The fine numerator moment tails are now
sum x^2 and 4 sum x^3. The previous high paddings still suffice.

Do NOT replace the conditional mean and variance by a single Gaussian.
Put a_J=V_J/V, b_J=(mu_J-k)/sqrt(V), so E b_J=0,
E b_J^2<=A^2, E a_J<=av, a_J>=a_min.
For G(s)=E exp(i b_J s-a_J s^2/2), differentiating the Gaussian
Fourier integral twice in its phase gives exactly

    integral_0^infty s^2 Re G(s) ds
       = g E[a_J^(-3/2) (1-b_J^2/a_J) exp(-b_J^2/(2a_J))].

For x>=0, (1-x)exp(-x/2)>=1-3x/2 (split at x=1).
By convexity of a^(-3/2) and the bounds on a_J,b_J,
this integral is >=

    g [ av^(-3/2) - (3/2) A^2/a_min^(5/2) ].               (GM)

The expression in brackets is checked positive before replacing
g by 6/5. This is the integrated Gaussian-mixture comparison
used in #149, now with the NEW actual-centered conditional-variance
recursion (S) instead of a fixed shifted saddle and its
dominating mean-square bound.

Only the Taylor errors remain. Apply the same two telescopes,
now with the exact conditional Gaussian and exact phase:
on beta<=1/4,

    |Re psi(s)-Re G(s)| <= exp(-d s^2) [
                   (A B+C) s^4+B^2 s^6/2 ].               (MIX)

There is no separate phase-square or variance-replacement cost;
these have been integrated exactly in (GM).

For this certificate use T=1/4,1,2 and j<=3,1,0, with omissions
4,2,2 respectively. The lower damping is computed as in Section 4.
For 1/4<=beta<=1 and 1<=beta<=L/w*<=2 use d_1,d_2.
For 1/w*<=|theta|<=1 take the SMALLEST dyadic w with w|theta|>=1.
Then w|theta|<=2, lambda w<=1. Each group pays exponent at least
min(4(3/16)(5/12)^2,2(8/81)(4/5)^2)>1/8. After dropping at most
two groups, m_i-2>=7m/(8w), so the modulus is <=exp(-m|theta|/20).
Since v_u<25/16, this is <=exp(-sqrt(N)|s|/25). For
1<=|theta|<=pi use the earlier unit bound 2 exp(-sqrt(N)|s|/80),
now starting at s>=1024 sqrt(N v_l).

For Gaussian tails use the sharper identity-bound
s^2>=a^2+2a(s-a) for s>=a. Integrate the resulting polynomial
times a linear exponential using exact factorials. The four actual
tail lower endpoints are sqrt(N v_l)/4, sqrt(N v_l),
sqrt(N v_l), 1024 sqrt(N v_l). The reference mixture tail is bounded
by exp(-a_min s^2/2) from the first endpoint. The multiplier error
against G is <= I_(a_min/2)(4)/(12 N v_l 1024^2).
The upper b' bound is I_d(0) plus the actual tails.
Subtract from (GM) the integral of (MIX) with multiplier s^2,
the four actual tails of order 2, the reference tail and the
grid multiplier error, yielding a lower bound for d'.

Exact interval boxes in u and N:
320..384 has 256 u cells and 13 N intervals; 384..512 has 128
u cells and 20 N intervals. All are closed, and the final interval
is truncated to its requested endpoint. The computed integer
bounds (denominator 10^18) are

    N range      boxes       lower d'            upper b'
    320..384     3328        53784930866638181    1541744392822725949
    384..512     2560       134508003371341303    1545076831835612862

Every lower bound exceeds 1/20 and every upper bound is <=8/5.
All pass/fail decisions are integer or rational, not float.
Since h is nonnegative, d'>0 implies h(k)>0. Then
t=(2h(k)-h(k-1)-h(k+1))/h(k)>1/(32V), and t<=2.
AM-GM gives relative Turan margin >=t-t^2/4>=t/2>1/(64V).
This proves (T). In particular the new region does not require
a bound on the unknown absolute conditional mean shift.

An exploratory coarser-cell and lower-threshold run did not pass
the sufficient numerical budget. This is not a counterexample.
No result is claimed at N<320.

## 7. Index coverage and overlap

The actual mean is continuous and strictly decreasing in lambda,
with derivative minus the actual tilted variance. Its support has
more than one point for all rows here (already the top block after
two unit deletions is positive at 0 and 1). Also mu_F<=mu.

At lambda=N/m the full-reference deficit satisfies

    c-mu <= m sum_(j>=0) tanh(N/(2*2^j)).

For the actual mean, take B0=1+log N. On x<=B0 use E p_i l_i<=3/2
and sum x<=2B0. On x>B0 use the deterministic cap m_i<=m/w_i
and the geometric dyadic sum of exp(-x). Thus
0<=mu-mu_F<=6 L B0+4m exp(-B0)+1.
At N=320, B0<7 (e>8/3), so this is <=44 L+1.
The reference deficit at N=320 is <=m(7+6/7+5/4):
bound j=0..6 by 1, j=7 by tanh(5/4)<6/7
(using e^(5/2)<13), and the rest by their geometric sum 5/4.
Consequently c-mu_F(320/m)<37m/4 for m>=2^19.

At the other endpoint 512/m, mu_F<=mu(512/m).
The reference derivative is -V. The certified v_l>1 on 384..512
gives mu(384/m)-mu(512/m)>=m/4>5m/384.
Hence mu_F(512/m)<mu(384/m)-5m/384, the initial shifted saddle
of #149. Since 512/m<=1/1024 for m>=2^19, the entire bridge is
in the certified domain. Continuity therefore extends the lower
prefix provided by #149/#147 and their cited outer results from
c-19m/2 through c-37m/4, with relative core margin at least
1/(64m^2). This union is mathematical and depends on those
other unformalized results. Reflection covers the upper counterpart
about the exact core center c-1. The source and once-smoothed
core likewise have their respective centers.

For completeness the independent three unbounded regimes also
cover the entire saddle interval [1024/m,log(m/1536)] when
m>=65536. At lambda=1024/m the reference deficit is at most
(1+9+4/5)m, by separating x<=1 and the first x>1 (tanh 1<4/5).
The extra actual deficit is <=53m/1024+1<m/16, so the lower
boundary is at most c-11m. At the large tilt endpoint
mu_F<=2*1536+2*1536^2/(m-1536)<=3073 when m>=2*1536^2+1536.
Using the independent positive-core cubic-edge argument of #139
when m-1>=32(k+2)^3 covers the omitted low indices, so that this
route alone gives the outer lower prefix at
m>=1+32(3073+2)^3=930433500001. This is deliberately not claimed
as the best finite-row threshold, which concurrent #147/#148/#151
have improved substantially.

The latest #140/#141/#150 central-side results and #149 outer
results remain partial; the new small-tilt bridge narrows the
remaining large-row shoulder to roughly
max(11H/2,4m)<distance<37m/4, for m>=2^22, subject to the
other mathematical certificates. No general closure of that
shoulder or of smaller rows follows from the present work.

## 8. Reproduction and Lean status

The companion exact-arithmetic code uses only Python standard-library
integers and fractions. Interval arithmetic uses grid 10^18 with
directed endpoints. Exponentials use alternating Taylor enclosures
on [0,1], then outward-rounded repeated squaring; square roots use
isqrt. Gaussian integral bounds use pi<22/7, and every assert is
integer/rational. The printed decimals are display only.

Executed 3456 unbounded-regime cells and 5888 integrated-mixture
cells; all final pass criteria succeeded. The latter are genuine
continuous cells, not a scan of individual m or k. Code and
exact endpoint records are in actual-saddle-variance-certificate.md.

New Lean candidate BBFM7ActualSaddleVariance.lean formalizes scalar
ingredients: conditional geometric variance payment, global
standard-deviation budget, row-cap product, centered Turan algebra.
The finite path probability argument, Fourier analysis and interval
certificates are NOT Lean-formalized. No protected or existing
source is changed. Local Lean/Lake/gh absent and git DNS failed,
so the pinned check and axiom audit could not be run locally;
connector equivalents were used for board and commits.
Required next command on a pinned checkout:
python3 scripts/check_research.py --base origin/main.
Keep root #1 open. The essential next steps are the remaining
moderate-tilt shoulder and feasible finite-row closure, followed
by full analytic formalization; a green scalar CI alone is not a
proof of the original proposition.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
