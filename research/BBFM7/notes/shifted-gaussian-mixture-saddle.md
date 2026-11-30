# Shifted Gaussian mixture curvature: effective-count threshold 384

Root #1; related #86, #105, #126, #139, #141, #142, #143, #144.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: mathematical partial proof candidate with an executed exact
rational interval certificate; NOT a Lean-verified source-level
or terminal theorem. No prior-row LC/PC, mixed slope, or inverse
variation premise is used.

## 1. Result

Write P_m=numB(2m), C_m=core m in the positive decomposition
P_m=zeroBlock(2m)+(1+X)^2 C_m of #86. Take F=P_m, (1+X) C_m,
or C_m and q=0,1,2 respectively. Let z=exp(-lambda), L=1/lambda,
N=m lambda, w_i=2^i, m_i=floor(m/w_i), t_i=w_i/L,
p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)).
The full-path reference mean and variance are

    mu=sum_i 2m_i w_i p(t_i),
    V=sum_i 2m_i w_i^2 v(t_i).

Our new direct curvature result is

    0<lambda<=1/8, 384<=N<=8192,
    k=mu-5L an integer
      => F[k]>0 and
         1-F[k-1] F[k+1]/F[k]^2 >= 1/(60V) >= 1/(60m^2).

The reference saddle is deliberately shifted. Unlike comparison
to a SINGLE Gaussian at the reference mean, we keep the
conditional means and variances of the actual path distribution
until AFTER taking the second-derivative Fourier integral. The
shift is paid using an independent capped-geometric dominator
of the actual deficit, not by assuming that the deficit has a
known mean or independent lag coordinates.

The threshold is smaller than #142's 4096 by a factor 32/3.
It is not just a change of constants in that proof: its
real-part Lindeberg comparison charges the full phase square
and variance difference against a common weaker damping
envelope. The present integrated Gaussian mixture removes both
terms from the Fourier approximation error. It also needs no
rare-good-path event at any low frequency.

## 2. Actual path law

Iterate the verified two-level identity and prefix sum of #105.
Each path is described by 0<=j_i<=m_i and j_(i+1)<=floor(j_i/2).
Put l_i=m_i-j_i. Its polynomial is

    prod_i (1+X^w_i)^(2m_i-2l_i) (1+X^(2w_i))^l_i.

The unique j_0=0 path is the all-ones summand. For q=1,2
restrict j_0>=1 and remove q unit factors from every path.
This gives the actual positive polynomials (1+X)C_m and C_m
exactly, not formal signed quotients. At the tilt z all path
weights are proportional to prod_i r_i^l_i, with
r_i=1-2v(t_i). Conditional on earlier lag choices, the future
completion weight is antitone in the present lag. If e_i is
the excess over the minimum permitted lag, shifting the
conditional tail sum proves

    Pr(e_i>=h | past)<=r_i^h,
    l_i<= (l_(i-1)+1)/2+e_i (i>0), l_0=e_0.

The additional upper bound l_0<=m-1 in the positive core
does not change this tail inequality. Also l_i<=m_i always.

The elementary geometric-tail moment sums imply

    E[p_i e_i | past] <= 1/2,
    E[(p_i e_i)^2 | past] <= 1,
    E p_i l_i <= 3/2, ||p_i l_i||_2<=5/2,

where p_i=p(t_i). For the first two bounds use r_i<=1-p_i,
p_i r_i/(1-r_i)<=1/2 and
p_i^2 r_i(1+r_i)/(1-r_i)^2<=1.
For the last two, p_i<=p_(i-1), and the lag recursion gives
p_i l_i <= p_(i-1) l_(i-1)/2+1/4+p_i e_i;
take expectations or use Minkowski. All are unconditional
within the actual tilted family.

Write mu_J,V_J for the conditional mean and variance of a
path after the q deletions. Each lag replaces two w_i bits
by one 2w_i bit, so the normalized deficit is exactly

    d_J=(mu-mu_J)/L = q lambda p(lambda) + sum_i a(t_i) l_i,
    a(t)=2t (p(t)-p(2t)) >=0.                      (D)

The conditional variance obeys

    V_J/L^2 = V/L^2 + sum_i t_i^2 (4v(2t_i)-2v(t_i)) l_i
                           - q lambda^2 v(lambda).

## 3. Construct a dominating law and use a shifted saddle

Let w* be the largest dyadic <=L, u=w*/L in (1/2,1],
and index t=u 2^j relative to w*. The actual unit stride has
j<=-3 because lambda<=1/8, and all j=-3..6 exist because
N>=384. The following estimates use all actual levels,
including those missing from the finite certificate window.

Partition (u,N) into the closed boxes in the reproducer.
Use the endpoints to give an upper coefficient A_j>=a(t_j),
upper r_j>=1-2v(t_j) and upper cap K_j=floor(N_upper/t_lower)
for each j=-12..6. In particular

    a(t)=2t y(1-y)/((1+y)(1+y^2)), y=exp(-t),
    a(t)<=t^2/2 and a(t)<=t.

The first bound follows from |p'(t)|=v(t)<=1/4.
Take a candidate cutoff h in {1,2,3,4}. At j>h use
the deterministic cap l_j<=N_upper/t_lower. The omitted
high tail j>6 contributes less than 10^-8, since the
first t there is >=64 and
sum_(j>6) 2N_upper p(t_j) <=4*8192 exp(-64).

For j=-12..h, conditionally on earlier choices, e_j is
stochastically dominated by G_j=min(G^geo_j,K_j), with
Pr(G^geo_j>=s)=r_j^s. Couple these inequalities by inverse
CDFs of fresh independent uniforms at each level: the
actual conditional excess and the independent dominating
geometric use the same uniform; the conditional CDF of the
actual excess is at least the dominating CDF. In particular
the G_j really are independent. If K_j>=4096, use the
untruncated geometric instead, still a dominating law.
Fictitious levels preceding the actual first level may be
included with independent dominating variables and only
increase the bound.

Iterating l_j<=(l_(j-1)+1)/2+e_j gives, for every such j,

    l_j <= 1+sum_(a=-12..j) 2^(-(j-a)) G_a
                 + 2^(-(j+13)) l_(-13),

with l_(-13)=0 when this predecessor does not exist.
Let Z be the random variable obtained by summing these
bounds with coefficients A_j, using the deterministic cap
at j>h, and including 1/8+10^-8 for the unit deletions
(q lambda p(lambda)<=1/8) and high tail. Do not include
the last predecessor term in Z. Thus Z is a nonnegative
constant plus a linear combination of independent geometric
variables, with coefficient

    c_a=sum_(j=a..h) 2^(-(j-a)) A_j.

The true deficit satisfies 0<=d_J<=Z+R on this coupling,
where ||R||_2<1/40. Indeed for every omitted low stride
t<=1/4096 we have p(t)>=1/3 and ||l_i||_2<=8.
The contributions at j<-12 sum in L2 norm to at most
4/(3*4096^2) using a(t)<=t^2/2. The predecessor contribution
is at most 8*17/8192 (17 terms from -12 through h<=4
and a(t)<=t). Their sum is below 1/40.

For real x,y,s with 0<=x<=y and s>=0,

    (x-s)^2 <= (y-s)^2+s^2.

Indeed the largest value on [0,y] occurs at an endpoint.
More generally 0<=x<=y+r implies
|x-s|<=max(s,|y-s|)+r for r>=0. Taking s=5 and using
Minkowski on our actual coupling gives the bound

    ||d_J-5||_2 <= sqrt(Var Z+(E Z-5)^2+25)+1/40.      (M)

This recentering is justified even when the true mean of
d_J is far smaller than the mean of the dominating law.
It neither asserts equality of the two means nor assumes
independence of the actual lag variables.

For r in [0,1), the exact first and second moments of the
truncated geometric G=min(G^geo,K) are

    E G = r(1-r^K)/(1-r),
    E G^2 = r[(1+r)-((2K+1)-(2K-1)r) r^K]/(1-r)^2.

They follow from sum_{i=1}^K Pr(G>=i) and
sum_{i=1}^K (2i-1) Pr(G>=i). The untruncated mean and
variance are r/(1-r) and r/(1-r)^2. Since the dominating
variables are independent, Var Z=sum c_a^2 Var G_a.
The certificate encloses the mean and variance of the
constructed Z by these exact formulas, then chooses the
best upper bound A on (M) among the four cutoffs.
The tilt shift 5 is FIXED; the cutoff choice only changes
the proof's upper bound, never the actual saddle.

## 4. Deterministic dyadic damping and sharper bit moments

Write s=theta sqrt(V), beta=|theta| L.
A level with t=t_i has m_i groups, each either two bits
of width w_i or one bit of width 2w_i. The conditional
variance therefore satisfies the deterministic lower bound
(after q unit deletions)

    V_J/(N L^2) >=
      sum_(j=-3..6) t_j min(2v(t_j),4v(2t_j))(1-t_j/N)
                     - 1/(128N).                      (Vmin)

This uses m_i>=N/t_i-1 and
q lambda^2 v(lambda)<=1/128. No good-event restriction.
Let a_min be the resulting lower bound on V_J/V in a
parameter box, obtained by dividing by an upper bound
v_u for V/(NL^2). Also let v_l be the certified lower bound
on V/(NL^2), and D an upper bound on the positive variance
discrepancy divided by L^2:

    E(V_J/V)<=1+D/(v_l N),
    D>=sum_j t_j^2 max(0,4v(2t_j)-2v(t_j))
                       min(3/(2p(t_j)),N/t_j).

For the centered Bernoulli bit with variance v and stride w
the third absolute centered moment is w^3 v(1-2v) and the
fourth centered moment is w^4 v(1-3v).
Thus the sums B_3^path and B_4^path used in Taylor estimates
obey

    B_3^path/(N L^3) <= sum_j t_j^2
       max(2v(t_j)(1-2v(t_j)),8v(2t_j)(1-2v(2t_j))),
    B_4^path/(N L^4) <= sum_j t_j^3
       max(2v(t_j),16v(2t_j)).

Here B_4^path is the sum of w^4 v, not the sum of actual
fourth moments. The certificate uses upper bounds B_3,B_4
for these two displayed sums. The function v(1-2v) increases
on [0,1/4]. Missing j<-12 terms for V/(NL^2) are <=1/8192,
for B_3,B_4 <=10^-6, and for D <=10^-5 (use ||l||_2<=8).
The omitted high j>6 terms are bounded using t^r e^-t:
first t>=64 and subsequent ratios <=2^r e^-64, r<=3.
Their costs fit inside the displayed paddings for B_3,B_4,D
and the extra 10^-8 for V/(NL^2). In D use the deterministic
lag cap to bound the positive part by 4N sum t exp(-2t).
All these crude padding inequalities follow already using
e>8/3 and geometric sums.

The exact bit modulus is bounded by exp(-2v sin^2(w theta/2)).
The same holds if a centered factor is replaced by its real
part or matching Gaussian (since sin^2(x/2)<=x^2/4).
For beta<=B use all levels j=-3..6 with B t_upper<=2.
The sine inequality sin x>=x(1-x^2/6) for 0<=x<=2
gives an exponent at least beta^2 t^2 times

    min(2v(t)*(1-(B t/2)^2/6)^2,
        4v(2t)*(1-(B t)^2/6)^2)/2

per group. Floors and outward interval endpoints give
the function damp in the reproducer. Deleting q<=2 bits
and omitting at most two others loses at most
4 beta^2/2 from the exponent: each t^2 v(t)<=4/e^2<1.
Thus for beta<=1/4 the modulus of EVERY such partially
replaced/omitted product is <=exp(-d s^2), where d is
certified. For beta<=1 and beta<=2, the same statement
with no further omissions holds with d1,d2, charging
only two deletions. This is deterministic even for paths
with very large lags. The Gaussian variance in (Vmin)
also gives exp(-a_min s^2/2).

## 5. Integrate the Gaussian mixture at its actual conditional means

At the proposed shifted saddle k=mu-5L write

    a_J=V_J/V, b_J=(mu_J-k)/sqrt(V).

The mean-square bound from (M) is E b_J^2<=A^2/(v_l N).
Let f_J denote the product of centered conditional bit
characteristic factors, and psi(s)=E exp(i b_J s) f_J.
The new reference is the Gaussian mixture

    G(s)=E exp(i b_J s-a_J s^2/2).

It keeps BOTH conditional means and variances, unlike a
single reference Gaussian. The exact real Fourier integral
of its second derivative is

    integral_0^infty s^2 Re G(s) ds
      = g E[a_J^(-3/2) (1-b_J^2/a_J)
                        exp(-b_J^2/(2a_J))],
    g=sqrt(pi/2).

This follows from the Gaussian Fourier integral by two
differentiations in the mean; domination by a_min>0
justifies them and the finite path average.

For x>=0,

    (1-x) exp(-x/2) >= 1-3x/2.

For x<=1 use exp(-x/2)>=1-x/2; for x>=1 use
exp(-x/2)<=1. Convexity of a^(-3/2) and a_J>=a_min
now give the rigorous lower bound

    integral_0^infty s^2 Re G(s) ds >=
       g [(1+D/(v_l N))^(-3/2)
                         - (3/2) A^2/(v_l N a_min^(5/2))].       (G)

In particular the phase-square and conditional variance
error have been paid AFTER exact integration, not against
a loose low-frequency Gaussian envelope. This is the
principal improvement.

## 6. Only the remaining Taylor error is integrated with weaker damping

For a centered conditional Bernoulli bit f with stride w,

    |Im f(theta)| <= w^3 v(1-2v)|theta|^3/6,
    |Re f(theta)-exp(-w^2 v theta^2/2)|
         <= w^4 v theta^4/24.

For the second bound add the centered fourth moment
w^4 v(1-3v) theta^4/24 to the Gaussian remainder
w^4 v^2 theta^4/8; the two v^2 terms cancel exactly.
This is stronger than replacing the fourth moment by p
and paying p w^4 theta^4/6.

Use the two telescoping products as in #139: the real part
of product f minus product Re f can only retain terms
with two imaginary factors. Telescoping a second time
bounds this difference by half the squared sum of their
moduli, with at most two factors omitted. The imaginary
part costs one such sum; the real-to-Gaussian product
costs the sum of the matching Gaussian Taylor errors.
All surviving factors have the deterministic envelope
exp(-d s^2) from Section 4. Multiply by the exact conditional
phase exp(i b_J s), using |sin(b_J s)|<=|b_J s| for the
imaginary error. There is no phase-square error or
variance-replacement error in this comparison. Averaging
and applying Cauchy-Schwarz to b_J yields, for beta<=1/4,

    |Re psi(s)-Re G(s)| <= exp(-d s^2) (E4 s^4+E6 s^6),
    E4=(A B_3/6+B_4/24)/(v_l^2 N),
    E6=B_3^2/(72 v_l^3 N).                           (ERR)

Thus the whole integrated error with second-difference
multiplier bounded by s^2 is <= E4 I_d(6)+E6 I_d(8),
I_d(r)=integral_0^infty s^r exp(-d s^2) ds.

## 7. Entire high-frequency domain and literal grid multiplier

For 1/4<=beta<=1 use exp(-d1 s^2).
For 1<=beta<=L/w*<=2 use exp(-d2 s^2).
For 1/w*<=|theta|<=1 choose the smallest dyadic w with
w|theta|>=1, so w<=w*, w|theta|<=2, lambda w<=1.
For each of its groups the exponent in the modulus bound
is at least min(4*(3/16)*(5/12)^2,2*(8/81)*(4/5)^2)>1/8
(use v(lambda w)>=3/16, v(2lambda w)>=8/81,
sin(w theta/2)>=5/12, |sin(w theta)|>=4/5).
Even dropping two groups for the unit deletions leaves
m_i-2>=7m/(8w), since m/w>=N>=384. Hence the modulus is
<=exp(-m|theta|/20)<=exp(-sqrt(N)*|s|/25);
the last step uses V/(NL^2)<25/16.

For 1<=|theta|<=pi, on l_0<=m/2 at least m-2>=7m/8
unit bits remain, v(lambda)>=3/16 and sin^2(theta/2)>=1/5.
Their modulus is <=exp(-m/16). The complement probability
is <=exp(-m/8) by the geometric first-level tail
r_0<=5/8. The resulting bound is
2exp(-m|theta|/64)<=2exp(-sqrt(N)*|s|/80).
The start s is >=8 sqrt(v_l N), since L>=8.
This pays every Fourier alias in the original inversion
interval, with no periodic tail silently discarded.

For h(j)=z^j F[j]/F(z), lattice Fourier inversion gives

    b'=pi sqrt(V) h(k)=integral_0^(pi sqrt(V)) Re psi(s) ds,
    d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))
      =integral_0^(pi sqrt(V)) 2V(1-cos(s/sqrt(V))) Re psi(s) ds.

The actual multiplier is between 0 and s^2 and differs
from s^2 by at most s^4/(12V). In the low-frequency
comparison pay (ERR) using s^2; the multiplier error
against G costs <= I_(a_min/2)(4)/(12v_l N).
The tail of the full Gaussian integral (G) beyond the
low-frequency cutoff s0=sqrt(V)/(4L) is bounded by
integrating s^2 exp(-a_min s^2/2). The four actual outer
regions above are bounded separately; their lower s
endpoints are sqrt(v_l N)/4, sqrt(v_l N),
sqrt(v_l N), 8 sqrt(v_l N). They may be extended to
infinity for an upper bound. The density upper bound
uses I_d(0) and the same outer tails with multiplier 1.
No density lower estimate from a separate approximation
is necessary.

## 8. Exact interval arithmetic certificate

The companion script verifies the bounds over 128 intervals
in u in [1/2,1], and 51 intervals in N in [384,8192],
each upper endpoint obtained by adding floor(N_lower/16),
truncated at 8192. All 6,528 continuous parameter boxes
passed. This is not a point sample of m or of the tilt.
All assertions compare rationals; decimal output is only
for readability. Bounds on exp(-t) are obtained by positive
Taylor enclosure on [0,1] and outward-rounded squaring.
Square roots are rounded with integer isqrt. Powers of
r in the capped-geometric moments are enclosed by exact
outward-rounded exponentiation. The Gaussian integrals
are bounded by I_d(0)<9/(10 sqrt(d)) and the exact recurrence
I_d(r)=(r-1) I_d(r-2)/(2d). The tails use the elementary
linear exponent bound s^2>=a^2+2a(s-a) for s>=a.
The code takes the lower rational 6/5<sqrt(pi/2) in (G)
only after checking positivity of its bracket.

Executed lower d' and upper b' budget extrema across
the four row batches (displayed decimals):

    u cells 0..31:    lower >0.207460, upper <1.588933
    u cells 32..63:   lower >0.208390, upper <1.605093
    u cells 64..95:   lower >0.191322, upper <1.606498
    u cells 96..127:  lower >0.158549, upper <1.603640

The exact pass criteria were d'>1/10 and b'<=3 in every
box (also v_l>1, v_u<25/16, a_min,d,d1,d2>0 and
positivity of the bracket in (G)). An attempted extension
to N=336 with smaller N cells did not meet the same
1/10 budget in all u cells; no smaller threshold is claimed.

Since h is nonnegative, d'>0 implies h(k)>0.
Then t=(2h(k)-h(k-1)-h(k+1))/h(k)>1/(30V), t<=2.
AM-GM gives 1-h(k-1)h(k+1)/h(k)^2>=t-t^2/4>=t/2.
The exponential tilt cancels in this ratio. Finally
V<=m^2 from sum_i w_i<2m, v<=1/4, m_i<=m/w_i.
This proves the stated mathematical relative margin.

## 9. Actual index coverage and remaining gap

For m>=65536, lambda can vary continuously on
[384/m,8192/m]. The shifted reference position k(lambda)
=mu(lambda)-5/lambda is continuous. At the upper endpoint
it is strictly below mu(4096/m), because the reference
mean has derivative -V<0. This gives an overlap with the
mathematical #142 saddle theorem. At the lower endpoint
the deficit from the source center is

    c-k = sum_i m_i w_i tanh(384 w_i/(2m)) + 5m/384
         <= m sum_(j>=0) tanh(192/2^j) + 5m/384
         < (19/2)m.

Indeed for j=0..7 use tanh<=1; at j=8 use
tanh(3/4)<2/3 from exp(3/2)<5; for j>=9
use tanh x<=x and the geometric sum 3/4.
The total divided by m is <=8+2/3+3/4+5/384<19/2.
Every integer between the endpoints is attained by
continuity; monotonicity of the shifted map is unnecessary.

Combining at paper level with #142's small-tilt
4096..2^21 region, #143's larger effective-parameter
N>=2^16 region and #139's cubic edge proof, the entire
lower noncentral region 0<=k<=c-(19/2)m and reflected
region of the positive core have relative margin at least
1/(60m^2) once m>=1+32(2^18+2)^3. The larger-tilt
cutoff uses the reference endpoint z=2^16/m, at which
mu<2^18, and the cubic edge covers those remaining indices.
These other results are mathematical candidates and their
analytic proofs are not kernel-verified. This does not
establish a practical finite-row cutoff. The positive
core's actual center is c-1, so every index at distance
>=19m/2 from that center is included by the same bounds.

This shrinks the previous outer boundary 13m to 9.5m,
and supplies a genuine direct positive-core margin.
The central-side #141 and #144 certificates do not yet
overlap this boundary for every binary mantissa.
The still-unproved intermediate shoulder, explicit
practical finite-row closure, and analytic Lean
formalization remain. In particular do NOT infer
BBFM.RevisedConjecture7 from a green elementary-lemma CI.

## 10. Verification

Lean candidate BBFM7ShiftedGaussianMixture.lean records the
shift-square budget, exact Bernoulli fourth-moment payment,
Gaussian second-derivative scalar lower bound and
AM-GM conversion. The path law, stochastic coupling,
Gaussian integration and interval certificate are NOT
formalized in this module. No new axioms or placeholders
are added. The local environment has no Lean/Lake/gh and
direct GitHub DNS failed; connector equivalents were used
for branch and board operations, and the pinned local
command could not be run. Required next check:
python3 scripts/check_research.py --base origin/main.
Root #1 remains open; do not merge based on these
external computations alone.


## Concurrent update before opening the PR

PR #147 (head d137d99f4f57bc5f0b1dc772cd1716cb13c3648c,
shifted-unit-saddle.md, Section 8) gives a mathematical proof
candidate for the entire lower prefix through c-13m at
m>=2^19, using its sharper unit-tilt saddle and cubic edge
together with #142/#143. The new interval in Section 9
overlaps #142 at lambda=4096/m; it therefore attaches to
this smaller row threshold without using the previous
astronomical cubic-edge cutoff. Subject to correctness of
all those still-unformalized analytic results, every
m>=2^19 now has the entire prefix 0<=k<=c-(19/2)m (and
its reflected core counterpart) with relative margin
>=1/(60m^2). This is an analytic combination, not a
verified theorem on the default branch.

PR #140's updated second-stage certificate (head
beab38255ccb1f00281e518940f3fdaba44ac915) supplies a
mathematical central-side core margin through 11H/2
for m>=2^22, H=2^floor(log2 m). Combining #134, #140
and #141 at the same non-verified mathematical level
covers the central region through max(11H/2,4m).
Together with the present result and the edge-side
combination above, the remaining large-row shoulder
is between this central radius and 19m/2 (up to the
integer core-center offset). Neither this shoulder nor
the finite-row closure nor the full Lean formalization
is established. No terminal theorem was added.
