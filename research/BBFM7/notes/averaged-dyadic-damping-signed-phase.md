# Averaged dyadic damping and one-sided Bernoulli phase

Root #1; related #35, #76, #86, #105, #126, #137, #140, #141, #142, #143,
#147, #149, #150, #151, #154, #155. Base main
076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: independent mathematical partial proof candidate with a rational
continuous-box certificate. Neither the actual source-level analytic
argument nor the certificate is formalized in Lean. The scalar Lean
file is not a terminal proof. No previous-row PC/LC, mixed-slope or
reverse-variation premise is used.

## 1. Quantified target and new method

Write P_m=numB(2m), c=center(2m), H=2^floor(log2 m), and C_m=core m
in the exact positive identity P_m=zeroBlock(2m)+(1+X)^2 C_m of #86.
Take F=P_m, (1+X)C_m, or C_m, with q=0,1,2 respectively. For
lambda in (0,1/8], set L=1/lambda, N=m lambda, w_i=2^i,
m_i=floor(m/w_i), t_i=w_i/L, p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)).
Let the full-path reference moments be

    mu=sum_i 2m_i w_i p(t_i),
    V=sum_i 2m_i w_i^2 v(t_i).

The certificate target is

    128 <= N <= 384,   k=mu-5L an integer
      => F[k]>0 and
         1-F[k-1]F[k+1]/F[k]^2 >= 1/(600V) >= 1/(600m^2).   (T)

The companion reproducer checks a sufficient strict lower bound on
the scaled centered second difference of 1/100 and upper density 3.
The actual execution results are recorded with the reproducer.
The goal is to overlap the independent #149 shifted saddle at N=384.

The main changes are structural, not just a re-evaluation of #149's
constants. First, a *joint* affine lower plane for the integrated
Gaussian curvature avoids charging the phase square at the worst
possible conditional variance. Second, retain the actual random lag
loss in the product damping, using a second-moment exponential
secant; the integrated error is a positive mixture of two Gaussian
envelopes and a polynomial correction. Third, every centered tilted
Bernoulli bit has nonpositive imaginary part on the entire low
frequency window, and its real part is positive. Hence only the
positive excess of the actual mean deficit over the chosen shift
is paid in the first-order phase error. This is a signed comparison,
not an absolute bound on all conditional phase terms. Fourth, two
adjacent dyadic groups yield a stronger whole high-frequency envelope.

## 2. Actual paths and unconditional lag moments

The protected numerator recurrence and parity give

    P_m=jump(m-1)P_(m-1)+(1+X)^(2m)P_floor(m/2)(X^2).

Unrolling at each scale gives paths with 0<=j_i<=m_i and
j_(i+1)<=floor(j_i/2), l_i=m_i-j_i. The tail jump product has
floor-difference exponents; on iteration these telescope. Thus
each path contributes exactly

    prod_i (1+X^w_i)^(2m_i-2l_i) (1+X^(2w_i))^l_i.

The unique j_0=0 path is zeroBlock. On the other paths deleting q
unit bits gives the two literal positive quotients, not a signed
formal power series. All subsequent estimates concern these actual
families. At z=exp(-lambda) their path weights are proportional to
prod_i r_i^l_i, where r_i=1-2v(t_i), and q deletions are a common
factor. Future completion weights are antitone in the present lag.
As in #143/#149, the conditional excess e_i above the minimum lag
satisfies

    Pr(e_i>=h | past)<=r_i^h,
    l_i <= (l_(i-1)+1)/2 + e_i,   l_0=e_0.

The truncated core upper bound l_0<=m-1 preserves this inequality.
The geometric formulas give E(p_i e_i | past)<=1/2 and
E((p_i e_i)^2 | past)<=3/4 (the sharp elementary calculation in
#143). Induction and Minkowski yield E(p_i l_i)<=3/2,
||p_i l_i||_2<=9/4: the latter uses 9/8+1/4+sqrt(3/4)<9/4.
Also l_i<=m_i.

Let w* be the largest dyadic <=L, u=w*/L in (1/2,1], and use
relative indices t_j=u 2^j. Since lambda<=1/8 and N>=128,
all levels j=-3,...,6 exist. In the finite box j=-12,...,6,
let K_j=floor(U/t_lower), where U is the upper N endpoint. A
capped geometric G=min(Geo(r_upper),K_j) dominates e_j and has
moments

    E G = r(1-r^K)/(1-r),
    E G^2 = r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2.

An untruncated geometric is also valid when K is large; if the
rounded r_upper is 1 use K directly. In particular, if M_1,M_2
bound the first and second lag moments at the previous level,
the next bounds are

    E l_j <= min(K_j, 3/(2p_lower), (M_1+1)/2+E G),
    E l_j^2 <= min(K_j^2, (9/(4p_lower))^2,
                   (M_2+2M_1+1)/4+(M_1+1)E G+E G^2).    (LM)

The cross term follows by conditioning on the past, not independence.
When p_lower is zero omit its bound. Initialize M_1=4,M_2=25:
the predecessor t<=1/4096 has p>9/20, hence these are valid by
the uniform bounds above. If the predecessor is absent use zero.
For fictitious levels before the actual unit level, starting at
zero at that unit level and including the nonnegative fictitious
moment bounds only increases the estimates.

## 3. Two separate phase budgets, and a joint Gaussian plane

The conditional path mean and variance satisfy the exact identities

    d=(mu-mu_J)/L = q lambda p(lambda)+sum_j a(t_j) l_j,
    a(t)=2t(p(t)-p(2t))>=0,
    V_J/L^2=V/L^2+sum_j t_j^2(4v(2t_j)-2v(t_j))l_j
                          -q lambda^2 v(lambda).

Use the independent geometric domination of #149, constructed by
inverse conditional CDF coupling, not independence of the true lags.
For each cutoff h in {1,2,3,4}, use all capped independent G_j
for -12<=j<=h, deterministic caps at j>h, and the upper coefficient
A_j for a(t_j) in the box. Iteration gives

    l_j <= 1+sum_(i=-12..j) 2^(-(j-i))G_i
                +2^(-(j+13))l_(-13).

Let Z be the constant (including q deletion <=1/8, omitted high
tail <10^-8, the deterministic caps above h and the 1 terms)
plus the linear combination of the independent G_j with coefficients

    C_i=sum_(j=i..h) 2^(-(j-i)) A_j.

Then 0<=d<=Z+R, ||R||_2<1/40. For the latter bound use
a(t)<=min(t^2/2,t), ||l||_2<=8 at t<=1/4096, the geometric sum
of omitted lower strides, and at most 17 predecessor terms each
<=8/8192. These are the same padding estimates as #149. For the
omitted high levels t>=64 use 2U sum p(t)<4U exp(-64).
The exact first/second geometric moments bound E Z and Var Z.

Let s0=5. We need two different norms:

    A >= ||d-s0||_2,   Aplus >= ||(d-s0)_+||_2.

The second is <=sqrt(Var Z+(EZ-s0)^2)+1/40. The first is at most
sqrt(Var Z+(EZ-s0)^2+s0^2)+1/40, but improves as follows.
For 0<=x<=z, max over x of (x-s0)^2 is
s0^2+z(z-2s0)_+. If muZ=EZ<=s0, for z>=2s0 one has
z(z-2s0)<=(z-muZ)^2. For s0<muZ<2s0 use the exact identity

    s0^2(z-muZ)^2-muZ(2s0-muZ) z(z-2s0)
          = ((s0-muZ)z+s0 muZ)^2.

Thus the first norm is at most
sqrt(s0^2+C Var Z)+1/40, with C=1 for muZ<=s0 and
C=s0^2/(muZ(2s0-muZ)) otherwise. The latter is increasing
in muZ on [s0,2s0), so the upper enclosure suffices.
Minkowski pays R in both estimates. The code chooses the best
bound for each norm over the four cutoffs; the shift is always 5.

Set a_J=V_J/V, b_J=(mu_J-k)/sqrt(V). Lower and upper reference
bounds v_l<=V/(N L^2)<=v_u, a_min<=a_J, and upper D on
E(V_J-V)/L^2 are computed using group minima, floors and (LM).
All tested boxes require v_l>1, v_u<25/16, a_min>=5/8.
As in #149 the exact Gaussian Fourier second integral is

    sqrt(pi/2) E[a_J^(-3/2)(1-b_J^2/a_J) exp(-b_J^2/(2a_J))].

Here is the new joint lower plane, for every a>=5/8, x>=0:

    a^(-3/2)(1-x/a) exp(-x/(2a))
              >= 1-(3/2)(a-1)-(11/4)x.                 (PL)

For a>=1, use (1-y)exp(-y/2)>=1-3y/2 and the tangent bound
a^(-3/2)>=1-(3/2)(a-1). For 5/8<=a<=1 put b=sqrt(a),
so 79/100<=b<=1, y=x/a. Multiplication by a^(3/2) reduces
(PL) to

    (1-y)exp(-y/2)>=b^3(5-3b^2)/2-(11/4)b^5 y.

For y>=1 the left side >=(5/8)(1-y), since exp(-1/2)<5/8.
At y=1 the right side is <=0 since (5-3a)/2 <=(11/4)a.
Its slope is <=-5/8 since (11/4)a^(5/2)>=5/8.
For 0<=y<=1 the left side >=1-3y/2+y^2/2. To compare
this quadratic, put h=max(0,3/2-(11/4)b^5). The identity

    2-5b^3+3b^5=(1-b)^2(3b^3+6b^2+4b+2)

and b>=79/100 give 3b^3+6b^2+4b+2 >= (16/5)^2.
Also 3/2-(11/4)b^5 <= (16/5)(1-b). Indeed the difference
of right minus left is positive at 79/100 and increasing
thereafter (its derivative is (55/4)b^4-16/5>0).
So h^2<=2-5b^3+3b^5. Complete the square (y-h)^2.
This proves (PL), including the domain where the Gaussian
second derivative may be negative. It pays the increased slope
at small variance with the increased value at zero phase.

Consequently the Gaussian second integral has lower bound

    sqrt(pi/2) [1-3D/(2 v_l N)-11 A^2/(4 v_l N)].        (G)

The bracket must be positive in the certificate; then use
sqrt(pi/2)>6/5. Unlike #149 this is not the product of a global
worst-case inverse variance and the mean-square phase.

## 4. Random damping: integrate a quadratic secant

Write s=theta sqrt(V), beta=|theta|L. For a frequency window
beta<=B, use all levels -3<=j<=6 with B*t_upper<=2. Set

    g0=2 v_lower(t) (1-(B*t_upper/2)^2/6)^2,
    g1=4 v_lower(2t) (1-(B*t_upper)^2/6)^2.

The Bernoulli modulus bound exp(-2v sin^2(w theta/2))
and sin x>=x(1-x^2/6) give, for a path product and any
permitted Gaussian/real-part replacements, exp(-D_J s^2)
as an envelope, where one can take

    D_J=[sum_j t_j^2 ((m_j-l_j)g0+l_j g1)-omit]/(2V/L^2).

Here omit<=4 includes the q deleted unit factors and up to two
additional omitted factors. Each omitted bit has t^2 v(t)<=4/e^2<1.
For the Gaussian envelope one may take B=0 for every frequency.
The reference (all pair groups) lower bound d0 and deterministic
group-minimum lower bound dmin are obtained from floors
m_j>=N/t_j-1 and v_u in the denominator, subtracting omit/(2N)
before division. Both are positive in the certificate.

Let gap=d0-dmin>=0. Since D_J>=dmin and D_J>=d0-L_J with

    L_J=sum_j [t_upper^2 max(g0-g1,0)/(2N v_l)] l_j,

put alpha=max(0,d0-D_J)/gap when gap>0 (zero if gap=0).
Then 0<=alpha<=1, E alpha<=eps1 and E alpha^2<=eps2, where
eps1=min(1,E L_J/gap upper) and
eps2=min(eps1,(||L_J||_2/gap upper)^2). Formula (LM) and
Minkowski bound these two loss moments. No independence of
the lag coordinates is used.

For y>=0 and 0<=alpha<=1, the positive exponential series gives

    exp(alpha y)<=1+alpha y+alpha^2(exp(y)-1-y).

Indeed alpha^n<=alpha^2 for every n>=2. Substituting y=gap*s^2
and averaging gives the positive envelope

    E exp(-D_J s^2) <= (1-eps2) exp(-d0 s^2)
       + eps2 exp(-dmin s^2)
       + (eps1-eps2) gap s^2 exp(-d0 s^2).              (E)

The linear secant (eps1 instead of eps2, without the last term)
is also valid. If X=(d-5)_+, its weighted damping satisfies

    E[X exp(-D_J s^2)] <= Aplus[(1-sqrt(eps2))exp(-d0 s^2)
                                 +sqrt(eps2)exp(-dmin s^2)].

This follows from the linear secant, E X<=Aplus and
E X alpha<=Aplus sqrt(eps2) by Cauchy-Schwarz. The gap-zero case
uses d0=dmin. These are average path envelopes, not the assertion
that the product of expected factors equals the expected product.
They spend the comparatively rare large lag losses only in their
actual first/second moments, rather than every path's worst case.

## 5. Signed first-order Bernoulli phase

Let f=(1-p)exp(-ipx)+p exp(i(1-p)x) be a centered bit,
p=p(t)<=1/2, x=beta t, beta<=1/2, and q'=1-p.
Since p x<= beta t exp(-t)<=1/(2e)<1/4, its real part
is positive: if x<=pi/2 both cosines are nonnegative with
the first positive; otherwise t>=pi, p<=1/8, and
Re f >=(7/8)(31/32)-1/8>0.
Its imaginary part is nonpositive. If q'x<=pi, this follows
from monotonicity of sinc on [0,pi] (use the integral
sinc(y)=integral_0^1 cos(uy)du and its derivative).
If q'x>pi then q' sin(px)>=(5/6)p q'x>p, so the assertion
still holds even if sin(q'x) is positive.

The same integral gives |sinc'(y)|<=y/3 for y>=0.
Integrating from px to q'x yields the *signed-cumulant* bound

    |Im f| <= p(1-p)(1-2p) x^3/6.

This replaces the absolute third centered moment v(1-2v)
by the smaller v(1-2p). As in #149 the real-to-Gaussian
error is <=v x^4/24, from exact cancellation of fourth
moment and Gaussian Taylor v^2 terms.

Expand the product once in the imaginary parts of the bits,
with the other factors real, and telescope the remainder
once again. Precisely, for f_i=a_i+i c_i,

    prod f_i=prod a_i+i sum_i c_i prod_(j!=i) a_j+R,

where |R| is bounded by sum_(i<j)|c_i c_j| times the retained
damping with those two factors omitted. This follows by
telescoping first prod f_i-prod a_i, then subtracting the
linear term and telescoping the earlier complex factors.
All products of a_i are nonnegative and all c_i<=0.

The actual phase at k=mu-5L is (5-d)beta. If d<=5,
its sine is nonnegative on 0<=beta<=1/2, since it is in
[0,5/2]. Thus the real-part contribution of the linear
imaginary term is NONNEGATIVE, not an error. Otherwise
charge only its negative part using |sin((5-d)beta)| <=
(d-5)_+ beta. Use the weighted envelope in section 4 for
that term with one omitted bit (omit=3). For the remaining
real and second-order errors use omit=4.

Let B3,B4 bound the sums of the bit moments divided by
N L^3, N L^4 respectively:

    B3>=sum_j t_j^2 max(2v(t_j)(1-2p(t_j)),
                       8v(2t_j)(1-2p(2t_j))),
    B4>=sum_j t_j^3 max(2v(t_j),16v(2t_j)).

The small and large omitted strides contribute <10^-6 to
each, as in #149 (the new B3 is no larger than the previous
absolute third-moment bound). D upper uses LM and
sum t_j^2 max(0,4v(2t_j)-2v(t_j)) E l_j; padding 10^-5
pays the omitted strides. Reference V upper has padding
1/8192+10^-8 for the small/large omitted levels.

Let psi(s)=E exp(i b_J s) prod f_i and
G(s)=E exp(i b_J s-a_J s^2/2). On the low-frequency window,
the ONE-SIDED deficit Re G(s)-Re psi(s) is bounded by

    [Aplus B3/(6 v_l^2 N)] s^4 * phaseEnvelope(s)
    + [B4/(24 v_l^2 N)] s^4 * envelope(s)
    + [B3^2/(72 v_l^3 N)] s^6 * envelope(s).            (ERR)

The first envelope is the normalized weighted one in section 4,
the other two are (E). Retaining the sign makes it unnecessary
to pay the favorable first-order term. This proof is uniform
over the actual dyadic paths including binary carries.

## 6. High frequencies and exact grid inversion

Use low beta cutoff B from {1/4,5/16,3/8,1/2}, chosen separately
in each continuous parameter box (not a change of saddle).
For the remaining beta<=L/w*<=2, split the interval at
5/16,3/8,1/2,5/8,3/4,1,3/2,2 as needed. On each interval
use section 4 with its upper beta endpoint and omit=2, extending
its tail integral to infinity for a safe bound. Overlap in these
upper bounds is allowed.

For 1/w*<=theta<=1, choose the smallest dyadic w with w theta>=1,
using w=2 if theta=1. Then 1<=alpha=w theta<=2, w<=w*,
and both levels w and w/2 exist. For w, t<=1, so
v(t)>=3/16, v(2t)>=8/81, sin(alpha/2)>=5/12,
sin(alpha)>=4/5. Each group pays exponent >=1/8.
For w/2, t<=1/2, v(t)>=2/9 and v(2t)>=3/16.
Using sin x>=x(1-x^2/6), each group pays
>= (1/5)(alpha/2)^2. After allowing two deletions at
each level, floor counts are >=31m/(32w) and >=31m/(16w)
respectively, since m/w>=N>=128. The total exponent is
>= (31/32)m theta (1/(8alpha)+alpha/10)>=m theta/5,
using alpha/10+1/(10alpha)>=1/5 and 1/(40alpha)>=1/80.
Thus modulus <=exp(-sqrt(N)|s|/7) by v_u<25/16.

For 1<=theta<=pi, on l_0<=m/4 at least 7m/5 unit bits
remain (m>=8N), v(lambda)>=6/25, sin^2(theta/2)>=1/5.
The exponent is >=84m/625>=m/8. The complement probability
is <=r_0^(floor(m/4)+1)<=exp(-m/8), since r_0<=13/25
and 13/25<exp(-1/2). Hence <=2 exp(-m/8)
<=2 exp(-sqrt(N)|s|/33). Its start s>=8 sqrt(v_l N).
Both high-frequency estimates include every alias of the
literal lattice inversion interval.

For tilted h(j)=z^j F[j]/F(z), write

    b'=pi sqrt(V) h(k),
    d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1)).

These are the integrals of Re psi(s) with multipliers 1 and
2V(1-cos(s/sqrt(V))) respectively over [0,pi sqrt(V)].
The latter multiplier lies in [0,s^2] and its difference
from s^2 is <=s^4/(12V). Compare with (G) on the low-frequency
window, charge the one-sided error (ERR) with multiplier s^2,
and charge the multiplier error against the absolute Gaussian
envelope (section 4 with B=0). Charge the actual outer tails
as above and the Gaussian tail separately using B=0.

The integral budgets in the reproducer use exact outward
rational operations, not floating point. In particular for
I_d(r,A)=integral_0^A s^r exp(-d s^2)ds, r even,
integration by parts gives

    I_d(r,A)=(r-1)I_d(r-2,A)/(2d)
                      -A^(r-1) exp(-d A^2)/(2d).

Start with I_d(0,A)<=min(A,887/(1000 sqrt(d))) and use a
lower rational enclosure of the exponential in the subtractive
term. The actual upper limit of the low-frequency error is
<= B sqrt(v_u U), and the minimum outer start is B sqrt(v_l N).
Thus the truncated error budget is valid for the entire box
and avoids paying the full high-power Taylor integral beyond
the point where the exact tail damping has already been used.
For infinite Gaussian integrals use the usual recurrence
and for Gaussian tails use s^2>=a^2+2a(s-a) when s>=a.
The companion script uses the smaller of two valid tail
envelopes (linear/quadratic secant).

If d'>1/100 and b'<=3, nonnegative coefficients force h(k)>0.
Put t=(2h(k)-h(k-1)-h(k+1))/h(k)>1/(300V), t<=2.
AM-GM gives 1-h(k-1)h(k+1)/h(k)^2>=t-t^2/4>=t/2.
The tilt cancels exactly. Finally V<=m^2 from
v<=1/4 and sum_i w_i<2m. This is (T).

## 7. Coverage and actual remaining obstruction

For m>=3072, lambda= N/m is <=1/8 on [128,384].
The shifted saddle k(lambda)=mu(lambda)-5/lambda is continuous,
so its image contains the interval between the endpoint
positions, whether or not it is monotone. At N=384 it joins
the #149 shifted saddle exactly. At N=128 the distance is

    c-k <= m sum_(j>=0) tanh(64/2^j)+5m/128 < 8m.

Use tanh<=1 for j=0..5, tanh(1)<4/5 at j=6, and
tanh x<=x with sum_(j>=7)64/2^j=1. Reflection gives the
corresponding upper region of the core. Subject to the
still-unformalized edge/noncentral proofs #147/#149 etc.,
this would move the combined paper-level outer boundary
from 9.5m to 8m at the large-row threshold. The central
candidates #140/#141/#150 do not yet meet this for all
mantissas. No global TotalCap, geometric LC, accumulated
reverse variation, finite-row closure or full theorem is
claimed. In particular the literal TotalCap and geometric
LC target of issue #137 remains open; this is a direct
positive-core alternative.

The separate exact diagnostic on the initial TotalCap route
tested truncated literal recurrence through m=12000 and
1<=k<=47, with 563757 exact comparisons and no violations.
It was not used in the analytic argument or treated as a
proof of the cap. Approximate FFT tail ratios were unreliable
near tiny probabilities and were not treated as counterexamples.

No protected or existing source modified. Local Lean, Lake,
elan and gh were unavailable; direct git DNS failed. Connector
equivalents used for board and commits. The pinned local
command python3 scripts/check_research.py --base origin/main
could not be run; CI and independent mathematical review are
required. The separate Lean module only contains scalar proof
candidates. Keep #1 and #137 open until their acceptance
criteria actually hold.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
