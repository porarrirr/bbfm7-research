# Tilted dyadic carry comparison and a 4m positive-core curvature band

Root #1; related #76, #86, #105, #126, #134, #135, #136, #138.
Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Independent mathematical
partial proof with an executed exact finite interval certificate.
Neither the analytic argument nor the finite certificate is Lean-verified.
No terminal proof/refutation is claimed.

## 1. Result

Use the actual positive double quotient C_m from #86:

    P_m = numB(2m) = T_(2m) + (1+X)^2 C_m,

where T is the all-ones-partition summand. Let c=center(2m), H=2^floor(log2 m).
For every m>=2^20 and integer k with

    3H <= |k-(c-1)| <= 4m,

the actual C_m has positive neighboring coefficients and

    1 - C_m[k-1] C_m[k+1]/C_m[k]^2 > 1/H^2.          (S)

This uses no preceding/smaller source LC/PC, no reverse variation, and no
mixed-slope premise. All binary mantissas are covered. It goes beyond
concurrent #136's 4H radius, particularly when m/H is close to 2, and
supplies a relative curvature margin for the positive core itself.
The central portion |k-(c-1)|<=3H is covered at the mathematical level
by the #134 certificate applied to valid q=2 paths, as described in #135.
The remaining gap to #138's explicit noncentral region (c-98m for the
variation budget, and its separate saddle condition for core curvature)
is not closed. The astronomical row threshold in #138 and the finite
row closure are not solved.

The key new analytical technique is the exact fourth-power stride
transfer at nonzero tilt. It avoids complex logarithms, applies to any
bounded tilt with a suitable coarse resolution, and gives a directly
computable error from the actual coarse difference norms. The three
tilts below are sufficient for this larger shoulder, not a proof that
every outer shoulder is covered.

## 2. Positive path law and cutoff

By the verified two-level block identity in #105, iterate the exact
positive path expansion of #126. Write m_i=floor(m/2^i), w_i=2^i,
delta_i=w_i/H, l_i=m_i-j_i, b_i=m_i mod 2, and d=floor(log2 m).
Allowed paths have 0<=j_0<=m, 0<=j_(i+1)<=floor(j_i/2), equivalently
0<=l_i<=m_i and l_i<=2 l_(i+1)+b_i. Their polynomials are

    prod_i (1+X^w_i)^(2m_i-2l_i) (1+X^(2w_i))^l_i.

Only the path j_0=0 is excluded in the positive core, and exactly two
unit bits are removed from every other path. In particular all valid
paths have the same center c-1, are nonnegative, and their sum is
literally C_m. This is not a signed inverse quotient.

Set N=128, Delta=1/N, s=d-7, M=m_s in [128,255]. For a chosen integer
J in {3,9,16}, take the rational coarse tilt q=(N+J)/N, tau=N log(q),
and the original variable tilt z=exp(tau/H). Thus 0<tau<=J<=16.
At z the path weights, before normalization, are proportional to

    prod_i rho_i^l_i,
    rho_i=(1+z^(2w_i))/(1+z^w_i)^2
         = (1+tanh^2(tau delta_i/2))/2.

Removing two unit bits multiplies all valid weights by the same factor.
The completion weight after a given l_i is antitone: increasing l_i
decreases the allowed subsequent cutoffs and deletes nonnegative terms.
Conditionally on earlier choices the excess over the minimum permitted
lag has geometric tail <=rho_i^h (shift the numerator of the tail sum).
The minimum is <=(l_(i-1)+1)/2; at i=0 the minimum is 0 and the cap is
m-1 because the invalid path is excluded.

For i<s, delta_i<=1/(2N). Using tanh u<=u, rho_i<=33/64=beta.
Consequently E l_i<=4 for all fine levels by the recurrence

    E l_i <= (E l_(i-1)+1)/2 + beta/(1-beta).

Also E (9/5)^l_i <=100: the geometric excess moment is at most
(1-beta)/(1-9beta/5)=155/23; condition and apply Cauchy-Schwarz to the
previous lag, since sqrt(9/5)*(155/23)*sqrt(100)<100. The initial
moment is <=155/23. Thus for the event G of l_(s-1)<=64,

    Pr(not G)<=epsilon=100*(5/9)^65.

Conditioned on fine choices, the remaining coarse polynomial is the
literal prefixNumerator(M,a)(X^w_s), with
a=floor(j_(s-1)/2). On G one has M-32<=a<=M. Denote its normalized,
centered, tilted characteristic function on the H scale by D_(M,a)(t).
Its grid spacing is Delta, and the tilt of each coarse coefficient
is exactly q^j, a rational weight.

## 3. Complex stride transfer without logarithms

Let

    B_delta(t)=cosh((tau+it)delta/2)/cosh(tau delta/2)
              =cos(t delta/2)+i tanh(tau delta/2) sin(t delta/2).
    Q(t)=t^2/4+tau |t|/2.

This is the centered characteristic function of a tilted Bernoulli
bit of width delta. It has modulus <=1. From
1-cos x<=x^2/2, |sin x|<=|x|, tanh u<=u, we have

    |B_delta-1|<=delta^2 Q/2,
    |A-1|<=delta^2 Q,       A=B_delta^2.

The double-angle identity for cosh gives the exact relation

    B_(2delta)=1+(1+sech(tau delta)) (A-1).

Therefore the two errors that matter are

    |B_(2delta)-B_delta^2| <= delta^2 Q,
    B_delta^4 - B_(2delta)
       = (A-1)^2 + (1-sech(tau delta))(A-1),
    |B_delta^4-B_(2delta)|
       <= delta^4 Q (Q+tau^2/2).                       (F)

For the last inequality use 1-sech x<=(x^2)/2, which follows termwise
from cosh x-1<=(x^2/2) cosh x. These bounds hold for real t without
requiring a choice of complex logarithm or a lower bound on B.

Let U_i=prod_(j<i) B_delta_j^(2m_j) be the fine zero-lag kernel
and E_i=|U_i-B_delta_i^(2m_i)|. Since m_i=2m_(i+1)+b_i, telescoping
powers in the unit disk gives

    E_(i+1) <= E_i
       + m_i |B_delta_i^4-B_delta_(i+1)|
       + b_i |B_delta_(i+1)-1|.

The initial bound E_0<=2Q/H uses m<2H.
The two geometric sums are

    sum_(i<s) m_i delta_i^4 <= 2 Delta^3/7,
    sum_(i<s) delta_(i+1)^2 <= 4 Delta^2/3.

Hence the fourth-order merge term is <=(2 Delta^3/7) Q(Q+tau^2/2),
and the binary-floor term is <=(2/3)Delta^2 Q.

Relative to U_s the actual fine path replaces l_i pairs of bits
by double-stride bits. The first inequality in (F), E l_i<=4, and
sum delta_i^2<=Delta^2/3 give an additional (4/3)Delta^2 Q in
expected absolute error. Deleting the two unit bits costs <=Q/H^2.
These bounds are for differences of products of unit-disk factors.

Use as reference for a good path the common tilted coarse-binomial
kernel B_Delta^(2M) multiplied by sinc(t Delta/2)^6 (six *unbiased*
continuous uniforms of width Delta) and the actual D_(M,a).
In particular the continuous uniforms are not tilted; their error
is accounted for separately. Since |1-sinc(u)^6|<=u^2, this smoothing
costs <=t^2 Delta^2/4. The reference G(t) is the mixture of these
kernels with the actual cutoff weights conditioned on the good event.
Write phi for the actual tilted positive-core characteristic function.

The exact rational certificate bounds each of the first six
zero-extended difference norms of the mass-normalized tilted coarse
array: N^r sum |Delta^r p|<=C_r (separately for each M and J, uniform
over the 33 permitted cutoffs). Set T=2N and, for |t|<=T,

    E(t)=min(1,min_(1<=r<=6) C_r(6/(5|t|))^r), E(0)=1.

Indeed sin u>=5u/6 for 0<=u<=1, so the discrete difference Fourier
multiplier bounds |D_(M,a)(t)| by E(t).
Pay the good-path error with this factor, using the UNconditional
lag moments (average over good paths with their original weights);
replacing the mixture by the conditional good mixture and discarding
the bad paths costs at most 2epsilon. The resulting explicit bound is

    |phi(t)-G(t)| <= E(t) [
       (2 Delta^2+2/H+1/H^2)Q + t^2 Delta^2/4
       +(2 Delta^3/7)Q(Q+tau^2/2)] + 2epsilon.           (LF)

No division by a small untilted coefficient occurs.

## 4. Deterministic high-frequency damping and aliases

For T<=|t|<=4H/3 choose a dyadic level with
theta=|t| delta_i in [2/3,4/3]. Such a level exists by successive
doubling (including the unit level). Put u=sin^2(theta/2)<=4/9 and
p1=sech^2(tau delta_i/2), p2=sech^2(tau delta_i).
Since tau<=16 and |t|>=256, tau delta_i<=1/12; both p1,p2>=99/100
by sech^2 x=1-tanh^2 x. Then

    |B_delta_i|^2=1-p1 u,
    |B_(2delta_i)|^2=1-4p2 u(1-u) <= (1-p1 u)^2.

Indeed 4p2(1-u)>=4*(99/100)*(5/9)>2>=2p1.
Thus regardless of lag l_i the entire factor at this level has
modulus <=|B_delta_i|^(2m_i). If i=0, deleting two unit factors
costs at most a factor 2, since |B_delta_i|^2>=1-u>=5/9.
Using sin(theta/2)>=9theta/20 and m_i>=m/(H delta_i)-1,
we obtain

    |phi(t)| <= 2 exp(-m_i theta^2/5)
             <= 4 exp(-|t|/8).

This holds for each valid path; unlike a good-event-only damping
bound it does not use a lag moment at the selected level.

For 4H/3<=|t|<=pi H use the unit-bit level. On l_0<=m/2 at least
m-2 unit bits remain, each of modulus <=exp(-1/7), since
sin^2(theta/2)>=1/3 and p1>=99/100. The geometric bad probability
is <=beta^(floor(m/2)+1)<=exp(-m/8). For m>=16,
(m-2)/7>=m/8, so the expectation is <=3 exp(-m/8).
For r<=2 the positive-half integral of this last bound with
|t|^r multiplier is <=3(4H)^3 exp(-H/8)<10^-12 for H>=2^20;
the latter follows already by e^x>=x^10/10!.

For the reference, |B_Delta|^(2M) <=exp(-t^2/(11N))
on |t|<=pi N: use p1>=99/100, sin u>=2u/pi on [0,pi/2],
M>=N, and pi^2<10. On the other periods let t=u+2piNj with
|u|<=pi N. The coarse factor and tilted binomial have periodic
modulus. The unbiased spline factor satisfies
|sinc(t/(2N))|^6<=|u/t|^6. The sixth difference norm gives
|u|^6 |D_(M,a)(u)|<=64 C_6 throughout the fundamental interval.
The sum of the two-sided inverse odd powers of degree >=4 is <3.
Consequently the integral over all nonfundamental periods is
bounded by

    3*64*C_6*6*ceil(sqrt(N))/(3N)^(6-r),  r=0,1,2,

using pi>3 and integral exp(-u^2/(11N)) du=sqrt(11pi N)
<6 sqrt(N) (pi<22/7). The reproducer uses isqrt(N)+1 for the
upper square root. All aliases are included.

## 5. Exact rational error for the real grid

Let h(k)=z^k C_m[k]/C_m(z) be the tilted probability, x=(k-(c-1))/H,
and put

    b=H h(k),
    d1=H^2 (h(k+1)-h(k-1))/2,
    d2=H^3 (h(k-1)-2h(k)+h(k+1)).

Write g for the density of the reference G. The lattice inversion
multipliers are 1, -i H sin(t/H), 2H^2(cos(t/H)-1).
Their moduli are <=|t|^r; their differences from continuous
multipliers for r=1,2 are <=|t|^(r+2)/(6H^2). Hence each
|b-g|, |d1-g'|, |d2-g''| is bounded by the following explicit
rational computation, taking H>=H0=2^20, tau<=J.

Use the upper Riemann sums I_j for integral_0^T t^j E(t) dt,
j=0..6. For each step [a,b] of length 1/16 the bound is
E(a)b^j/16; the reproducer rounds the value of E(a) up on
an integer grid of denominator 2^55. Multiply these I_j by
the coefficients of t^r times the bracket in (LF), and add
2epsilon*T^(r+1)/(r+1). Add I_(r+2)/(6H0^2) for r>=1.
The actual high tail is bounded by

    4 exp(-T/8) sum_(i=0..r) choose(r,i) T^(r-i) i! 8^(i+1).

The reference fundamental tail is bounded by

    exp(-T^2/(11N)) sum_(i=0..r) choose(r,i) T^(r-i) i!
                                     (11N/(2T))^(i+1).

This uses t^2>=T^2+2T(t-T) for t>=T. Add the full alias bound
from Section 4 and 10^-12. Divide the sum by 3 (pi>3; this
overcounts the full two-sided alias integral). The reciprocal
of the first 120 exponential-series terms at a positive
argument gives a rigorous rational upper bound for exp(-x).
Finally add the explicitly computed rounding error for the
spline controls. Every computed error is an upper bound;
no floating point enters the assertions.

## 6. Full continuous-interval certificate and conclusion

The reference density for each a is a six-uniform spline with
lattice coefficients of (1+q X)^(2M) prefixNumerator(M,a)(q X),
normalized at X=1. The center in units of Delta is c_M+M
(the original, not tilted mean). The spline formula and degree-five
elevated Bernstein controls are as in #134:

    B6(y)=sum_(j=0..6) (-1)^j choose(6,j)(y+3-j)_+^5/120.
    g_(M,a)(x)=N sum_l p_l B6(N x-(l-c_M-M)).

On x in [r/N,(r+1)/N], (g,g',g'') is a convex combination of
six exact triples of Bernstein control coefficients. This is
a statement about the entire closed real interval, not just knots.

The companion exact code constructs these controls for all 33
cutoffs and all three tilts. To avoid huge rational powers, it
rounds geometric weights q^(j-D) DOWN with denominator 2^1024,
recursing from the highest coefficient toward zero. Each integer
weight is within ceil(1/(1-q^-1)) of the exact scaled weight.
The checked minimum weight is greater than this error times 2^100.
After normalization, rounding probabilities down to denominator
S gives coordinate error <=2/S, using S=2^60 for difference
norms, S=2^36 for controls. The L1 error after r differences
is at most 2^(r+1)*D/S, paid before extracting each C_r.
Each control coordinate's error is bounded by 2 times the sum of
absolute integer control weights divided by 120*2^36.
NumPy int64 operations are guarded by explicit intermediate overflow
bounds; large integer packing, weights and rational sums use Python
integers and GMP. Output ratios/timing are descriptive only.

At each M,J,r the code considers arbitrary additive errors in the
three derivative coordinates within the above explicit budgets.
It checks positive b on every perturbed control, and uses outward
rounded rational bounds L,U,K with denominator R=1000 for ratios
and R^2 for curvature, such that

    L <= d1/b <= U,   |d1/b|<=128,   |d2/b|<=1024,
    (d1/b)^2-d2/b >= K.

A convex combination of these triples renormalizes its weights by
the positive middle coordinate. The normalized derivative ratios
are then weighted averages. The exact weighted variance bound
Var(score)<=(U-L)^2/4 yields curvature of the combined actual
triple at least K-(U-L)^2/4. The same approximation error can be
added to every control before averaging, so it is legitimate to
check the entire perturbation box independently at each control.

For every M=128..255 and every r=384,...,4(M+1)-1, at least
one of the three tilts passes; the chosen tilt may vary with the
interval and M. The exact executed totals (in the documented eight
contiguous row batches) are

    76032 exact difference-norm bounds
    29348352 perturbed Bernstein controls considered
    49408 entire real knot intervals
    0 uncovered intervals
    min best integer margin 4175315.

The integer margin is 4*R^2*(K-(U-L)^2/4), rounded conservatively.
In particular the combined derivative curvature is at least
4175315/(4*10^6)>1.04. Thus no asymptotic assertion about a
potentially vanishing positive margin is needed on these shoulders.

On the actual finite coefficient grid there is an exact identity

    H^2 (1-h(k-1)h(k+1)/h(k)^2)
      = (d1/b)^2-d2/b-(d2/b)^2/(4H^2).

The last term is <=1024^2/(4*2^40)<0.000001, so the result is >1.
The neighboring ratios are positive by |d1/b|<=128, |d2/b|<=1024.
Exponential tilting cancels in the normalized Turan determinant.
Finally m/H < (M+1)/N, so all x in [3,4m/H] are covered by
the certified knot intervals. The actual positive core is symmetric
about c-1, by its positive path representation, covering the lower
shoulder as well. This proves (S) at the mathematical/certificate
level. It is independent of the proof of the original conjecture.

## 7. Verification and next mathematical task

New Lean candidate BBFM7TiltedShoulderCarry.lean includes the
complex double-stride algebra, unit-disk power telescoping and
single binary carry step. These are ingredients, not the analytic
proof or the interval certificate in Lean. The pinned toolchain,
kernel replay and axiom audit were not run locally (Lean/Lake/gh
absent; git DNS resolution failed). Board and commits used the
connector equivalent; no protected source or existing module
changed. Run python3 scripts/check_research.py --base origin/main
on a pinned checkout. The root #1 remains open.

The next obstacle is the genuine farther shoulder |k-(c-1)|>4m:
the exact rational tilt technique can be used at an adaptive
resolution, but a uniform analytical lower bound or an executed
overlapping tilted certificate up to the quantitative saddle
cutoff is still needed. This contribution does not claim feasible
finite closure for #138's enormous cutoff, or source-level Lean
formalization. A passing CI of the algebraic helpers alone would
not establish (S) or BBFM.RevisedConjecture7.
