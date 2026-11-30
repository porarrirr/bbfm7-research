# Tilted spline certificate for the next central shoulder (3H to 4H)

Refs #1, #35, #76, #105, #126, #131, #133, #134, #135. Base
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Mathematical partial proof
candidate and exact finite arithmetic evidence, not a Lean-verified terminal
result. The present approach was changed after #134 appeared: rather than
reprove its inner central band using a chord margin, introduce a real tilt
into its exact path/spline comparison. No proof of the independent unweighted
mixed-slope inequality on this shoulder is claimed. In particular the
previous reported counterexample at (2458,14) was corrected in #135.

## 1. Statement

Write P=numB(2m), A=jump(m-1)*numB(2(m-1)),
B=(1+X)^(2m)*(numB m)(X^2), c=center(2m), H=2^floor(log2 m).
For every m>=2^14, for F=P,A,B and q=0,1,2, let f_j=[X^j]F/(1+X)^q
as a formal series. The result of the following mathematical argument is

    3H <= c-q/2-k <= 4H
    => f_(k-1),f_k,f_(k+1)>0,
       1-f_(k-1)f_(k+1)/f_k^2 > 1/(200 H^2),
       strict PowerConcaveAt(p) for every real p>=20000.

For P and q=1 this is the literal corrected first residual: the correction
in residual_identity starts at index c and all three indices are <c.
For P and q=0 this is the original source, including every dyadic carry.
Reflection gives the upper shoulder for the literal source and first
residual. The formal q=2 statement need not be identified with the literal
second residual here. In particular this bypasses the independent mixed
slope condition at these indices, and the inverse-variation premise for
the residual PC step. No preceding-source or smaller-source PC is assumed.

Combined at the mathematical level with #134, direct source and first
residual PC at the required parameters now cover the central radius 4H
(rather than 3H), for every m>=2^14. This is an all-size expansion of the
non-Gaussian shoulder, not a finite enlargement of the n certificate.
The noncentral cutoff D in #126/#131/#133 remains existential and is not
known to meet 4H. The global reverse variation implication below uses the
unformalized global absolute variation bound of #133.

## 2. Actual tilted path law and lag moment

Use the exact all-depth expansion obtained from the verified #105
MarkedPairs.sourceBlock_twoLevel and prefixNumerator_eq_blocks,
as in #126/#134. Put m_i=floor(m/2^i), l_i=m_i-j_i, d=floor(log2 m).
The summands are

    product_i (1+X^(2^i))^(2j_i) (1+X^(2^(i+1)))^l_i,
    0<=j_0<=m, 0<=j_i<=floor(j_(i-1)/2).

All have degree 2c. A is the class j_0<m and B the class j_0=m.
Let N=128, Delta=1/N, s=d-7, M=m_s in [128,255], delta_i=2^i/H.
Use tau=N*log(33/32), 0<tau<=4, and the lower-half tilt z=exp(-tau/H).
For centered bits of scaled stride delta write

    T(a,b)=cosh(a+i*b)/cosh(a), a=-tau*delta/2, b=t*delta/2.

A path has positive tilted probability proportional to product_i rho_i^l_i,
rho_i=(1+tanh(tau*delta_i/2)^2)/2. For the fine levels i<s,
rho_i<=alpha=501/1000, because delta_i<=1/256 and tanh v<=v.
Later completion weights are antitone in the incoming lag: increasing the
lag only removes admissible completions. Thus the conditional excess over
the minimal permitted lag has tail <=alpha^h at h>=0. The next minimal lag
is <=(l_prev+1)/2. At level zero, the minimum is 0 in P, 1 in A, and B
fixes lag zero. These are actual tilted weights within each class.

Put G(r)=(1-alpha)/(1-alpha*r), 1<=r<1/alpha. For every fine level,

    E r^l_i <= G(r)^3,       E l_i <= 31/10.             (MG)

For the excess the moment is at most G(r) by summing the geometric tails.
Initially even r G(r)<=G(r)^3: r(1-alpha*r)^2 is decreasing in the relevant
interval. In the induction, with u=sqrt(r), it suffices to prove

    u(1-alpha)(1-alpha*u^2)^2 <= (1-alpha*u)^3.

At alpha=1/2 this follows from (2-u)^3-u(2-u^2)^2
=(u-1)^2(8-u^3-2u^2)>=0, as in #134. For alpha>=1/2 the logarithmic
derivative in alpha of the quotient left/right is
(u-1)/((1-alpha*u)(1-alpha))
-2u(u-1)/((1-alpha*u^2)(1-alpha*u)), nonpositive because
1-alpha*u^2<=2u(1-alpha). This proves the induction. Differentiating
at 1 gives the stated first moment bound, since 3alpha/(1-alpha)<3.1.

The good event l_(s-1)<=64 has complement probability
eps<=G(19/10)^3*(10/19)^65<10^-15, exact scalar check. Conditional on
a good fine path, the remaining coarse polynomial is prefixNumerator(M,a)
with a=floor(j_(s-1)/2) in [M-32,M]. Its scaled centered tilted
characteristic function is C_(M,a)(t), with coefficient tilt 32/33.
The upper-tilted versions at 33/32 are exact reflections, and are the
ones used in the finite certificate. Every good path has j_0>=1 since
j_0=0 would imply l_(s-1)=m_(s-1)>=256.

## 3. Reference and certified coarse Fourier envelope

The common reference fine factor is

    K(t)=T(-tau*Delta/2,t*Delta/2)^(2M) sinc(t*Delta/2)^6.

Let Gref be the convex combination of K(t)*C_(M,a)(t) with the ACTUAL
conditional coarse cutoff weights on the good event. It is a positive
continuous six-uniform spline of a tilted coarse binomial convolution.
We do not replace or estimate its mixing weights. The reference has
the same deterministic centering as the fine path, after removal of q
unit bits when applicable.

For the normalized tilted coarse coefficient array p of each of the
4224 actual prefix polynomials, the exact arithmetic reproducer checks

    N^r ||difference^r p||_1 <= C_r, r=1..6,
    (C_1,...,C_6)=(8/5,4,12,45,200,1000).

Zero padding is used for every difference. Consequently for |t|<=256,

    |C_(M,a)(t)|<=E(t)=min(1,min_(r=1..6) C_r*(6/(5|t|))^r),

since sin y>=5y/6 for 0<=y<=1. At zero set E=1.
The estimate applies uniformly to the convex mixture. The fixed-point
rational weight floor(10^60*(33/32)^j) has relative error <=10^-60;
normalization changes the exact tilted array in l1 by <=2*10^-60.
This is explicitly charged in each difference norm by 2*(2N)^r/10^60.

## 4. Tilted low-frequency error (the new comparison)

Let phi_q(t) be the average characteristic function of the valid paths
with q unit bits removed, using the ORIGINAL F-tilted path weights
(no renormalization over valid paths). For q=0 all paths are valid.
For q>0 validity means j_0>=1. The fine bit factor is T above. It satisfies

    T(2a,2b)-T(a,b)^2 = (T(a,b)^2-1)/cosh(2a),
    |T(a,b)^2-1| <= (1+a^2)b^2+2|a*b|,
    |T(a,b)-1| <= b^2/2+|a*b|.

The first follows from the double-angle identity, the others from
T=cos b+i tanh(a)sin b. All normalized characteristic factors have
modulus <=1. Thus replacing all lags by zero in the fine kernel,
telescoping factors with the coarse factor retained, costs at most

    E(t) Delta^2 [(26/100)t^2+(52/100)tau|t|],

using (MG) and sum_(i<s)delta_i^2<=Delta^2/3, |a|<=1/128.
Removing q<=2 unit factors changes the product by at most
E(t)[t^2/(4H^2)+tau|t|/(2H^2)]. This is a comparison of products
without division by a characteristic factor which could be zero.

To compare the zero-lag fine kernel to the coarse binomial kernel, use
the analytic logarithm L(v)=log cosh(v) on |Im v|<=1,
|Re v|<=1/64. Here |cosh v|>=cos(Im v)>=1/2 and
|sinh v|<=cosh(1/64)|v|, hence |tanh v|<=(21/10)|v|.
Integrate the identity (tanh v-v)'=-tanh^2(v) along the line from 0
to v; then integrate vertically from a to a+i*b to obtain

    |L(a+i*b)-L(a) - (i*a*b-b^2/2)|
      <= (3/8)*((|a|+|b|)^4-|a|^4).

All real parts of the normalized factor logarithms are nonpositive;
the complex exponential is 1-Lipschitz along a segment in that half
plane by integrating its derivative.

The quadratic log terms differ by at most
(tau|t|/2+t^2/4)(Delta^2+2/H), because
|sum_(i<s)m_i delta_i^2 - M Delta^2|<=Delta^2+2/H.
The latter follows directly by writing m_i=floor(m/2^i),
sum delta_i=Delta-1/H, sum delta_i^2<=Delta^2/3, and
M Delta<=m/H<(M+1)Delta. The sum of the two fourth-order
error budgets is <=(3/28)*Delta^3*((tau+|t|)^4-tau^4):
sum_(i<s)m_i delta_i^4<=2 Delta^3/7 and M Delta^4<=2 Delta^3.
The six un-tilted uniform sinc factors cost at most (3/10)t^2 Delta^2
from 0<=-log sinc b<=b^2/5 when |b|<=1.

Combining, including discarded/re-normalized bad mass <=2eps,
for |t|<=T0=256 we obtain the explicit inequality

    |phi_q(t)-Gref(t)| <= E(t) Lpoly(|t|)+2eps,
    Lpoly(t) =
        Delta^2 ((26/100)t^2+(52/100)tau*t)
      + (tau*t/2+t^2/4)(Delta^2+2/H)
      + (3/10)t^2 Delta^2 + t^2/(4H^2)+tau*t/(2H^2)
      + (3/28)Delta^3((tau+t)^4-tau^4).

Every term increases with tau in [0,4]. All bounds are independent
of m, apart from the displayed H, and apply to the actual path class.

## 5. High-frequency, alias and invalid-series payment

For T0<=|t|<=4H/3 choose a dyadic fine stride delta_i with
2/3<=theta=|t|delta_i<=4/3 (exists since T0*delta_s=2).
Put b=|T(-tau*delta_i/2,theta/2)|. Then b>=7/9 and
log b<=-theta^2/10, using sin y>=25y/27 for 0<=y<=2/3 and
cosh(1/128)<=1001/1000. The product modulus on a valid path is
at most b^(2m_i-2l_i-q). By (MG) its expectation is at most
b^(2m_i-q)*G(81/49)^3. Since m_i>=m/(H delta_i)-1,
this is <=100 exp(-|t|/8) (the bounded exponent error is <log 3,
and 3 G(81/49)^3<100 is checked). For 4H/3<=|t|<=pi H use the
unit stride: b is bounded above by its value b0 at theta=4/3,
with b0>=7/9. Since sin^2(2/3)/cosh^2(1/128)>=3/8,
log b0<=-(3/8+(3/8)^2/2)/2=-57/256.
This also gives 100 exp(-|t|/8) throughout this interval.

On the fundamental reference interval |t|<=pi N, the tilted
binomial kernel obeys |K(t)|<=exp(-t^2/(11N)) from
sin y>=2y/pi for y<=pi/2 and pi^2 cosh^2(1/64)<11.
For |t|>=256 within that interval the exponent is >=46+(|t|-256)/3.
In the other periods write t=u+2pi N j, |u|<=pi N, j!=0.
The sinc factor costs <=|u/t|^6; the sixth difference norm gives
|u|^6|C(u)|<=1000*(pi/2)^6<=17000. The Gaussian integral is <67
and the sum of two-sided odd inverse powers >=4 is <3. Thus all
reference aliases contribute at most
3*17000*67/384^(6-r) to the integral weighted by |t|^r, r=0,1,2.

For q>0 the invalid paths j_0=0 have original tilted mass
<=alpha^(m-1), by the first conditional tail. Because the lower tilt
z<1, the normalized absolute coefficient of their formal quotient
at nonnegative k is <=(1+z)^q (k+1)^(q-1) alpha^(m-1).
For the triples in this shoulder k<=2c+1<=2m^2+1. After multiplication
by H^(r+1), even the second difference multiplier costs at most
128*m^5*alpha^(m-1)<10^-12 for m>=128. (The bound decreases from
that point.) This covers the invalid signed coefficient contribution
without any assertion of positivity of its formal quotient.
For the literal first residual the correction at index c cannot affect
the three indices below c, so no signed central correction is needed.

## 6. Exact scalar and continuous-interval closing certificate

Let h_j=z^j f_j/(F(z)/(1+z)^q), x=(k-(c-q/2))/H, and
b=H h_k, d1=H^2(h_(k+1)-h_(k-1))/2,
d2=H^3(h_(k+1)-2h_k+h_(k-1)).
Let g be the continuous density with characteristic function Gref.
Fourier inversion with multipliers 1,-iH sin(t/H),
2H^2(cos(t/H)-1) gives the three comparisons to g,g',g''.
On the low interval the respective multiplier errors (for orders 1,2)
are bounded by |t|^(r+2)/(6H^2). Use the Riemann upper sum of
t^j E(t) on mesh 1/64 from 0 to 256, rounding each summand upward on
denominator 10^12. Integrate Lpoly with tau=4, H=2^14 and add
2eps, the actual Fourier tail, reference fundamental tail, all aliases,
and multiplier error. Divide by 3 (pi>3; this overcounts the two-sided
alias term) and add 10^-12 for invalid coefficients.

The exact scalar reproducer gives upper bounds (decimal displays rounded up)

    0.002071453, 0.007978729, 0.057784251

for the three respective errors. These are strictly smaller, even with
an extra 10^-15 for control rounding, than

    ERR=(1/400, 1/100, 7/100).

The reference spline is the six-uniform B-spline of #134; here its coarse
array is the exact coefficients of (1+X)^(2M)*prefixNumerator(M,a),
tilted at 33/32 and mass-normalized for the reflected positive shoulder.
The degree-five Bernstein formula and its derivative/elevation identities
are exactly those of #134 Section 7, and are reproduced in the code.
This is an entire-interval certificate: for x in [r/N,(r+1)/N],
the value and derivatives are one convex combination of six control
triples; the arbitrary coarse cutoff mixture is another convex combination.
The rounded coarse probabilities have pointwise rounding <=10^-30
in addition to <=2*10^-60 l1 tilt error. The sum of absolute spline
control weights in each coordinate (including N scaling and /120)
bounds the resulting error by <10^-15.

For each M=128..255 and r=384..511, take every a=M-32..M and all
six control triples, with arbitrary additive errors bounded by ERR.
The rational outward-rounded certificate establishes:
b_i>9/100, |s_i|=|-d1_i/b_i|<=5, |y_i|=|d2_i/b_i|<=17,
and common L,U,K with

    L<=s_i<=U, s_i^2-y_i>=K, K-(U-L)^2/4>=1/100.

The margin has **one**, not nine, times the squared interval width:
we seek direct curvature of the actual mixture, not the independent
unweighted mixed-slope sufficient condition. For a convex mixture of
positive middle coordinates, reweight by these coordinates. Then the
combined s^2-y is the mean of individual s_i^2-y_i minus their variance,
and variance<= (U-L)^2/4. Applying to the perturbed controls is legitimate:
the actual error triple can be added identically to every reference control
in the convex combination. Reflection only changes the first-derivative
sign.

Executed integer/rational diagnostics over all 128 coarse rows in chunks:
25,344 difference norm comparisons, 3,244,032 perturbed control comparisons,
16,384 interval checks, zero interval-margin violations. The run for
224..255 reached 248 before its process timeout; 248..255 was executed
again to completion. Thus all rows are covered (counts here count unique
cases). The smallest observed integer margin 4*cur-(upper-lower)^2
was 927056647 at M=224, r=384 (scale 10^5); this exceeds 4*10^10/100.
Max absolute score bound 489446/10^5, max second ratio bound 1624710/10^5,
and minimum b lower bound >0.0927. These are exact computation results,
not a Lean-certified finite verification.

For the actual tilted grid ratios u'=h_(k-1)/h_k, v'=h_(k+1)/h_k,

    u'=1-d1/(H b)+d2/(2H^2 b),
    v'=1+d1/(H b)+d2/(2H^2 b),
    H^2(1-u'v')=(d1/b)^2-d2/b-(d2/b)^2/(4H^2).

Consequently both ratios are positive and the last expression is
>=1/100-17^2/(4H^2)>1/200 for H>=2^14. Untilting gives u=z*u', v=v'/z,
so the product and Turan margin are unchanged. Since tau<=4 and H>=2^14,
|1-u|,|v-1|<=10/H (use exp(4/H)<=1/(1-4/H) and the ratio bounds).
Thus (1-u)(v-1)<=100/H^2 < p(1-u*v) for p>=20000. This is precisely
strict PC at the stated parameter. For the original and first residual
required doubled-PC parameters, p>=4m-1 is sufficient. This proves the
mathematical statement in Section 1.

## 7. Actual accumulated negative variation on the new shoulder

For q=0 in P, the middle coefficient also has the UNTILTED lower bound

    H P[k]/W >= (9/100) exp(-16),  W=P(1),

because P(z)/P(1)>=z^c by symmetry and Jensen, and c-k<=4H.
Here the literal corrected numerator coefficients agree with P at
the three indices. Put p=4m+2 and g_k=polyGap(p,(1+X)*residual(2m)) k.
The exact rational gap identity of #131 gives

    g_k/P[k] =
      (1-u*v)/((1+u)*(1+v))
      - (1/(4m))*(u(1-u)^2/(1+u)^3+v(1-v)^2/(1+v)^3).

The first term exceeds 1/(1800 H^2) since both ratios are positive
and <=1+10/H<2. The subtraction is <=50/(m H^2), using
x/(1+x)^3<=1. For m>=2^19 it follows that
g_k >= P[k]/(3600 H^2) >= (exp(-16)/40000) W/m^3.
The latter deliberately uses H<=m. Now #133 gives the mathematical
global estimate negVariation(g,k)<=C W/m^4 for all sufficiently large m.
Combining with that result proves the literal accumulated variation
budget at every lower-half index in this new shoulder for all
sufficiently large m, with no inductive PC premise. The constant C and
threshold in #133 are existential, so this is not an explicit all-m
variation result. The direct residual PC conclusion in Section 1 is
independent of #133 and has the explicit threshold.

## 8. Remaining work and verification status

The larger central shoulder 4H<c-k<D*m remains (if nonempty);
neither the noncentral constants nor the finite n cutoff are certified.
A further sequence of stronger tilts needs sharper relative coarse
Fourier bounds or a fully explicit bulk argument. The independently
sufficient unweighted mixed-slope estimate is not claimed on 3H..4H;
the direct source/residual PC bypass is the relevant gain.

All analytic/path arguments and the finite certificate here are
mathematical evidence, not Lean-formalized theorems. This is deliberately
a notes-and-reproducer contribution rather than another duplicate scalar
Lean module: the algebraic closing pieces are already in #134, and the
critical complex Fourier bounds and finite Bernstein certificate need
actual formalization. No existing or protected Lean source is modified.
The local environment lacks lean/lake/elan/gh and direct GitHub DNS
failed. Repository operations use the connector. Required next
verification on a pinned checkout:
    python3 scripts/check_research.py --base origin/main
Keep #1, #35 and #76 open. CI on a note-only PR does not verify this proof.

Run the accompanying tilted-central-shoulder-exact.py, optionally with
coarse start/stop arguments. The scalar certificate and coarse comparison
are separate invocations, as described in the script.
