# Tilted vertex certificate for the actual mixed-slope inequality on the fourth dyadic radius

Status: mathematical proof candidate with executed exact integer/rational certificates; NOT a kernel-checked source theorem. Issue #35, related #76 and #1. No existing Lean file is modified. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Uses the exact two-level recurrence identity from the CI-successful #105 (3c5554930c84434e416e120d9f04f24dc0f4d6c6) at the mathematical level. The Fourier argument is written out below rather than assuming the analytic conclusions of #126, #131, #133, #134 or #136.

## New conclusion and distinction from concurrent work

Write P_m=numB(2m), A_m=jump(m-1) P_(m-1), B_m=(1+X)^(2m) P_floor(m/2)(X^2), c=center(2m), H=2^floor(log2 m), and F_q=[X^k]F/(1+X)^q, for F=P_m,A_m,B_m and q=0,1,2 (formal coefficients).

For m >= 2^20 and 3H <= c-q/2-k <= 4H, the proof below gives positive adjacent triples, and, writing u_F=F_q(k-1)/F_q(k), v_F=F_q(k+1)/F_q(k),

    1-u_F*v_F > 1/(200H^2),
    1-u_B*v_B - 2*(u_A-u_B)*(v_B-v_A) > 1/(200H^2).

The second inequality for q=0 is the literal actual mixed-slope inequality required by the terminal reduction (with an explicit strict surplus), not merely LC/PC of the sum. The same estimate holds for the formal quotients. Moreover p*(1-u_F*v_F) > (1-u_F)*(v_F-1) for p >= 51200, hence the required PC parameters >=4m-1. For P and q=1,2 the formal coefficients agree with the literal corrected residuals on the specified lower shoulder: the correction in residual_identity is at c, and division by 1+X preserves vanishing of every coefficient strictly below c; secondResidual_identity supplies the next division.

#136 independently gives direct curvature/PC through 4H, but explicitly does not establish the unweighted mixed-slope condition there. The new step is to preserve score-curvature correlation in a separately concave two-score expression, instead of subtracting the global worst score spread from an unrelated minimum curvature. This allows an exact all-mixture mixed-slope certificate on all 128 coarse mantissas and the entire continuous interval [3,4]. It is not an extension of the finite original-row cutoff. Threshold and band are explicit; the remaining outer shoulder and global theorem are not claimed.

## 1. Exact path law and tilted lag moments

Let d=floor(log2 m), w_i=2^i, m_i=floor(m/w_i), ell_i=m_i-j_i. Iterating sourceBlock_twoLevel and prefixNumerator_eq_blocks gives

    P_m(X) = sum_paths prod_(i=0)^d (1+X^w_i)^(2j_i) (1+X^(2w_i))^ell_i,

where 0<=j_0<=m and 0<=j_i<=floor(j_(i-1)/2). A is the subfamily j_0<m, B is the subfamily j_0=m. Every path is centered at c=sum_i m_i w_i. In particular these are nonnegative symmetric polynomials. For a cutoff a at the coarse level the suffix sum is exactly prefixNumerator(M,a) with the corresponding power substitution. This is an exact decomposition, not an independent-lag approximation.

Put N=128, s=d-7, M=m_s in [128,255], Delta=1/N, delta_i=w_i/H, beta=N log(33/32)<197/50, z=exp(-beta/H). Reflection of the centered valid path distributions permits using positive tilt exp(beta/H) and coordinate x in [3,4] in the certificate, then reflecting to the required lower shoulder. Under tilt, path weights are proportional to prod_i r_i^ell_i where r_i=(1+z^(2w_i))/(1+z^w_i)^2=(1+tanh^2(beta delta_i/2))/2.

Condition on the previous lag. The lower admissible lag is L_i=m_i-floor(j_(i-1)/2) <= (ell_(i-1)+1)/2, initially at most 1. The total downstream completion weight is nonincreasing in the lag, since increasing the lag reduces the next admissible cutoff. Comparing shifted sums gives P(e_i>=j | past)<=r_i^j, e_i=ell_i-L_i. For fine i<s, r_i<=501/1000=:r0. Thus E e_i<=501/499, and induction gives E ell_i<=301/100. In B the initial lag is fixed zero, which only improves these bounds.

For v in [1,19/10], E(v^e_i | past)<=G(v)=(1-r0)/(1-r0*v). Iterating ell_i<=1+sum_(j=0)^i 2^(-j)e_(i-j) and conditioning backwards yields
    E((19/10)^ell_i) <= (19/10) G(19/10) prod_(j>=1) G((19/10)^(2^-j)) <100.
Indeed t -> log G(exp(t)) is convex and zero at t=0; the infinite product is bounded by G(sqrt(19/10))^2, and G(19/10)<11, G(7/5)<2. Consequently P(ell_(s-1)>=65)<100(10/19)^65<10^-15. On the good event ell_(s-1)<=64, the coarse suffix is prefixNumerator(M,a) with M-32<=a<=M. Every such path has at least two unit bits: j_0=0 would imply every j_i=0, contradicting the good event since m_(s-1)>=256.

## 2. Reference distribution and invalid-path error

For valid paths remove q unit bits; each remaining tilted factor is a centered Bernoulli characteristic function. Use normalization h(k)=z^k F_q(k)/(F(z)/(1+z)^q); for a valid path this is the probability at the corresponding lattice point times its original tilted path weight. The centered coordinate is (k-c+q/2)/H. The sum of valid-path characteristic functions with these weights is denoted phi_q(t); it need not have total mass one.

Use the reference G(t) given by the conditional good-event mixture, with the actual coarse cutoff probabilities as weights, of
    C_(M,a)(t) * [cosh((beta+it)Delta/2)/cosh(beta Delta/2)]^(2M)
                * sinc(t Delta/2)^6
for positive tilt, with beta replaced by -beta for lower shoulder. C_(M,a) is the centered normalized CF of the exact coarse prefix at tilt 33/32 (or its reciprocal), scaled by Delta. No claim that the cutoff probabilities are independent is needed. At fixed M the mixture weights are arbitrary nonnegative weights summing to one.

At tilt one, paths with zero unit bits have mass fraction at most 2^(1-m), by the same conditional tail argument at level zero (A has initial minimum 1). For q>0 only those paths are invalid. The absolute value of their formal inverse coefficients at k>=0 is at most (k+1) times their total mass at one, from the series of (1+X)^(-q). Since F(z)>=z^c F(1) by symmetry and Jensen, c<=m^2, and |k-c|<=4H+2, their normalized contribution to value, scaled first central difference, and scaled second difference, is bounded by 10^12 m^5 2^(-m)<10^-12 for m>=2^20. This argument bounds formal coefficients directly; it does not evaluate a divergent formal series at z>1. On the lower shoulder no central correction contributes to any of the three coefficients. Discarding the bad event for the reference and renormalizing costs at most 2*10^-15 in the characteristic function.

## 3. Low-frequency Fourier error, with explicit constants

For every coarse row M and admissible a, the exact finite certificate in the companion reproducer verifies, for r=1,...,6,
    N^r ||difference^r p_(M,a)||_1 <= C_r,
    C=(1.51,3.52,10.87,40.88,178.78,885.2),
where p is the tilted normalized coarse prefix coefficient vector, extended by zero. The finite difference multiplier and sin y>=5y/6 on [0,1] imply, for |t|<=256,
    |C_(M,a)(t)| <= E(t)=min(1,min_r C_r*(6/(5|t|))^r), E(0)=1.

A fine centered tilted bit at spacing delta has factor cos(theta/2)+i*h*sin(theta/2), theta=t*delta, h=tanh(beta*delta/2). Replacing two such bits by one at double spacing changes the factor by a real part -(1-h^2)sin^2(theta/2) and imaginary part (tanh(beta*delta)-h)sin(theta). Using tanh Lipschitz one bounds the modulus by delta^2(t^2+2 beta |t|)/4. All factors have modulus <=1, so telescoping product replacement and the lag expectation bound cost at most (3.01/12)Delta^2(t^2+2 beta |t|), since sum_(i<s) delta_i^2<=Delta^2/3. Removing q<=2 unit bits costs at most (t^2+2 beta |t|)/(4H^2). These costs multiply E(t) on the good event. Bound the unnormalized good-event expectation first, then add the discarded/renormalized error; no division of the lag bound by the good-event probability is needed.

For the full fine path compare its normalized binomial characteristic function to the reference coarse binomial. On the strip |Im w|<=1 the branch of log cosh w vanishing at zero satisfies
    |log cosh w - w^2/2| <= |w|^4/3.
To see this, integrate sinh along the segment from zero: |sinh w|<=|w|cosh(Re w), while |cosh w|>=cosh(Re w)cos(Im w). Hence |tanh w|<=2|w|, and integrating (tanh w)' - 1 = -tanh^2 w twice gives the stated bound. Apply at w=(beta+it)delta_i/2 and subtract the real logarithm at t=0. The quadratic coefficients differ by at most Delta^2+2/H:
    |sum_(i<s) m_i delta_i^2 - M Delta^2| <= Delta^2+2/H
because m_i differs from m/w_i by less than one, the geometric sums are explicit, and M differs from m/w_s by less than one. The fine fourth-order remainder is bounded by Delta^3/84 times ((beta^2+t^2)^2+beta^4), since m/H<2 and sum_(i<s)delta_i^3<=Delta^3/7. The coarse remainder is bounded by Delta^3/12 times the same quantity. Their sum is 2 Delta^3/21. Exponentiation is one-Lipschitz between these logarithms along the straight segment, since their real parts are nonpositive. Inserting the six untilted uniforms costs (3/10)Delta^2 t^2, using -log(sinc y)<=y^2/5 for |y|<=1. The latter follows from sinc y>=1-y^2/6 and -log(1-x)<=x/(1-x).

Thus for |t|<=256,
    |phi_q(t)-G(t)| <= E(t)*L(|t|)+2*10^-15,
    L(t)=(.81 Delta^2+1/(2H)+1/(4H^2))*(t^2+2 beta t)
         +(2/21)Delta^3*((beta^2+t^2)^2+beta^4).
Here 3.01/12+1/4+3/10 < .81. The same bound holds for both tilt signs.

## 4. Tail and alias bounds

For 256<=|t|<=4H/3 choose a fine dyadic spacing with theta=|t|delta_i in [2/3,4/3]. The modulus b of the corresponding tilted bit is at least 7/9 and log b<=-theta^2/10 (use sin(theta/2)>=(25/27)(theta/2), and sech^2(beta delta_i/2)>=.99). Every valid path contains at least 2m_i-2ell_i-q bits of this spacing, counting also bits from the preceding level only improves the estimate. Since b^-2<=81/49<19/10 and E b^(-2ell_i)<100, with m_i>=m/(H delta_i)-1,
    |phi_q(t)| <=100 b^(2m_i-q) <=400 exp(-|t|/8).
Indeed the exponential factor from theta^2/10 is <=exp(-2|t|/15), and the floor and removed bits cost at most (81/49) exp(16/45). For 4H/3<=|t|<=pi H use the unit spacing. Its modulus is decreasing for theta in [4/3,pi], bounded by b0 at 4/3, where 7/9<=b0<=4/5 (elementary cosine bounds and the tiny tilt). Then 100 b0^(2m-q)<=400 exp(-|t|/8) using pi<3.2. The estimate does not assume all paths valid or any previous PC.

On the reference fundamental period |t|<=pi N, its binomial factor has modulus <=exp(-t^2/(11N)); use 4p(1-p)=4224/4225 for p=33/65 and sin y>=2y/pi. For t>=256 the exponent t^2/(11N)>=46+(t-256)/3. For aliases t=u+2pi N j, j nonzero, |u|<=pi N, both coarse and binomial magnitudes are periodic and sinc^6 contributes at most |u/t|^6. On the fundamental period |u|^6 |C(u)|<=16 C_6, by the difference multiplier and (pi/2)^6<16. The Gaussian integral is <68, |t|>=384(2|j|-1), and the sum over nonzero j of (2|j|-1)^(-a) is <=3 for a>=4. Hence the entire two-sided reference alias integral weighted by |t|^r is <=3*16*C_6*68/384^(6-r) for r=0,1,2.

Fourier inversion on the grid compares the three quantities
    b=H h(k), d1=H^2(h(k+1)-h(k-1))/2,
    d2=H^3(h(k+1)-2h(k)+h(k-1))
with g,g',g'', for g the reference density. The exact discrete derivative multipliers have absolute value <=|t|^r and differ from the continuous ones by at most |t|^(r+2)/(6H^2) for r=1,2. Use the low-frequency estimate, plus one-sided actual tail integral
    400 exp(-32) sum_(j=0)^r choose(r,j) 256^(r-j) j! 8^(j+1)
and reference fundamental tail
    exp(-46) sum_(j=0)^r choose(r,j) 256^(r-j) j! 3^(j+1),
plus the alias bound above (overcounting its two-sided value), divide by 3 (pi>3), and add 10^-12. The companion scalar program uses H=2^20, beta<=197/50, mesh 1/64, E at the left endpoint and increasing polynomial factors at the right, rounding all integral summands upward on denominator 10^15. Exponentials are bounded by reciprocals of finite positive exponential sums. The resulting rigorous rational upper bounds (decimal displays rounded upward) are
    0.001378409588, 0.005040179717, 0.035816577004.
The error budgets 0.0014, 0.0051, 0.036 allow the additional <10^-15 rounding of each spline control.

## 5. Exact continuous-interval certificate, including correlation

The reference density for fixed a is the six-uniform spline
    g(x)=N sum_j p_j B6(Nx-(j-C)),
    B6(y)=(1/120) sum_(v=0)^6 (-1)^v choose(6,v) (y+3-v)_+^5,
where p is the tilted normalized coefficient vector of (1+X)^(2M) prefixNumerator(M,a), C=c_M+M. On each knot interval [r/N,(r+1)/N] with r=384,...,511, elevate the polynomials g,g',g'' to the common degree-five Bernstein basis. For d=-3,...,2 the integer controls of 120 B6(t+d) are
    a_i=sum_(v=0)^(d+3) (-1)^v choose(6,v) (d+3-v)^(5-i)(d+4-v)^i.
For its derivative the elevated controls are i(a_i-a_(i-1))+(5-i)(a_(i+1)-a_i); the second derivative uses degree-three controls 20(a_(j+2)-2a_(j+1)+a_j) and the usual binomial degree-elevation identity. Multiply the r-th derivative controls by N^(r+1)/120. Consequently (g,g',g'') belongs to the convex hull of the six control triples for each cutoff, and the reference mixture to their joint convex hull. This certifies a whole continuous interval rather than just the sampled knot endpoints.

The finite coefficients are computed exactly by P_0=1 and
    P_m = (sum_(j=0)^(L_m-1) X^(2j))*P_(m-1)+(1+X)^(2m)*P_floor(m/2)(X^2),
    L_m=2 lowbit(m).
prefixNumerator(M,a) is P_a times the intervening jumps. Integer packing uses a base larger than the total coefficient mass, so no carries cross coefficient slots. Rational tilt is implemented with downward rounded weights starting at 10^100 and multiplying by 32/33: their absolute error from the true scaled weights is <=33 by the geometric recurrence. The program verifies an L1 normalized weight error <10^-35, then floors probabilities to denominator 10^30. For the coarse differences the error is bounded by (2N)^r(D+1)/10^30; the spline control rounding error is <10^-15 by the explicit sum of absolute weights check.

Now absorb the three Fourier/control errors into each vertex. Any actual triple is a convex mixture of these perturbed triples (insert the same error vector into every vertex of the reference combination). Write the normalized first and second scores of a perturbed vertex as x=-d1/b and y=d2/b. Each vertex has b>9/100, and the program computes outward integer bounds l<=x<=u, y<=Y on scale 10^5. Let L=min l, U=max u across all vertices for that M and knot interval. It also verifies |x|<=10, |y|<=100. These normalizations preserve convexity: renormalize mixture weights by multiplying by the positive b of each vertex and dividing by the combined b.

**Key new inequality.** For an arbitrary competitor score a in [L,U] define
    Q(a,x,y) = x^2-y-2(a-x)^2 = -x^2+4ax-2a^2-y.
It is concave separately in a and x and decreasing in y. Its minimum on [L,U] times [l,u] times (-infty,Y] occurs among the four corners (a,x,Y). Thus checking the four corners for each perturbed vertex proves Q>=1/100 for every such competitor, with the curvature and score of the SAME B vertex kept together. This is stronger than the crude sufficient condition obtained by subtracting 9/4 times the squared global score spread from a separately minimized curvature.

For any actual A score a and B mixture with normalized weights v_i,
    Q(a,sum v_i x_i,sum v_i y_i)
        = sum v_i Q(a,x_i,y_i) + sum v_i (x_i-sum v_j x_j)^2 >=1/100.
No independent log-concavity, smaller-row PC, or monotonicity premise is used. The same calculation with A=B bounds the individual curvature for every family.

Executed exact certificate: 128 coarse rows, 33 cutoffs each, 25,344 difference-norm comparisons, 3,244,032 perturbed Bernstein controls, 12,976,128 corner evaluations and 16,384 whole-interval checks. All assertions passed. Minimum integer corner margin 523495623/10^10 = .0523495623 at M=135, r=511, strictly greater than .01. The executed ranges were split, including reruns of unfinished ranges after process timeouts; every row 128..255 is covered. This is exact Python integer/rational computation, not Lean finite verification.

## 6. Exact mixed determinant, PC, and variation consequence

For an actual triple with normalized scores s=-d1/b,y=d2/b, untilting gives
    u=z(1+s/H+y/(2H^2)), v=z^(-1)(1-s/H+y/(2H^2)).
Hence the exact identity is
    H^2 [1-u_B v_B - 2(u_A-u_B)(v_B-v_A)]
      = Q(s_A,s_B,y_B) - y_B^2/(4H^2) + 2(y_A-y_B)^2/(4H^2).
The discrete correction costs at most 10000/(4H^2)<1/200. This proves the claimed strict mixed surplus and, taking A=B, the individual surplus. All triples are positive since b>9/100 and each ratio is positive. Reflection flips both first scores and leaves Q unchanged. Since |z-1|,|z^-1-1|<=5/H, |s|<=10 and |y|<=100 give |u-1|,|v-1|<=16/H, the strict PC conclusion follows at p>=51200. In particular the error has been absorbed by a positive explicit margin.

For the literal corrected source C=(1+X)*residual(2m) and p=4m+2, the three coefficients agree with P on the q=0 shoulder. The exact normalized gap identity from the definition of envelope is
    g(k)/P[k] = (1-u v)/((1+u)(1+v))
       - (1/(4m))*(u(1-u)^2/(1+u)^3 + v(1-v)^2/(1+v)^3).
The first term exceeds 1/(1000H^2) since (1+u)(1+v)<=5; the subtraction is <=256/(m H^2)<=1/(4096H^2). Thus g(k)>P[k]/(2000H^2). From b>9/100 and P(z)>=z^c P(1), H P[k]/P(1)>=(9/100)exp(-16) on this shoulder. In particular g(k)>9 exp(-16) P(1)/(200000 m^3). This is the explicit positive absorption margin relevant to the global negative-variation estimate. If the independent mathematical estimate of #133, negativeVariation<=C P(1)/m^4 for an absolute C and sufficiently large m, is proved, the desired variation budget follows on the shoulder for sufficiently large m. This last implication depends on #133 and is not an unconditional global reverse-variation proof.

## 7. Lean and outstanding work

The new Lean module BBFM7TiltedMixedCertificate contains candidate kernel proofs of the separate-concavity rectangle bound, mixture/Jensen identity and the exact untilting determinant and payment. It does not yet formalize the path law, Fourier estimates, rational certificates, or source-level mixed-slope theorem. No locally verified Lean result is asserted. The execution environment lacks Lean/lake/elan/gh and direct GitHub DNS; the claim, branch and commits use the GitHub connector rather than the literal board CLI. No protected or existing Lean source changed. Required pinned CI and transitive axiom audit remain to be run. A successful CI for scalar lemmas alone is not a proof of the result above.

Remaining mathematical obligations: outer shoulder beyond 4H to the existential D*m in #126/#131; explicit uniform bulk cutoff, remaining finite rows, unconditional global reverse-variation budget or bypass, and full formalization. Root conjecture remains open. Do not merge or close based solely on these notes.
