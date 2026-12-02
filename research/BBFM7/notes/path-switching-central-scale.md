# Two-path switching: weighted mixed-term decay and reverse-variation control on the central scale

Refs #1, #35, #76, #105, #126, #131. Mathematical partial research, **not a terminal proof/refutation and not kernel-verified**. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The exact two-level block identity is in verified #105; the all-depth expansion and noncentral tilted local Fourier argument are in mathematical PR #126 (305096079c5180033116841478ff8e072c1873bc). No integration of those PRs is attempted. We prove a different estimate in the outstanding bounded-central-scale regime. The positive-prefix estimate and switching cancellation do not assume any source PC or LC.

## 1. Results

Write P_m=numB(2m), c_m=center(2m), A_m=jump(m-1) P_(m-1), B_m=(1+X)^(2m) P_floor(m/2)(X^2), and let W=P_m(1). For F=P_m,A_m,B_m use the centered characteristic function phi_(F,m)(s)=E_F exp(i s (J-c_m)/m), with probabilities F[j]/F(1). Define f_(F,m) on the entire real line by scaled Fourier inversion over [-pi*m,pi*m]; thus at the grid x=(k-c_m)/m, f_(F,m)(x)=m F[k]/F(1).

1. Exact source-dependent switching at every binary depth gives, with rho=15/16, for all real s and 0<=t<=floor(log2 m),

       |phi_(P,m)(s)-phi_(B,m)(s)| <= s^2 * 2^t/m + 4 rho^t.

   In particular, for every integer r>=0, uniformly in real x,

       ||f_(P,m)^(r)-f_(B,m)^(r)||_infty <= C_r m^(-1/64)

   with explicit constants in Section 4. This bounds actual weighted cross-slice variation, not independent surrogate block comparisons. On each fixed central strip |k-c_m|<=D*m, the absolute normalized weighted mixed term in the curvature of P is O_D(m^(-2-1/64)). The ordinary normalized Turan defects of P and B also differ by O_D(m^(-2-1/64)). The unweighted #105 sufficient inequality is NOT established in this strip. The direct full-source route needs a positive curvature margin to absorb the weighted error.
2. The literal normalized coefficient interpolation is stable under deleting the last binary digit: ||f_(P,m)^(r)-f_(P,floor(m/2))^(r)|| <= E_r m^(-1/64), with explicit E_r. This leads to a finite rational grid certificate for the central-scale strict curvature of ALL arbitrarily large binary rows, with explicit transfer error (Section 5). The certificate has NOT been passed; constants are conservative. No assertion that the certificate must pass is made.
3. For the literal reverse gap g=polyGap(4m+2,(1+X)*residual(2m)), the negative second variation on the noncentral lower prefix is actually zero for all sufficiently large m, rather than merely bounded by g. This strengthens the overlapping noncentral negative-variation result of #131, using the fourth finite difference in the analytic argument of #126 and a direct fixed-index calculation. Moreover, on the ENTIRE lower half,

       negVariation(g,k) <= C W / m^4,      0<=k<c_m,

   with absolute constants C and threshold M whose existence is proved below. No prior source PC is used. This is an absolute upper bound on the requested negative variation, not yet the inequality negVariation(g,k)<=g[k] in the central strip. It reduces that remaining comparison to proving a pointwise gap lower bound on the scale W/m^4. For example a uniform strict central-scale log-curvature bound of the finite-certificate type suffices with a full factor of m to spare.

These are asymptotic mathematical results. No numerical universal cutoff or finite certificate of the remaining cases is claimed.

## 2. Actual dyadic paths and a positive-prefix contraction

Let d=floor(log2 m), w_i=2^i, m_i=floor(m/w_i), and b_i=m_i mod 2. The two-level sourceBlock formula of #105, iterated as in #126, gives

    P_m(X)=sum_j prod_(i=0..d) (1+X^w_i)^(2j_i) (1+X^(2w_i))^(m_i-j_i),

where 0<=j_0<=m and 0<=j_(i+1)<=floor(j_i/2).
The center of each path is c_m=sum_i m_i w_i, including paths in A (j_0<m) and B (j_0=m). In lag coordinates l_i=m_i-j_i this is exactly the admissibility rule

    0<=l_i<=m_i,      l_i<=2*l_(i+1)+b_i.

At X=1 path weights are proportional to prod_i 2^(-l_i) with a common factor 2^(2 sum_i m_i). A consists of l_0>=1, B of l_0=0. These are the actual binary partition source weights, not arbitrary monotone arrays.

Put psi(a)=1 for 1<=a<=3 and psi(a)=1/2 for a>=4. For either bit b and any cap, the transition restricted to positive lags has the exact weighted row inequality

    sum_(t>=1, t<=cap, a<=2t+b) 2^(-t) psi(t) <= (15/16) psi(a).

If a<=3, extend the sum to all positive t, giving
1/2+1/4+1/8+(1/2)*(1/8)=15/16.
If a>=4, t=1 is excluded for b<=1, giving at most
1/4+1/8+1/16=7/16<=15/32. All terms are positive; truncation at any cap is harmless.

Since psi>=1/2, iterating the row inequality proves that the total unnormalized weight of all admissible positive prefixes l_0,...,l_t>=1 is <=2 rho^t. Indeed the initial weighted sum is <=sum_(a>=1)2^-a=1. For each prefix, the total weight C_t(l_t) of all subsequent completions is nonincreasing in l_t, because raising the incoming lag only excludes admissible completions. The full partition function is >=C_t(0), using the all-zero prefix of weight 1. Thus for the actual path probability of P,

    Pr_P(l_0,...,l_t>=1) <= 2 rho^t.                     (P)

The Lean candidate positive_row_budget proves the row inequality by finite geometric sums. The iteration and source identification here are mathematical.

## 3. Exact pair switching: cancellation across all source levels

Take independent paths a in A and b in B with the above normalized weights, so a_0>b_0. For each boundary i=1,...,t call it swappable if both crossed edges a_(i-1)->b_i and b_(i-1)->a_i are admissible for the SAME digit b_(i-1) of the row (the digit is not the second path). On a pair with a swappable boundary, choose the first such i and exchange the two entire suffixes from i onwards.

This is a weight-preserving involution:
* both new paths are admissible, their original family A or B is unchanged since i>=1, and their product weight is unchanged;
* boundaries before i have not changed, and swappability at i is symmetric under interchanging the two new endpoints, so the first swappable boundary remains i;
* any function of the suffix from t onwards has its two values exchanged.

If no such boundary exists, induction gives a_i>b_i for all 0<=i<=t. In fact if a_(i-1)>b_(i-1) but a_i<=b_i, then the valid original edge from a_(i-1) to a_i implies both crossed edges are valid. This contradiction proves the assertion. In particular a_0,...,a_t are positive.

For any bounded real or complex observable H of the suffix from t onwards, cancel the swappable pairs in the product expectation of H(a)-H(b). Multiplying by the literal total mass fraction w=A(1)/P(1), the remaining pair measure is bounded by the P probability of the positive prefix event, since the second path is unrestricted. This proves

    |E_P H-E_B H|
      = w |E_A H-E_B H|
      <= 2 ||H||_infty Pr_P(l_0,...,l_t>=1)
      <= 4 ||H||_infty rho^t.                          (S)

It applies even when A is a very rare family (e.g. long trailing zero runs). Dividing by w would lose the advantage and is NOT done. The central direct-source argument only needs the weighted version.

For a centered tilted-free characteristic function at scaled frequency s, a path contributes a product of independent centered Bernoulli factors, each of modulus <=1. At level i the total variance is
w_i^2*(j_i/2+l_i)<=m_i w_i^2<=m w_i.
For i<t their sum is <m*2^t. For a centered random variable Y, |E exp(i theta Y)-1|<=theta^2 E Y^2/2 by Taylor's formula. Dropping levels i<t therefore incurs error <=s^2*2^t/(2m) in EACH family's conditional characteristic function. The retained suffix product is bounded by 1. Apply (S) to it, proving

    |phi_P-phi_B| <= s^2*2^t/m + 4 rho^t.             (F)

Choose t=floor(floor(log2 m)/2). We have 2^t<=sqrt(m) and t>=log2(m)/2-1. Since (16/15)^16>=1+16/15>2, rho^16<1/2. Hence rho^t<= (16/15) m^(-1/32). A convenient uniform simplification is

    |phi_P-phi_B| <= (s^2+8) m^(-1/32).               (F')

This is a source-specific cancellation of the lower-prefix influence at arbitrarily many binary levels; it does not assert the false generic ordered-block closure of #122.

## 4. Explicit central Fourier bounds and weighted mixed curvature

We record the constants for Fourier inversion rather than use an unspecified local limit theorem at zero tilt.

For any of P,A,B at zero tilt the conditional excess e_i=l_i-minimum allowed lag has Pr(e_i>=r | past)<=2^-r (shift the numerator tail and use antitonicity of completion weights, as in #126). The B initial lag is fixed, A initial minimum is 1, P minimum 0. The recurrence yields l_i<=1+sum_(a<=i)2^(-(i-a)) e_a. The tail bound implies E[2^(e_a/2)]<=sum_(r>=0)2^(-r/2)<4. By Jensen using weights 2^(-(i-a)-1), whose sum is <=1, and putting the leftover weight at zero,

    E[2^(l_i/4)] <= 4*2^(1/4)<5,
    Pr(l_i>u) <= 5*2^(-u/4).

At 2<=|s|<=m choose the smallest dyadic w_i>=m/|s|. It is at most 2m/|s|<=m, so exists, and 1<=w_i |s|/m<=2. Also m_i>=m/(2w_i)>=|s|/4. If l_i<=m_i/2, at least m_i unit-stride-w_i bits remain at this level. Since sin^2(w_i s/(2m))>=1/16 and |cos x|<=exp(-sin^2(x)/2), the conditional modulus is <=exp(-m_i/32). The bad-event probability is <=5*2^(-m_i/8)<=5 exp(-m_i/16). For m<=|s|<=pi*m use i=0 and m_i=m>=|s|/4, with the same sine lower bound. The trivial bound 1 handles |s|<2. Thus, for all three families,

    |phi_(F,m)(s)| <= 6 exp(-|s|/128), |s|<=pi*m.      (EXP)

All Fourier integrals below are absolutely bounded on the scaled real line, and characteristic functions used in them are extended by zero outside their specified integration interval. By (F') and (EXP), min of the two bounds is <= their geometric mean, so

    |phi_P-phi_B| <= 12 (|s|+1) exp(-|s|/256) m^(-1/64).

Fourier inversion and differentiation under the integral give the explicit bounds

    D_r = (6/pi) r! 128^(r+1),
    C_r = (12/pi) [(r+1)! 256^(r+2) + r! 256^(r+1)],

    ||f_(F,m)^(r)|| <= D_r,
    ||f_(P,m)^(r)-f_(B,m)^(r)|| <= C_r m^(-1/64).

The integral identity integral_0^infty s^r exp(-s/a) ds = r! a^(r+1) follows by integration by parts. Exact grid inversion gives f_(F,m)((k-c_m)/m)=m F[k]/F(1).

For ratios in any fixed central strip we also need a lower coefficient bound. It follows from the mathematical noncentral uniform local Fourier result of #126, not from an assumption of positive curvature in the strip. For given D>0 select an absolute C'>0 large enough for that uniform Fourier estimate, and with floor(log2 C')>=8(D+4)+2. Set lambda=C'/m for all sufficiently large m and z=exp(-lambda). At each dyadic level with w_i>=m/C' the full-path reference mean has deficit m_i w_i tanh(lambda w_i/2)>=m/8. There are at least floor(log2 C')-1 such levels. Thus reference mean mu<=c_m-(D+3)m. The elementary upper deficit estimate of #126 is c_m-mu<=m(2+log2 C'). At k0=floor(mu), the uniform local Fourier estimate of #126 gives z^k0 F[k0]/F(z)>=a0/(2 sqrt(V)) for each F, a0=1/sqrt(2*pi). The bounded fractional shift from mu leaves that argument unchanged. The reference variance V<=m^2, since sum_i w_i<=2m and 2m_i w_i^2 p_i(1-p_i)<=m*w_i/2. Symmetry of F implies mean c_m, so Jensen gives F(z)/F(1)>=z^c_m. Consequently

    m F[k0]/F(1)>= (a0/2) exp(-C'(3+log2 C'))=:nu_D>0.

Use verified symmetry and lower-half monotonicity of P,A,B (source_recurrence_summands_shape for the two summands) to get this lower bound at every grid point in the central strip, with the extra neighboring grid points covered by the 3m buffer. Between grid points the derivative bound gives >=nu_D/2 for sufficiently large m. The choice of C' depends on the existential cutoff of #126, not a computed cutoff.

Now put x=(k-c_m)/m, h=1/m, f=f_(P,m), b=f_(B,m), and let u_F=F[k-1]/F[k], v_F=F[k+1]/F[k]. Each ratio differs from 1 by O_D(1/m). Exact algebra gives

    u_P-u_B = [(f-b)(x-h)-(f-b)(x)+(1-u_B)(f-b)(x)]/f(x).

The r=0,1 derivative comparison above yields |u_P-u_B|=O_D(m^(-1-1/64)); likewise for v. The coefficient weight omega=A[k]/P[k] gives u_P=omega u_A+(1-omega)u_B and the same for v. Hence

    omega(1-omega) |(u_A-u_B)(v_A-v_B)|
      = O_D(m^(-2-1/64)).                             (MIX)

This is the actual covariance term in the full-source normalized defect:
delta_P=omega delta_A+(1-omega)delta_B+
omega(1-omega)(u_A-u_B)(v_A-v_B), delta_F=1-u_F v_F.
The error estimate (MIX) is unconditional and handles high carries as well as short carries. Also directly
delta_F=-(f_F(x+h)-2 f_F(x)+f_F(x-h))/f_F(x)
- (f_F(x-h)-f_F(x))(f_F(x+h)-f_F(x))/f_F(x)^2.
The r=0,1,2 derivative comparison yields
|delta_P-delta_B|=O_D(m^(-2-1/64)).
A fixed strictly positive normalized central curvature of B on the m^-2 scale would therefore pay the entire mixed error and any possible individual A defect by this direct comparison. Neither that margin nor the unweighted #105 inequality follows from (MIX) alone.

## 5. A finite rational certificate for the remaining central-scale curvature

Here is an explicit reduction to finite arithmetic, not an assertion that the finite check has succeeded. It is useful because ordinary fixed-index/finite-row extensions do not control arbitrary binary mantissas.

For h0=floor(m/2)>=1, the literal recurrence gives
phi_(B,m)(s)=cos(s/(2m))^(2m) phi_(P,h0)(2h0*s/m).
The centered scaled variance of each P_h0 path is <=2, so the mean absolute centered scaled variable is <=2. Taylor and the Lipschitz bound for its characteristic function give, on the common integration interval,

    |phi_(B,m)(s)-phi_(P,h0)(s)| <= (s^2/4+2|s|)/m.

For |s|>pi*h0 (but <=pi*m), the latter extended function vanishes; then |s|>=m, and the same bound with an added 1 is valid by the trivial bound 1. Combining the resulting polynomial bound with (EXP) by the geometric mean yields
|phi_(B,m)-phi_(P,h0)|<=4(|s|+2) exp(-|s|/256) m^(-1/2).
Add the bound for P-B in Section 4. A convenient explicit constant is

    E_r=(24/pi)[(r+1)! 256^(r+2)+2 r! 256^(r+1)],
    ||f_(P,m)^(r)-f_(P,h0)^(r)||<=E_r m^(-1/64).

Iterate floors by two until b in [L,2L), L>=2. The original m can have ANY low binary digits. With eta=1/64 the total transfer error for derivative r is at most

    eps_r(L)=E_r L^(-eta)/(2^eta-1).                  (TRANSFER)

Indeed all prior sizes are >=2^j b for j>=1 and the geometric sum is 1/(2^eta-1). This bounds the entire infinite tail beyond a finite starting scale.

A rational grid test for the strict curvature margin H_b=f_b'^2-f_b f_b'' can avoid transcendental Fourier evaluations. At every integer grid point x=j/b with |j|<=ceil(b D)+1 set

    p = b P_b[c_b+j]/P_b(1),
    d1 = b(p_next-p_prev)/2,
    d2 = b^2(p_next-2p+p_prev).

Taylor with the explicit uniform derivative bounds gives errors e1=D_3/(6b^2), e2=D_4/(12b^2) for d1,d2, respectively. (d1 is also bounded by D_1 by the integral mean formula.) The discrepancy between d1^2-p*d2 and H_b at the grid is <=2D_1 e1+D_0 e2. Off-grid to the nearest point adds at most (D_1 D_2+D_0 D_3)/(2b), since H_b'=f_b'f_b''-f_b f_b'''. For all m with terminal floor row b, (TRANSFER) adds at most
2D_1 eps_1+D_2 eps_0+D_0 eps_2.
Therefore it is sufficient to check, on all b in [L,2L) and all the stated grid points, that the rational quantity d1^2-p*d2 strictly exceeds the sum of these explicit error bounds by a common positive constant. Replace real constants by rigorous rational upper bounds if desired (e.g. use pi>=3 and a rational lower bound for 2^eta-1). This is a finite, reproducible arithmetic test controlling all future rows and all binary carries, not an unbounded new mixed-slope assumption.

If it passes, H_m is uniformly strictly positive on |x|<=D. Taylor and f_m>=nu_D/2 then give normalized strict LC of P on that strip with margin c_D/m^2, sufficient for PC(p) at p>=3m because (1-u_P)(v_P-1)=O_D(1/m^2). Section 6 shows the same margin pays the central negative variation. One must also compute the remaining noncentral cutoff from #126 (and the new variation argument), certify smaller rows, and formalize the proof before a terminal theorem. **The certificate has not been passed.** The explicit constants E_r are very large and eta small; sharp quantitative transfer or a structural curvature estimate is the next obstacle. We do not infer positive curvature simply from smoothness or small perturbation.

## 6. Literal reverse gap: fourth differences give zero negative variation off-center and an absolute central payment

The concurrent #131 proves actual negative variation <=g[k] on the noncentral asymptotic domain. We strengthen the estimate to zero negative second variation on that domain (including the fixed left edge) and obtain a bound on the accumulated central negative variation itself. Use p=4m+2, corrected source C=(1+X)*residual(2m), and g_j=C[j]-envelope(p,C[j],C[j+1])-envelope(p,C[j-1],C[j]), with zero padding at j=-1 and the back term zero at j=0. The exact algebra of #131 gives for u=C[j-1]/C[j], v=C[j+1]/C[j]

    g_j/C[j] =
      (1-u*v)/((1+u)*(1+v))
      - (1/(4m)) [u(1-u)^2/(1+u)^3+v(1-v)^2/(1+v)^3].  (G)

### Noncentral saddle: preserve the sign of the second difference

Use #126's full-path reference mean mu and variance V for an admissible positive tilt z=exp(-lambda), with k=mu integral and effective parameter N=m*lambda for lambda<=1, N=m*z for lambda>=1. The Fourier domination there proves uniform weighted integrability for any FIXED order, not only orders 0,1,2: its small-frequency bad mass is exponentially small in N, and the remaining outer tail is bounded by exp(-c sqrt(N)|s|) starting at c sqrt(N). The same proof thus gives, at bounded integer shifts j around k, for h_l=z^l P[l]/P(z),

    h_k~a0/sqrt(V),   Delta^r h_(k+j)=O(V^(-(r+1)/2)) for 0<=r<=4,
    Delta h_(k+j)=o(1/V),
    1-h_(k+j-1)h_(k+j+1)/h_(k+j)^2=(1+o(1))/V.

These limits are uniform as N->infinity, as proved by Fourier inversion in #126 and the identical multiplier bound |exp(i theta)-1|<=|theta|. Put b_j=h_(k+j)/h_k, so b_j=1+o(1) and Delta^r b_j=O(V^(-r/2)). In this argument all needed indices are below c_m, so C[l]=P[l] exactly by the protected residual identity. Normalize the literal g by

    G_j=z^(k+j) g_(k+j)/(P(z) h_k).

Clearing denominators in (G) gives exactly

    G_j =
      z b_j (b_j^2-b_(j-1)b_(j+1)) /
          ((b_j+z b_(j-1))(z b_j+b_(j+1)))
      - (1/(4m)) [
          z b_(j-1)b_j (b_j-z b_(j-1))^2/(b_j+z b_(j-1))^3
          + b_j b_(j+1) (z b_j-b_(j+1))^2/(z b_j+b_(j+1))^3 ].

All b_j in this bounded neighborhood are uniformly bounded above and away from zero. The asymptotic (1-z)*sqrt(V)->infinity follows from the two regimes of #126. Therefore b_j-z b_(j-1)=(1-z)(1+o(1)), and similarly for the other linear difference. The exact reference variance inequality V<=2m*z/(1-z)^2 implies the leading negative correction is at most HALF the leading harmonic gap:

    G_0 = [z/((1+z)^2 V)](1+o(1))
          - [(1-z)^2/(4m(1+z)^2)](1+o(1))
        >= z/(16V)

uniformly for sufficiently large N. This lower bound includes the PC slack; it is not just an estimate of the error.

For r=1,2, using the fourth differences, the same rational expression satisfies

    |Delta^r G_j| <= C_r' z / V^(1+r/2).               (GD)

Here are details to preserve the small factor z even when z tends to zero. Write
D_j=b_j^2-b_(j-1)b_(j+1)
=b_j(2b_j-b_(j-1)-b_(j+1))+(b_j-b_(j-1))(b_(j+1)-b_j).
The discrete product rule gives Delta^r D_j=O(V^(-(r+2)/2)) for r<=2. All denominator factors are uniformly bounded below, and their r-th differences are O(V^-r/2), including reciprocals: use Delta(1/d)=-(Delta d)/(d*d_next) and differentiate once more with the product rule. Thus the harmonic term has the bound in (GD). For the correction linear differences, rewrite b_j-z b_(j-1)=(1-z)b_j+z(b_j-b_(j-1)); its r-th difference is O((1-z)V^-r/2), since (1-z)sqrt(V)->infinity. The same holds for z b_j-b_(j+1). The product rule and bounded reciprocals then bound r-th differences of the correction by O((1-z)^2/(4m V^(r/2)))=O(z/V^(1+r/2)) using the same exact variance inequality. This proves (GD).

For the zero-padded backward second difference at k, the common positive de-tilting factor leaves exactly

    G_0 - 2 z G_(-1) + z^2 G_(-2)
      = (1-z)^2 G_0
        + 2 z(1-z)(G_0-G_(-1))
        + z^2(G_0-2G_(-1)+G_(-2)).

By (GD), the ratios of the last two errors to (1-z)^2 G_0 tend to zero because (1-z)sqrt(V)->infinity. For sufficiently large N their sum has absolute value <=(1-z)^2 G_0/2. Thus the **literal backward second difference of g is strictly positive** at every noncentral admissible saddle. The Lean candidate detilt_convex is a scalar sufficient form of this payment. By the uniform saddle coverage in #126, there exist absolute K,D,M such that this holds for m>=M and K<=k<=c_m-D*m.

### Fixed left edge, including k=0

This is a separate elementary proof to eliminate any accumulated initial negative variation. Write n=2m and b(n)=P_m[0], the count of binary partitions. For a uniform binary partition let a_1 be its number of parts of size 1. Fix every count other than the counts at sizes 1 and d=2^i. If their combined occupied weight is s, the d-count is uniform on 0,...,floor(s/d). Hence the conditional mean difference E[a_1-d a_d] is s-d floor(s/d)<d. Averaging and summing over i=1,...,floor(log2 n), using sum d a_d=n, gives

    E a_1 <= 3n/(1+floor(log2 n))=o(n).

For each fixed k the coefficient of the literal partition summand has leading term choose(n-a_1,k). All terms involving any nonunit bit use at most k-1 selected factors, and the total number of available factors is <=2n, so their total is O_k(n^(k-1)) uniformly over partitions. The falling-factorial formula and E a_1/n->0 therefore give

    P_m[k] = b(n) n^k/k! * (1+o(1))       for fixed k>=0.

Indeed the expectation of (1-a_1/n)^k tends to 1 by the elementary bound 0<=1-(1-x)^k<=k*x for 0<=x<=1; replacing powers by falling factorials costs O_k(1/n). For k fixed (G) now has u~k/n (u=0 at k=0), v~n/(k+1), 1-u*v->1/(k+1). The harmonic term is (1+o(1))/n. The bracket in (G) tends to 1 and 4m=2n. Consequently

    g_k ~ b(n) n^(k-1)/(2 k!),

with the k=0 back term interpreted as zero. For every fixed k, the preceding one and two coefficients of g are o(g_k) with zero padding at negative indices. Thus the backward second difference is positive for all sufficiently large n. Taking the maximum threshold over the finitely many k<K and combining with the saddle argument proves

    negVariation(g,k)=0      for 0<=k<=c_m-D*m, m>=M,

after enlarging M. This does not assume preceding source PC. It differs from the prefix-absorption argument of #131, and does not assert monotonicity or convexity on the remaining central shoulders.

### Absolute accumulated negative variation on the entire lower half

At zero tilt (EXP) and inversion imply for every fixed r>=0

    |Delta^r P_m[j]|/W <= D_r/m^(r+1)

at all integer indices (extend the polynomial coefficients by zero), by the exact finite difference multiplier or the mean-value integral. The central correction C-P is one central monomial with absolute coefficient |P(-1)|. In the path expansion all paths with j_0>0 vanish at -1, and the mass of l_0=m relative to W is <=2^-m by the shifted geometric tail. Hence |P(-1)|/W<=2^-m, so C has the same finite-difference bounds up to an added 2^r 2^-m. This includes neighborhoods touching the central correction.

In the remaining strip c_m-D*m<=j<c_m, and all bounded neighboring positions needed for differences, Section 4 supplies C[j]/W>=nu_D/(2m) for sufficiently large m. Put b_j=m C[j]/W there. Then b_j are bounded above/below and Delta^r b_j=O_D(m^-r) through r=4. Use the exact rational formula for G above with z=1 and these b_j, but now g_j/W equals that expression divided by m. The determinant and correction numerator are O_D(m^-2); their r-th differences cost O_D(m^-r) more by the same product and reciprocal rules. Therefore

    |Delta_back^2 g_j| <= C_D W / m^5.

Only O(D*m) indices can contribute any negative variation, since the entire earlier prefix is convex. Summing the pointwise bound proves

    negVariation(g,k) <= C W / m^4,   all 0<=k<c_m,

for absolute constants C,M (the strip width D is the absolute constant from the noncentral argument). This is a genuine unconditional asymptotic upper bound on the original accumulated variation, not merely on a local quotient residual. **It does not prove the required central gap lower bound.** If the strict central curvature certificate in Section 5 passes, delta_C>=c/m^2 by Taylor (the central correction is exponentially small); u,v=1+O_D(1/m), so (G) gives g_j>=c' W/m^3, which pays this negative variation with one full power of m. Without a positive margin the estimate is insufficient. Even prior PC at the nearly identical parameter 4m-1 gives too little slack at a putative flat point to deduce that lower bound. Thus the remaining central-scale curvature problem is shared by the two requested obstructions, but is not solved here.

## 7. Verification, independent diagnostics, and next step

New Lean candidate: Swarm/Contributions/BBFM7PathSwitching.lean contains crossing_swappable, weight_prefix, noOneWeight_prefix, positive_row_budget and detilt_convex. These are scalar and transition-level ingredients. The finite pair involution and the full analytic arguments above have not been Lean formalized. No new axioms or admitted proofs are added. The local execution environment lacks lean/lake/elan/gh and direct GitHub DNS; board/branch operations use the connector. Required next command on a pinned checkout: python3 scripts/check_research.py --base origin/main. Kernel replay and axiom audit are still pending.

Independent executed exact Fraction checks of the switching proof: 8,320 potential row bounds (all bits, previous states 1..64, caps 0..64), 135 weighted suffix-law inequalities and positive-prefix bounds on actual rows m=1..32, 15,165 path pair/cut cases on m=1..12, including 7,069 nonswappable cases. All passed; see the reproducer in the appendix. Additionally, an independently executed carry-free exact integer recurrence and outward-rounded gap check for 50<=m<=256 confirmed negVariation(g,k)<=g[k] in 225,735 lower-half positions. At m=64, k=447 the largest upper ratio was approximately 0.0939636438 (display only); this finite scan is not a uniform proof. The central correction was applied to a COPY of the source coefficient row, never to rows used in the subsequent recurrence. Reproducer below.

The next mathematical task is to sharply bound the error in TRANSFER and/or prove strict normalized curvature of the central profiles directly (all binary mantissas), and evaluate the finite certificate. The actual unweighted mixed-slope inequality in the central strip is also open; the weighted approach explicitly bypasses it if a strict source curvature margin can be established. The noncentral constants are existential and the finite range below them remains unverified. Keep root #1, #35 and #76 open. No protected files changed; no existing PR was integrated.

## Appendix A. Exact switching diagnostic

~~~python
from fractions import Fraction as F
from collections import defaultdict

def paths(m):
    rows=[m>>i for i in range(m.bit_length())]
    def rec(i,prev,z):
        if i==len(rows):
            yield z; return
        low=0 if i==0 else max(0,(prev-(rows[i-1]%2)+1)//2)
        for a in range(low,rows[i]+1): yield from rec(i+1,a,z+(a,))
    return rows,list(rec(0,0,()))

def swappable(a,b,rows,i):
    q=rows[i-1]%2
    return a[i-1]<=2*b[i]+q and b[i-1]<=2*a[i]+q

rho=F(15,16); psi=lambda a:F(1) if a<=3 else F(1,2)
rowsc=suffixc=pairc=nonc=massc=0
for b in (0,1):
    for a in range(1,65):
        for cap in range(65):
            row=sum((F(1,2**t)*psi(t) for t in range(1,cap+1) if a<=2*t+b),F(0))
            assert row<=rho*psi(a); rowsc+=1
for m in range(1,33):
    rows,p=paths(m); W={a:F(1,2**sum(a)) for a in p}
    A=[a for a in p if a[0]]; B=[a for a in p if not a[0]]
    ZA=sum(W[a] for a in A); ZB=sum(W[b] for b in B); Z=ZA+ZB
    for t in range(len(rows)):
        ap=defaultdict(F); bp=defaultdict(F)
        for a in A:ap[a[t:]]+=W[a]/ZA
        for b in B:bp[b[t:]]+=W[b]/ZB
        survive=sum(W[a] for a in A if min(a[:t+1])>=1)/Z
        assert survive<=2*rho**t; massc+=1
        tv=ZA/Z*sum(abs(ap[s]-bp[s]) for s in ap.keys()|bp.keys())
        assert tv<=2*survive; suffixc+=1
    if m<=12:
        for a in A:
            for b in B:
                for t in range(len(rows)):
                    i=next((i for i in range(1,t+1) if swappable(a,b,rows,i)),None)
                    if i is None:
                        assert all(a[j]>b[j] for j in range(t+1)); nonc+=1
                    else:
                        aa=a[:i]+b[i:]; bb=b[:i]+a[i:]
                        assert aa in W and bb in W and aa[0]>0 and bb[0]==0
                        assert W[aa]*W[bb]==W[a]*W[b]
                        ii=next(j for j in range(1,t+1) if swappable(aa,bb,rows,j))
                        assert ii==i and aa[:ii]+bb[ii:]==a and bb[:ii]+aa[ii:]==b
                    pairc+=1
assert (rowsc,suffixc,pairc,nonc,massc)==(8320,135,15165,7069,135)
print(rowsc,suffixc,pairc,nonc,massc)
~~~

## Appendix B. Exact outward-rounded gap diagnostic

~~~python
P=[[1]]; N=256; checks=0; mx=(0,None)
for m in range(1,N+1):
    n=2*m; L=2*(m&-m); a=P[-1]; q=P[m//2]
    w=((L*sum(a)+(1<<n)*sum(q)).bit_length()+7)//8; z=1<<(8*w)
    def pack(a,s=1):return int.from_bytes(b''.join(v.to_bytes(w,'little')+b'\0'*(w*(s-1)) for v in a),'little')
    x=pack(a)
    for j in range(L.bit_length()-1):x+=x<<(16*w*(1<<j))
    b=pow(1+z,n)*pack(q,2); l=len(a)+2*(L-1)
    data=(x+b).to_bytes(l*w,'little')
    p=[int.from_bytes(data[i:i+w],'little') for i in range(0,len(data),w)]
    P.append(p)
    if m<50:continue
    p=p.copy(); c=l//2; S=1<<32; oldE=old1=old2=U=0
    p[c]-=((-1)**c)*sum(v*((-1)**j) for j,v in enumerate(p))
    for j in range(c):
        a,b=p[j:j+2]; s=a+b
        E=S*a*b*(4*m*s*s+(a-b)**2)//(4*m*s**3)
        g=S*a-E-oldE
        dd=g-2*old1+old2
        U+=max(0,4-dd)
        assert U<=g-2,(m,j)
        rat=U/(g-2) # display only
        if rat>mx[0]:mx=(rat,(m,j,c-j))
        old2,old1,oldE=old1,g,E; checks+=1
assert checks==225735
print(checks,mx)
~~~

Outward rounding justification: the integer g satisfies g-2<=S*literal_g<=g; thus S*literal backward second difference is >=dd-4, and U bounds S times the negative second variation. Integer comparisons are exact, including the central correction.
