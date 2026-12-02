# Deterministic dyadic group damping for the outer shoulder

Root #1; related #86, #126, #134, #136, #138, #139, #140. This is a mathematical partial proof candidate with an executed rational interval certificate, NOT a Lean-certified analytic theorem or a terminal result. The exact path identity is from #126, the positive-core identity from #101/#86, and the real-part Lindeberg estimate and large-tilt/edge estimates are from the mathematical argument in #139 (head dae50e81872c95676b594cb49b0c7a9b590f1e6a). No preceding-row LC/PC premise is used. The new argument reduces the small-tilt threshold by exploiting damping of both types of actual dyadic groups, rather than requiring all useful levels to have very small lags.

## Statement

Write P_m=numB(2m), c=center(2m), C_m=core m. For F=P_m, (1+X)C_m, C_m take q=0,1,2 respectively, with j_0>=1 in the last two cases. Set z=exp(-lambda), L=1/lambda, N=m lambda, w_i=2^i, m_i=floor(m/w_i), t_i=w_i/L, p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)). Define full-path reference mean mu=sum 2m_i w_i p(t_i), variance V=sum 2m_i w_i^2 v(t_i). For

    0<lambda<=1/8, 4096<=N<=2^21, mu=k integral,

the proposed explicit bound is

    F[k]>0, 1-F[k-1]F[k+1]/F[k]^2 >= 1/(12V) >= 1/(12m^2).

This uses the positive core itself, not a signed formal quotient. Combining at paper level with #139's N>=2^21 estimate reduces its noncentral cutoff c-22m to c-13m for m>=1+32(2^23+2)^3. The remaining shoulder and finite rows are not solved.

## Actual lag moments

As in #126/#139, a path has j_i<=m_i, j_(i+1)<=floor(j_i/2); l_i=m_i-j_i. Its factors at level i are 2j_i bits at stride w_i and l_i bits at 2w_i. The tilt law has weights proportional to the product of r_i^l_i where r_i=1-2v(t_i). With E_i the excess over the smallest admissible lag, antitonicity of continuation weights gives Pr(E_i>=a|past)<=r_i^a. Restricting j_0>=1 and deleting q unit bits preserves this statement. For X_i=p(t_i)l_i, Y_i=p(t_i)E_i,

    X_i <= rho_i X_(i-1) + p(t_i)/2 + Y_i,
    rho_i=p(t_i)/(2p(t_i/2)) <= 1/2,
    E Y_i<=1/2, ||Y_i||_2<=1, E exp(X_i/2)<=10.

The last three bounds follow by the geometric tail and conditional exponential-moment iteration as in #139 section 2. In particular E X_i<=3/2, ||X_i||_2<=5/2. Also X_i<=N p(t_i)/t_i identically. Recursing these bounds with the actual rho_i, then taking the minimum with the global and deterministic caps, gives the sharper per-stride upper bounds M_i for E X_i and R_i for ||X_i||_2 used in the reproducer.

The actual mean deficit delta and variance discrepancy satisfy

    ||delta||_2/L <= q p(lambda) lambda + sum_i 2t_i(1-p(2t_i)/p(t_i)) R_i,
    E|V_path-V|/L^2 <= q v(lambda) lambda^2
      + sum_i 2t_i^2 |v(t_i)-2v(2t_i)|/p(t_i) M_i.

These follow from the exact replacement of two w bits by one 2w bit. For B_r the sum of p times stride^r over actual bits, each dyadic group supplies either two w bits or one 2w bit, so

    B_r/(N L^r) <= sum_i t_i^(r-1) max(2p(t_i),2^r p(2t_i)), r=3,4.

The deleted-unit costs are at most 1/8 and 1/128 in the two discrepancy bounds.

## Deterministic group damping and rare-event payment

Let w* be the largest dyadic <=L, u=w*/L in (1/2,1]. All levels indexed by j=-2,...,6, with t=u 2^j, exist in the stated domain (w*>=8 and N>=4096). At level t each of the m_i groups has variance in L^2 units either 2t^2 v(t) or 4t^2 v(2t). Hence no path, regardless of lag size, loses more than replacing every group by the smaller of these. Define good paths by ONLY l_i<=m_i/8 at j=1 and l_i<=m_i/2 at j=2. At these two levels the lower group variance improves to t^2 times

    min(2v(t),(1-beta)2v(t)+beta 4v(2t))

where beta=1/8 or 1/2, respectively; elsewhere beta=1. Floor ratios m_i>= (N/t)(1-t/N) are retained. Unit deletions and omission of any two factors lose at most 4L^2 because x^2v(x)<=x^2 exp(-x)<=4/e^2<1. The attached interval certificate proves for every admissible u and N:

    1 <= V/(NL^2) <= 3/2,
    useful variance j=-2..2 (all paths, after omissions) >= (72/125)V,
    useful variance j=-2..2 (good paths, after omissions) >= (20/27)V,
    useful variance j=-2..0 (all paths, after omissions) >= (6/25)V.

By |1-p+p exp(ix)|<=exp(-2v sin^2(x/2)), and sin(x/2)>=23|x|/48 for |x|<=1, the first two bounds give exp(-s^2/4) and exp(-s^2/3), respectively, with s=theta sqrt(V), whenever |theta|<=lambda/8. They also hold when factors are replaced by their real parts or matching Gaussian factors and up to two factors omitted. The useful variance lower bound is likewise sufficient for the mean-value Gaussian variance replacement. For lambda/8<=|theta|<=lambda/4 the all-path bound and sin(x/2)>=5|x|/12 for |x|<=2 give exp(-s^2/5); for lambda/4<=|theta|<=1/w* the lower j=-2..0 bound gives exp(-s^2/12).

For the bad event use Pr(Y_i>a|past)<=exp(-2(1-p(t_i))a). At j=1, p<=1/3 and rho<=1/2, so E exp(Y_i|past)<=4 and E exp(X_i)<=2*4*10=80. At j=2, p<=1/8 and rho<=1/4 (use exp(-t/2)<=3/8 and y(1+y)/(1+y^2)<=1/2 there), so E exp(3Y_i/2|past)<=7 and E exp(3X_i/2)<=2*7*10=140. Since p(2)>=1/9, p(4)>=1/60 and m_i>=15N/(16t_i), Markov and the union bound give

    Pr(bad) <= 80 exp(-N/154)+140 exp(-N/342).

On bad paths both the actual characteristic function and the reference Gaussian are bounded by the deterministic exp(-s^2/4) at low frequencies. Thus the difference costs at most 2 Pr(bad) exp(-s^2/4) after averaging.

## Real Fourier budget

For 1/w*<=|theta|<=1 take the smallest dyadic w with w|theta|>=1, so w<=w*, w|theta|<=2. In each group the exponents in the modulus bound are at least min(4*(3/16)*(5/12)^2,2*(8/81)*(4/5)^2)>1/8 (use t<=1, sin(x/2)>=5/12 and sin(x)>=4/5 on [1,2]). At least m_i-2>=m/(2w) groups remain after deleting unit bits. This gives exp(-m|theta|/32)<=exp(-sqrt(N)|s|/64), starting at |s|>=sqrt(N). For 1<=|theta|<=pi, on l_0<=m/2 at least m/2 unit bits remain and p_0>=1/4; their modulus is at most exp(-m/48). The other paths have probability <=exp(-m/12) by the geometric tail. Hence use 2 exp(-m|theta|/192)<=2 exp(-sqrt(N)|s|/384), starting at |s|>=8 sqrt(N). These estimates cover the entire lattice Fourier interval.

Apply #139 section 5's real Lindeberg inequality on good paths:

    |Re(phi_path(theta) exp(-i mu theta))-exp(-s^2/2)|
      <= exp(-s^2/3) [
        (|delta theta|+B_3 |theta|^3/6)^2/2
        + B_4 theta^4/6 + |V_path-V| theta^2/2 ].

For completeness: center each Bernoulli bit, bound its imaginary part by p w^3 |theta|^3/6 and its real-minus-matching-Gaussian by p w^4 theta^4/6 using Taylor. A twofold telescoping charges the real-part cubic error in pairs of imaginary factors, retaining damping after two omissions; a single telescope bounds the imaginary part and the real Gaussian replacement. The reference-centering phase costs delta^2 theta^2/2 and the cross term; the variance replacement uses the mean value theorem. No independence of the lags is required.

On any interval of u,N let A,D,B,C bound ||delta||_2/L, E|V_path-V|/L^2, B_3/(NL^3), B_4/(NL^4), and vL<=V/(NL^2), n<=N. The averaged good error is bounded by exp(-s^2/3)(c2 s^2+c4 s^4+c6 s^6), where

    c2=(A^2+D)/(2vL n),
    c4=(A B+C)/(6vL^2 n),
    c6=B^2/(72vL^3 n).

Here the squared mean discrepancy uses the L2 triangle inequality and the mixed term Cauchy-Schwarz; no conditioning division is necessary, since the good indicator is bounded by 1.

Write I_a(r)=integral_0^infty s^r exp(-s^2/a) ds. In addition to the polynomial integrals, for r=0,2 the bad event, three outer regions (the first two have Gaussian tails), and reference tail are bounded by

    2*(80 exp(-n/154)+140 exp(-n/342))*I_4(r)
    + exp(-n/640)*I_10(r) + exp(-n/384)*I_24(r)
    + exp(-n/128)*r!*2^(r+1)
    + 2 exp(-n/96)*r!*12^(r+1)
    + exp(-n/256)*I_4(r).

Indeed s at the first, second, third, fourth region's start is at least sqrt(N)/8, sqrt(N)/4, sqrt(N), 8 sqrt(N), respectively; split each tail exponent in half at its lower endpoint and use sqrt(N)>=64. The Gaussian reference outside the low range is bounded by splitting its exponent as well. For the second-difference Fourier multiplier, |2V(1-cos(s/sqrt(V)))-s^2|<=s^4/(12V); the Gaussian multiplier replacement costs <1/n.

## Rational interval certificate

The companion reproducer partitions u into 256 intervals and N into 72 intervals, using rational arithmetic throughout the bounds (printed decimal approximations only). For y=exp(-t) use Taylor enclosure of exp(t/2^k), reciprocal, and repeated squaring with outward rounding. With t in [tl,tu], bounds on p(t), v(t), rho_i, and the moment summands are obtained from

    p(t)=y/(1+y), p(2t)/p(t)=y(1+y)/(1+y^2),
    v(2t)/p(t)=y(1+y)/(1+y^2)^2.

For the recurrence cap use the upper endpoint of N; for denominator and floors use the lower endpoint or global N0. Include j=-12..6 for upper sums, initializing mean and norm at 3/2 and 5/2. If the actual unit level occurs later, these fictitious terms and initialization only overestimate the actual upper recursion. Missing low t have sum <=1/4096, sum of squares <=1/4096^2, and sum of cubes <=1/4096^3. Thus the omitted low costs in V/(NL^2), A, D, B, C are at most 1/8192, 5/4096, 6/4096^2, 4/4096^2, 8/4096^3. For j>6 the first t is >=64, and sum t^a exp(-t)<=2*64^a exp(-64) for a=0,1,2,3 by monotonicity and geometric ratio. Use R_i,M_i<=N p(t)/t and N<=2^21 there. All high costs fit inside 10^-8 (including variance discrepancy, bounded by 512*2^21*2^-64). The script's combined padding dominates these estimates; note D uses 10^-5, B,C use 10^-6.

Executed result:
    256 * 72 = 18,432 interval pairs.
    V lower >1.31487, upper <1.44836.
    all-path full, good full, all-path low variance ratios
        >0.61471, >0.75243, >0.28941, respectively.
    integrated r=0 error <0.21857, r=2 error <1.04562.
    PASS (all rational comparisons).

The lower variance ratio tests include the omitted-four-bit allowance. This is an interval certificate on continuous parameter boxes, not a finite sample of m,k. The analytic proof converting the boxes to the source statement still requires Lean formalization.

## Curvature and actual index coverage

For h(j)=z^j F[j]/F(z), at integral mu=k the Fourier density and centered-second-difference integrals, multiplied by pi sqrt(V) and pi V^(3/2), respectively, differ from g=sqrt(pi/2)>6/5 by less than 11/50 and 21/20, respectively. In particular h(k)>0 and the latter integral is >1/10 times the former: g-21/20>(g+11/50)/10. Hence h(k-1)+h(k+1)<(2-1/(10V))h(k). Nonnegative coefficients and AM-GM give the claimed relative Turan margin >=1/(12V) since V>=1. The tilt cancels in the ratio and V<=m^2.

For m>=1+32(2^23+2)^3 use the full-path reference saddle interval [4096/m,log(m/2^21)]. Whenever lambda<=1/8, either the present bound or #139 applies; for 1/8<=lambda<=1 we have N>=m/8>=2^21; for lambda>=1, m exp(-lambda)>=2^21. The reference mean decreases continuously and strictly from c to 0. At the upper endpoint mu<2^23 as in #139. At the lower endpoint, strides <=m/4096 contribute at most m to the center deficit using tanh x<=x and the dyadic sum; at most 12 larger strides contribute <=m each. Thus mu>=c-13m. Combine with #139's independent cubic-edge margin for smaller k and reflection about c-1 for C_m. This yields paper-level relative core margin >=1/(12m^2) on the lower region 0<=k<=c-13m and its reflection. The same saddle argument supplies strict LC for the actual P_m on those saddle indices.

## Remaining obstruction and verification status

This is a reduction of the unbounded shoulder from 22m to 13m, not a full solution. In conjunction with the 4H central result (H=2^floor(log2 m)), there is still an outer shoulder of unbounded width between these regimes. There is also a huge finite threshold, and all analytic/interval machinery remains to be translated to kernel-checked Lean. The registered terminal theorem has NOT been added. No existing Lean file or protected path was changed. The local environment has no Lean/lake/elan/gh, and direct GitHub git transport failed DNS; the connector was used for the claim and commits. Required pinned command: python3 scripts/check_research.py --base origin/main. Green CI on this note-only contribution would not verify the mathematical claims. Keep root #1 open.
