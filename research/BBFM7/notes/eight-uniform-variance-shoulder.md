# Eight-uniform fourth-derivative payment for the central-to-saddle shoulder

Root #1; issue #152. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Related #86, #105, #141, #150, #158, #160. During this computation the independent #162 and #163 appeared. In particular #162 proposes stronger range coverage and a smaller row threshold; this is not a claim to be the first closure. The present independent method needs only eight reserved masks, no mixture of tilted and untilted labels, and gives a stronger explicit margin on its smaller region. The initial three-mask approach failed the exploratory linear-cone test; this is a different approach.

**Status: mathematical proof candidate with a bounded-roundoff finite numerical certificate, not a Lean theorem.** The rounding budget and path argument need independent review. No previous-row LC/PC, mixed-slope condition or reverse variation is assumed.

## Target and exact path law

Write P_m=numB(2m), C_m=core m from the positive decomposition in #86, and c_m=center(2m). For q=0,1,2 use F=P_m,(1+X)C_m,C_m respectively. Put H=2^floor(log2(m)). The proposed conclusion is

    m >= 2^20, k integer, 4m <= c_m-q/2-k <= 13m/2
      => F[k] > 0,
         1-F[k-1]*F[k+1]/F[k]^2 > 1/(8192 H^2).

For core this connects the mathematical #141 central and #160 outer shoulders. Unlike those results, it needs no Fourier inversion. It does not prove the finite original-row range, the outer/edge arguments, or the terminal proposition.

Set w_i=2^i and m_i=floor(m/w_i). The literal recurrence P_m=J_m P_(m-1)+(1+X)^(2m) P_floor(m/2)(X^2), J_m=sum_{j=0}^{2 lowbit(m)-1}X^(2j), together with #105 sourceBlock_twoLevel, expands the actual polynomial into paths

    0 <= j_0 <= m, 0 <= j_(i+1) <= floor(j_i/2),
    l_i=m_i-j_i,
    prod_i (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.

Every path has midpoint c_m=sum_i m_i w_i. The unique j_0=0 path is zeroBlock; for q>0 restrict j_0>=1 and delete q unit factors. Those paths all have midpoint c_m-q/2. Under a positive tilt z the path law has weights proportional to prod_i rho_i^l_i, where rho_i=(1+z^(2w_i))/(1+z^w_i)^2. Deleted factors multiply all retained path weights by the same number. Conditional on a path, the factor choices are independent Bernoulli variables under the tilt.

Use N=512, L=H/N=2^s, M=floor(m/L), and y=z^L with y rational in [3/4,1], tau=-N log y <=130, z=exp(-tau/H). Fine indices are i<s. Conditional on the fine choices, the coarse polynomial is literally Q_(M,a)(X^L) where

    a=floor(j_(s-1)/2),
    Q_(M,a)=P_a prod_(r=a+1..M) J_r.

Write p_a(j) for the normalized tilted coefficients of Q_(M,a) at y.

## Fine lag tails and exact mask extraction

For fine i, rho_i=(1+tanh^2(tau*w_i/(2H)))/2 <= 503/1000=:alpha, using w_i/H<=1/(2N) and tanh(x)<=x. Future completion weights are antitone in l_i; comparison of the shifted positive tail sum gives Pr(e_i>=h | past)<=alpha^h for the excess e_i above the minimum admissible lag. The same holds with the core restriction. The minimum is zero for i=0 and at most (l_(i-1)+1)/2 otherwise. For 1<=r<1/alpha and G(r)=(1-alpha)/(1-alpha*r), conditional tail summation gives E(r^e_i|past)<=G(r). Inductively E r^l_i<=G(r)^3: with u=sqrt(r) the required inequality is u G(u)^3<=G(u^2)^2. Equivalently u(1-alpha)(1-alpha*u^2)^2 <= (1-alpha*u)^3. At alpha=1/2 the difference times eight is (u-1)^2(8-u^3-2u^2)>=0 for 1<=u<sqrt(2); the logarithmic derivative of the left/right quotient in alpha is nonpositive, since 1-alpha*u^2<=2u(1-alpha). This proves the assertion for alpha>=1/2.

Call a fine path good if l_i<=m_i/16 for all i<s and l_(s-1)<=64. It has enough actual unit-stride factors to reserve eight at every fine scale (also after deleting q<=2). Moreover M-32<=a<=M. The reserved factors yield exactly U_L(X)^8 with U_L=sum_{j=0}^{L-1}X^j by the dyadic product identity. The remaining fine bit sum is independent of the coarse sum and the mask conditional on the path.

For the first deficient fine level i=s-t (t>=1) write J=2^i, x_s=H/J=N*2^t. All earlier levels still supply eight masks of length J (J=1 is permitted). The event of first deficiency has probability at most G(19/10)^3*(10/19)^(32*2^t+1), using m_i>=N*2^t. At t=1 this also bounds the cutoff failure l_(s-1)>=65 when no earlier level failed. Thus the sum over bad events of x_s^3 times their probabilities is bounded by B_bad<2e-6; the first term plus twice the second suffices, since the subsequent ratios are <=8*(10/19)^128<1/2. All these estimates are uniform in s and require no independence of lag variables.

## A direct conditional mean/variance budget

Let Y be the residual fine sum after mask removal, centered at its own zero-tilt midpoint and divided by H. Write v_i=w_i/H, S0=sum_(i<s)m_i v_i^2. We have

    |S0-M/N^2| <= 2/N^2+2/H.

Indeed sum v_i=1/N-1/H, sum v_i^2<=1/(3N^2), m_i=floor(m/(H v_i)), and |m/H-M/N|<1/N. The all-zero-lag fine centered mean is -sum_i m_i v_i tanh(tau v_i/2). Its error from -tau*S0/2 is at most tau^3/(84 N^3), using 0<=x-tanh(x)<=x^3/3, m/H<2 and sum v_i^3<=1/(7N^3). Replacing two w_i bits by one 2w_i bit changes the centered mean by -v_i*(tanh(tau v_i)-tanh(tau v_i/2)); good l_i<=m_i/16 give total absolute change <=tau(M+1)/(32N^2). The deletion of eight mask bits per scale and q<=2 unit bits shifts the centered mean by at most tau/4*(8/(3N^2)+2/H^2).

Therefore for every good conditional path, mu=E Y belongs to [mu0-e,mu0+e] with

    mu0=-tau*M/(2N^2),
    e=tau*(2/N^2+2/H)/2+tau^3/(84N^3)
      +tau*(M+1)/(32N^2)+tau*(8/(3N^2)+2/H^2)/4.

The conditional variance is bounded by V=17(M+1)/(32N^2), because each bit has variance <=1/4, and the sum of squared scaled strides before deletion is 2 sum_i (m_i+l_i)v_i^2. No fine displacement tail approximation is needed.

## Exact continuous surrogate and the certificate

Let the centered cardinal spline B_8(v)=(1/5040) sum_(r=0..8)(-1)^r choose(8,r)(v+4-r)_+^7. It is C^6, compactly supported, and is the density of the sum of eight independent continuous uniforms on [-1/2,1/2]. In particular its derivatives through order seven (the last almost everywhere) obey |B_8^(j)|<=2^j, by the finite-difference identity for successive uniform convolutions.

With c_M the coarse midpoint set

    g_a(x)=N sum_j p_a(j) y^(Nx+c_M-j) B_8(Nx+c_M-j).

The companion program bounds the ordinary tilted g_a'', not a de-tilted logarithmic derivative cone. It verifies for every M=512..1023 and every target cell indexed by r with

    -ceil(13(M+1)/2) <= r <= -4M,  x in [r/N,(r+1)/N],

that there exists a rational y=n/2^20 among 62 tested tilts such that simultaneously for all actual a in [M-32,M], and all mu in the displayed interval,

    g_a''(x-mu) <= -1 - V F4/2,
    sup over R of |g_a''''| <= F4 <= 10^6.

The verified result covers 986368 continuous cells with zero misses. A row m maps to this range because m/H lies in [M/N,(M+1)/N). The local mean bound uses the worst H=2^20. The certificate uses exact rational Bernstein coefficients for the piecewise-polynomial part of each tilted derivative, plus explicitly budgeted floating-point rounding (see companion). It is not a fully rational interval certificate, and is not executed by Lean.

Here is the new payment: the fourth derivative controls the error of transporting the second derivative through the entire positive fine residual convolution. Taylor's formula with second-order remainder, for the actual conditional residual Y, yields

    E[g_a''(x-Y)] <= g_a''(x-mu)
                      + F4 E[(Y-mu)^2]/2 <= -1.

The linear term cancels because mu=E Y. This needs only conditional variance, not a common score for all fine displacements, nor a high-probability central fine window. In particular the fine fluctuations need not be small relative to the coarse curvature radius.

## Exact grid correction

For v=(n-4(L-1))/L on the integer mask grid, the following identity is exact:

    L*[X^n]U_L(X)^8/L^8 =
      B_8(v)-B_8''(v)/(3L^2)
      +7 B_8^(4)(v)/(120L^4)-B_8^(6)(v)/(140L^6).

Expand (1-X^L)^8/(1-X)^8 and use choose(n-rL+7,7) with numerator u^7-14u^5+49u^3-36u, u=n-rL+4; the factors vanish also at u=1,2,3 and the positive part handles truncation. This proves the formula including cell boundaries.

Writing D=d/dx and J_j=(D+tau)^j g_a, the conditional tilted coarse+mask probability array h has

    H h[k] = A_L [g_a(x)-J_2(x)/(3H^2)
              +7 J_4(x)/(120H^4)-J_6(x)/(140H^6)]
    x=(k-coarse_and_mask_midpoint)/H,
    A_L=(U_L(z)/(L z^((L-1)/2)))^(-8) in [y^4,1].

The normalizer bound follows by centering the uniform weights, AM-GM for the lower denominator bound, and maximum centered weight <=y^(-1/2). This is an exact finite-mask identity, not a local limit approximation.

Let G0=N/(3/4)^4, G4=10^6. From symmetric Taylor at distance one, sup |g_a''|<=G2=4 G0+G4/12. From a one-sided difference of g_a'' at distance one, sup |g_a'''|<=G3=2 G2+G4/2. (The actual sharper G3=G2+G4/2 also follows from the centered difference; use the weaker constant here.) Then

    sup |J_2''| <= G4+2*130*G3+130^2*G2 = K2,
    sup |J_4''| <= (3/4)^(-4) N^7 *16*(2+130/N)^2 = K4,
    Lip(J_6)   <= (3/4)^(-4) N^8 *64*(2+130/N)   = K6.

The last two follow directly from the bounded spline derivatives through seven and the product rule. No eighth derivative of B_8 is needed. Consequently the error of H^3 times the ordinary centered second difference of h from A_L*g_a'' is at most

    G4/(12H^2)+K2/(3H^2)+(7/120)K4/H^4+(1/140)*2K6/H^5 < 1/100.

The last term uses the Lipschitz bound rather than a nonexistent everywhere continuous eighth derivative. The bound is uniform in the grid argument, so it survives conditional residual convolution. On good paths the normalized tilted distribution has scaled second difference at most -0.99 y^4.

## Bad paths and final margin

For a tilted uniform of length J from a first-deficiency event, z^(-(J-1))<=exp(130/(2N))<8/7, so its maximal normalized coefficient is <=8/(7J). Its full first difference has l1 norm <=16/(7J) by monotonicity and zero extension. Applying two first differences to separate reserved masks, then bounding one more mask in sup norm, gives scaled absolute second difference at most (8/7)*(16/7)^2*(H/J)^3 <7*(H/J)^3. This uses at most three of the eight masks and holds also for J=1. Positive convolution cannot increase the norm. Thus the total scaled bad contribution is <=7 B_bad and the bad probability is <=B_bad. (The cutoff failure uses the reserved fine masks at length at least H/(2N).)

For the full tilted array h_F, exact rational scalar bounds give

    H^3*(2h_F[k]-h_F[k-1]-h_F[k+1])
        >= 0.99*(3/4)^4*(1-B_bad)-7 B_bad > 3/10,
    H*h_F[k] <= (4/3)N+2 B_bad <1024.

For the density estimate use one good mask of length L and the first-deficient-scale bound on bad paths. The first inequality implies h_F[k]>0. Let d=(2h_F[k]-h_F[k-1]-h_F[k+1])/h_F[k], so 0<d<=2. AM-GM gives

    1-h_F[k-1]*h_F[k+1]/h_F[k]^2 >= d-d^2/4 >= d/2
      > (3/10)/(2048 H^2) > 1/(8192 H^2).

Exponential tilting cancels in the ratio, establishing the stated paper-level candidate.

## Remaining work

The newly appearing #162 uses a substantially stronger independent exact quadratic transport with a much smaller original-row threshold. This smaller-region alternative has the advantages of only eight reserved masks, a direct variance-based Taylor estimate and a stronger margin constant. It is useful for independent validation of the hardest shoulder, not an additional unique coverage claim after #162. The right next steps are independent review and end-to-end kernel formalization of the stronger coverage chain, and finite closure, not adding conditional scalar lemmas and treating them as source theorems. Local Lean/Lake/elan/gh were absent and direct GitHub DNS failed. The requested local check_research.py, kernel verification and axiom audit cannot be reported as passed. Only new Markdown research notes are added. The original target and all existing source files remain untouched.
