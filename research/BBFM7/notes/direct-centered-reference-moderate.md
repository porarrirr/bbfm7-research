# Direct centered-reference comparison on the moderate-tilt domain

Refs #1, #446. This is a **paper proof plus an unverified Lean implementation in progress**, not a verified terminal BBFM7 theorem. The base is the exact audited #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (Research runs 46587606637 and 46608039804). Main was 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The claim is #446 comment 7309031417. No previous Lean files, original definitions or checks are modified.

## Statement reached at the mathematical level

For any natural m >= 10^11, z in [1/3,8/9], let d be the finite binary depth in the literal joint law, let mu be the reference mean at that depth, and let the coefficient index k satisfy k = mu - 4/(1-z). The signed normalized source curvature integral on [0,pi] is strictly positive. Consequently the source coefficient triple is log-concave at this k (in the range where the existing exact Fourier-to-coefficient theorem applies).

This is an unbounded-domain analytical argument. The cutoff 10^11 is a conservative explicit integer, not an empirically chosen grid of tilts. It is smaller than the 10^12 target in #446. It does **not** resolve the smaller-row moderate region, the other tilt regions, or the complete conjecture. The Lean endpoint is not yet present; the mathematical derivation below supplies the missing steps explicitly.

## 1. Fixed centered reference, not a conditional Gaussian

At level i put w_i=2^i, m_i=floor(m/w_i), z_i=z^(w_i),
p_i=z_i/(1+z_i), v_i=p_i(1-p_i), and let l_i be the actual lag.
Write g_p(t)=(1-p) exp(-ipt)+p exp(i(1-p)t).

The exact centered characteristic of a supported path is

    C_l(theta) = product_i g_{p_i}(w_i theta)^(2(m_i-l_i))
                          g_{p_{i+1}}(2 w_i theta)^(l_i).

Its mean is mu-D_l, where

    D_l = 2 sum_i w_i(p_i-p_{i+1})l_i >= 0.

Let C_0 be the all-unmerged reference product (not a change to the distribution of l). The verified centered-bit identity in #410 gives

    phase(theta) = E Re[exp(i(S-D_l)theta) C_l(theta)],
    S=mu-k=4/(1-z) in [0,36].

Every expectation is the literal finite dependent jointExpect in #410, not a product distribution.

Each g has norm <=1. Since |sin x-x|<=x^2 globally (use the cubic sine remainder for |x|<=3 and 1+|x|<=x^2 otherwise), and 1-cos x<=x^2/2, cancellation of the linear term gives

    |Re(g_p(t))-1| <= v_p t^2/2,
    |Im(g_p(t))| <= v_p t^2,
    |g_p(t)-1| <= (3/2)v_p t^2.

For 0<=q<=p<=1 this implies

    |g_q(2t)-g_p(t)^2| <= 6p t^2+3p t^2 = 9p t^2.

Here q=p_{i+1}<=p_i. The finite contraction telescope
|a^n-b^n|<=n|a-b| for |a|,|b|<=1 permits one to keep the common unmerged root factors while comparing all remaining factors. In particular, define

    W_l = sum_i w_i^2 p_i l_i.

Factoring the common root product g_{p_0}(theta)^(2(m-l_0)) from both sides gives

    |C_l-C_0| <= |g_{p_0}(theta)|^(2(m-l_0)) * 9 theta^2 W_l.       (1)

No variance replacement and no conditional Gaussian approximation occurs in (1). This is the core new product comparison implemented in BBFM7DirectReferenceMerge.lean. The literal centered list transport and signed joint phase inequality are in BBFM7DirectReferenceTransport.lean.

## 2. Root damping, including the high arc

The actual root marginal has the one-step geometric tail with ratio
rho=(1+z^2)/(1+z)^2=1-2v_0. Equivalently, its unnormalized lag weights have the form rho^l times a child prefix sum nonincreasing in l. Shift the finite sum by h to get P(l_0>=h)<=rho^h. This uses the literal law, including the continuation, not independent lags.

For z in the stated interval v_0>=3/16, rho<=5/8. Thus

    P(l_0>m/4) <= (5/8)^(floor(m/4)+1) <= exp(-3m/32).

On the complementary event the number of common root factors is >=3m/2. For the deterministic reference after any two omissions the number is also >=3m/2 since m>=4. The exact centered Bernoulli modulus identity gives

    |g_p(t)| <= exp(-v_p(1-cos t)).

On 0<=theta<=1, 1-cos(theta)>=11 theta^2/24 by the fourth-order cosine upper bound; consequently both common-root damping in (1) and the reference retained-two damping are <= exp(-m theta^2/8) (33/256 > 1/8).
On 1<=theta<=pi, 1-cos(theta)>=theta^2/5>=1/5 by the concavity of sine on [0,pi/2] and pi^2<10. Thus the actual full product is bounded by exp(-m/20) on the good root event. On the bad event its norm is <=1 and the comparison difference is <=2.

Taking expectation in (1), on the low arc the comparison error is at most

    9 theta^2 exp(-m theta^2/8) E W_l + 2 exp(-3m/32).               (2)

On the high arc the absolute phase is at most exp(-m/20)+exp(-3m/32).

## 3. A fixed dyadic cutoff gives uniform normalized moment bounds

The exact marginal identities and verified #410 AllTiltDisplacement.actual_scaled_lag_moments and capacity_moments imply for each i, with X_i=p_i l_i,

    E X_i <= min(3/2, z_i m_i),
    ||X_i||_2 <= min(2, z_i m_i).

The second inequality uses sqrt(3)<=2. These are bounds on the original law. They are explicitly connected to jointExpect in BBFM7DirectReferenceTransport.lean.

Put M=10^11, r=8/9, and use the **fixed** dyadic cutoff w=256. For w<256, sum w^2=21845 and sum w=255. For w>=256 use m_i<=m/w. Since successive w double, w r^w has successive ratio <=2r^256<1/4. The exact rational inequality 256 r^256 < 1/200000^2 implies

    sum_{w>=256} w r^w < 2/(200000^2),
    sum_{w>=256} sqrt(w r^w) < 2/200000.

All sums here can be stopped at the finite depth; the infinite series are simply positive geometric upper bounds. In particular

    E W_l/m <= 32768/M + 1/20000000000.                             (3)

For the L2 bound use D_l<=2 sum_i w_i X_i and the verified finite joint Minkowski inequality in #410 (no independence). On the high scales, if x=||X_i||_2, then x<=2 and w x<=m z_i. Multiplying these bounds gives (w x)^2<=2 w m z_i, so w x/sqrt(m)<=2 sqrt(w z_i). On low scales use x<=2 and sqrt(m)>=300000 (since M>=300000^2). Hence

    ||D_l||_2/sqrt(m) <= 1020/300000 + 8/200000.

This product-of-marginal-bounds argument is uniform in m without a logarithm or a carry-class calculation. Since S,D_l>=0 and S<=36,

    E(S-D_l)^2/m <= 36^2/M+(1020/300000+8/200000)^2.               (4)

The high_stride_L2 lemma in the transport module isolates the key scale-normalized estimate. The finite geometric aggregation (3)-(4) still needs Lean transport.

## 4. Reference Gaussian only

Define V=sum_i 2m_i v_i w_i^2, B3=sum_i 2m_i v_i w_i^3,
B4=sum_i 2m_i v_i w_i^4. For a=1,2,3, the sum of w^a r^w over dyadic w is bounded by the first eight terms plus 2*256^a*r^256 (successive ratio <=1/2 after that). Exact rational comparison gives bounds 12,105,1770 respectively. Since m_i<=m/w_i, v_i<=z_i<=r^w_i,

    V<=24m, B3<=210m, B4<=3540m.

Apply the verified RetainedFourier.common_damping_centered_error to the fixed reference with the *actual random* phase H=(S-D_l)theta. Its Gaussian is exp(-V theta^2/2), its fourth error sum is <=B4 theta^4/24, and its imaginary error sum is <=B3 |theta|^3/6. Its retained-two factor is <=exp(-m theta^2/8) on the low arc by section 2. By (a+b)^2/2<=a^2+b^2 the expectation of the reference error is bounded by

    exp(-m theta^2/8) *
       [B4 theta^4/24 + E(S-D_l)^2 theta^2 + B3^2 theta^6/36].

Combining with (2), (3), (4), the actual signed phase is bounded below on [0,1] by

    exp(-V theta^2/2)
      - exp(-m theta^2/8) [m A theta^2+148m theta^4+1225m^2 theta^6]
      - 2 exp(-3m/32),

where

    A = 9(32768/M+1/20000000000)
          +36^2/M+(1020/300000+8/200000)^2
      = 1479613/100000000000.

Only the all-unmerged deterministic reference is approximated by a Gaussian. In contrast to a conditional Gaussian mixture, all conditional variance displacement terms have disappeared from the estimate.

## 5. Integrate the signed curvature

Let K(theta)=2(1-cos theta). It is nonnegative and <=theta^2 globally. On the low arc it is >=(4/5)theta^2. Normalize the signed curvature by multiplying by m^(3/2).

For the positive Gaussian main term integrate just 0<=theta<=1/(3 sqrt(m)). Substitute y=sqrt(m) theta and use V<=24m, and Taylor's lower bound exp(-x)>=1-x+x^2/2-x^3/6 for x>=0 (integral remainder nonnegative). This gives the exact lower bound

    (4/5) integral_0^(1/3) y^2(1-12y^2+72y^4-288y^6) dy
       = 15284/3444525 > 1/300.

For the low-arc errors enlarge the integrals to [0,infinity) with K<=theta^2. The elementary Gaussian recurrence
I_(n+2)=4(n+1) I_n for I_n=integral_0^infty y^n exp(-y^2/8)dy,
and I_0=sqrt(8 pi)/2<3 give I_4<144, I_6<2880, I_8<80640.
The total normalized non-tail error is at most

    144 A + (148*2880+1225*80640)/M
       = 19517157/6250000000.

The low bad-root term and both high-arc terms together cost at most
16 pi m^(3/2) exp(-m/20) <= 51 m^2 exp(-m/20).
By exp(x)>=x^4/24, this is <=51*24*20^4/M^2.

The exact total error is less than 1/300, whereas the main term is greater than 1/300. The margin is >0.00131 (in this normalization). Strict positivity follows for every allowed real z and every m>=M. The exact Fourier-to-coefficient curvature implication in the #410 base then supplies the claimed paper-level source LC, provided the preceding analytical steps are all formalized.

There is no continuous-z cell replay in this proof and no use of the hypothesis whose verification is sought. The only exact finite arithmetic is the universal rational scalar slack and the fixed dyadic tail estimates. The proof does not depend on running external numerical calculations.

## Reproducible exact arithmetic check (Python standard library)

    from fractions import Fraction as F
    r = F(8,9)
    M = 10**11
    for a,B in [(1,12),(2,105),(3,1770)]:
        s = sum((2**i)**a*r**(2**i) for i in range(8))
        s += 2*256**a*r**256
        assert 2**a*r**256 <= F(1,2) and s < B
    assert 256*r**256 < F(1,200000**2)
    assert 2*r**256 < F(1,4)
    assert 300000**2 <= M
    A = 9*(F(32768,M)+F(1,20000000000))
    A += F(36**2,M)+(F(1020,300000)+F(8,200000))**2
    err = 144*A+F(148*2880+1225*80640,M)
    tail = F(51*24*20**4,M*M)
    main = F(4,5)*sum(F((-12)**i,[1,1,2,6][i])*F(1,3)**(2*i+3)/(2*i+3)
                     for i in range(4))
    assert F(22,7)*8 < 36
    assert main == F(15284,3444525)
    assert err+tail < F(1,300) < main

This check was executed successfully in the local environment. It verifies the displayed rational arithmetic only; it is not a Lean kernel check or a proof of the analytical inequalities.

## Verification status and next work

- BBFM7DirectReferenceMerge.lean: candidate centered single-factor and retained-root product comparison.
- BBFM7DirectReferenceTransport.lean: candidate exact original centered-list transport, joint signed phase comparison, true marginal moment bounds and high-stride scale normalization.
- BBFM7DirectReferenceScalars.lean: candidate exact rational arithmetic using norm_num.
- Remaining Lean work: compile and repair these modules; apply the root geometric tail with the literal q=0 law; formalize (3)-(4), the reference list damping and moment sums; transport the integrals in section 5 to the existing Fourier source curvature theorem. In particular no Lean theorem asserting moderate-domain LC is claimed here.

Local Lean/Lake/gh were unavailable and direct Git DNS failed; the mandatory local check_research.py could not be run. Connector-equivalent board actions and a draft stacked PR are used. Do not mark #446 or #1 solved, merge, or count the paper proof as a kernel-verified result before the exact-head verification and remaining theorem are completed.
