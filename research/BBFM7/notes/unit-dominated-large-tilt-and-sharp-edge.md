# Unit-dominated large-tilt saddles and sharper positive-core cubic edge

Root #1; related #86, #105, #126, #139, #141–#144. Independent mathematical partial proof with executed exact rational continuous-parameter comparisons. Not a terminal theorem or kernel-checked analytic proof. The parallel shifted-mean and unit-tilt claims on #1 appeared during this work; the present argument uses the original unshifted reference saddle, and separately improves the cubic-edge envelope to make the finite-row threshold smaller.

## 1. New bounds

Use the literal P_m=numB(2m), positive core C_m of #86, and (1+X)C_m. Write c=center(2m). For z in (0,1/8], put N=m z, w_i=2^i, m_i=floor(m/w_i), p_i=z^(w_i)/(1+z^(w_i)), v_i=p_i(1-p_i). Define the full-path reference mean and variance

    mu=sum_i 2m_i w_i p_i,
    V=sum_i 2m_i w_i^2 v_i.

For any of the three literal polynomials F, at an integral reference saddle k=mu the proposed unconditional relative margin is

    F[k]>0, 1-F[k-1]F[k+1]/F[k]^2 >= 1/(16V) >= 1/(16m^2),     (A)

on BOTH of the continuous parameter domains

    160 <= N <= 65536,  0<z<=1/8;
     20 <= N <= 160,    0<z<=1/1024.

No smaller-row LC/PC or residual or mixed-slope hypothesis. The exact interval certificate for the two domains is in the companion note.

Independently sharpen #139's positive-core edge estimate from m-1>=32(k+2)^3 to

    m-1 >= 4(k+2)^3, k>=1
    => 1-C_m[k-1]C_m[k+1]/C_m[k]^2 >= 1/(4(k+2)).             (B)

Combining (A),(B) with the mathematical candidates #142 and #143, the ENTIRE outer core region 0<=k<=c-13m (and reflection about c-1) has margin >=1/(16m^2) for every m>=2^19, rather than an enormous threshold of order 2^74. The remaining central shoulder is NOT closed. Nor does this make the remaining finite verification trivial.

## 2. Actual path law and sharper moments

Use the positive path identity of #126, #139, justified by iterating the exact two-level source/prefix identities of #105. A path chooses 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2). Its factors are 2j_i bits of width w_i and l_i=m_i-j_i bits of width 2w_i. For q=0 use all paths; for q=1,2 restrict j_0>=1 and delete q unit bits, obtaining literally (1+X)C_m or C_m. The deleted unit factors multiply each valid path's positive evaluation by the same constant. At z the path weights are proportional to product r_i^l_i, r_i=1-2v_i.

The actual conditional completion sum is antitone in l_i. As in #139, conditional on prior levels the excess E_i above the smallest admissible lag has Pr(E_i>=a|past)<=r_i^a. The smallest lag at i=0 is zero, at i>0 it is at most (l_(i-1)+1)/2. Since p_i<=1/9, geometric tail sums give

    E(p_i E_i | past)<=1/2,
    E((p_i E_i)^2 | past)<=1/2.

For the second inequality multiply by 4(1-p)^2. The difference 2(1-p)^2 - r(1+r) equals 2p(1-4p+2p^2(2-p))>=0 for 0<=p<=1/9. Thus ||p_i E_i||_2<=71/100.

Put X_i=p_i l_i. On every path

    X_i <= rho_i X_(i-1)+p_i/2+p_i E_i, rho_i=p_i/(2p_(i-1)),
    X_i <= N z^(w_i-1)/(w_i(1+z^w_i)).

At level zero the recurrence part is absent, so bounds on E X_0 and ||X_0||_2 are 1/2 and 71/100. The deterministic cap is also used there. At later levels apply the triangle inequality in L1 and L2 and take the minimum with the deterministic cap, as the exact reproducer does. For the upper bound on rho_i use monotonicity of a(1+a)/(2(1+a^2)) on [0,1], with a=z^(w_i/2).

Let delta=mu-mu_path and V_path be the true path variance. Exactly, replacing a pair of w bits with one 2w bit changes its mean and variance. Consequently

    ||delta||_2 <= q p_0 + sum_i 2w_i(1-p_(i+1)/p_i)||X_i||_2 =: A_bound,
    E|V_path-V| <= q v_0 + sum_i 2w_i^2 |v_i-2v_(i+1)|/p_i E X_i =: D_bound.

Here p_(i+1)=z^(2w_i)/(1+z^(2w_i)) also at the last stride; it describes the double bit. The latter absolute value has a fixed sign for z<=1/8, since v_(i+1)/p_i=a(1+a)/(1+a^2)^2 <=9/64 and 1-p_i>=8/9.

For B_r the sum of p times stride^r over actual retained individual bits, use the two alternatives in each of the m_i groups:

    B_r/N <= sum_i w_i^(r-1) max(2 z^(w_i-1)/(1+z^w_i),
                                      2^r z^(2w_i-1)/(1+z^(2w_i))), r=3,4.

Deletion only lowers these. The normalized reference variance is the sum of 2(m_i w_i/m)w_i z^(w_i-1)/(1+z^w_i)^2. Floor lower bounds for w<=8 and upper bounds m_i<=m/w_i are used. All four levels exist because m=N/z>=160.

The reproducer computes bounds vL<=V/N<=vU, A>=A_bound, D>=D_bound, B>=B_3/N, C>=B_4/N on each rational (z,N) box. For each of the five upper estimates the omitted w>=16 dyadic tail is <10^-5: for a=0,1,2,3, sum_(dyadic w>=16) w^a z^(w-1) <= 2*16^a*8^-15 by the ratio bound 2^a*8^-16. Use ||X_i||_2,E X_i<=N z^(w-1)/w, N<=65536 for A,D. For B_r use max<=2^r z^(w-1); for V use 2w z^(w-1). This bounds the omitted tail even if the top actual level is enormous. In particular all the rational lower variance and upper moment bounds apply continuously, not just at grid points.

## 3. Stratified unit-bit damping

Choose the good event l_0<=beta m, with beta fixed on each parameter box; beta<=1/6. The good path has at least 2(1-beta)m-4 unit bits even after deleting q bits and omitting up to two factors. Thus the useful unit variance divided by V is at least

    U_good = [2(1-beta)/(1+z_hi)^2 - 4 z_hi/(1+z_hi)^2/N_lo]/vU.

For |theta|<=1, use sin(|theta|/2)>=23|theta|/48. A centered Bernoulli factor, its real part and its matching Gaussian have modulus at most exp(-529 v_i theta^2/1152) at the unit stride. All other retained factors have modulus <=1. Hence every mixed product with at most two omitted factors has damping exp(-d s^2), s=theta sqrt(V), for d<=529 U_good/1152, d<=1/2. In the full lattice Fourier interval |theta|<=pi the same good actual characteristic function is bounded by exp(-d_h s^2) using sin(theta/2)>=|theta|/pi and d_h<=2(7/22)^2 U_good.

Moderately bad paths beta m<l_0<=m/2 retain at least m-2 unit bits and so are bounded on the ENTIRE Fourier interval by exp(-d_b s^2), with d_b<=2(7/22)^2 [1/(1+z_hi)^2-2z_hi/(1+z_hi)^2/N_lo]/vU. The reference Gaussian obeys this too. The geometric lag tail gives

    Pr(l_0>beta m) <= exp(-2 beta N/(1+z)^2),
    Pr(l_0>m/2) <= exp(-N/(1+z)^2).

For the latter extreme event use the trivial modulus one on the finite Fourier interval. This is a two-stage rare-event charge; no division by the good-event probability and no independence of lags.

## 4. Real Fourier comparison

Use the real Lindeberg inequality of #139, whose proof is a twofold telescoping of products charging imaginary factors in pairs, together with the cosine fourth-order Taylor error and mean-value variance replacement. More explicitly for good paths, center each retained bit at its own mean. Its imaginary part is <=p w^3|theta|^3/6 in absolute value; the difference of its real part from its matching Gaussian is <=p w^4 theta^4/6. Telescope twice for the real part, once for the imaginary part and real/Gaussian replacement. Section 3 ensures the same damping for every product of surviving factors. Multiplying by the reference phase introduces at most delta^2 theta^2/2 and the mixed imaginary error; variance replacement retains the same damping because both variances contain the useful unit variance. This gives

    |Re(phi_path(theta) exp(-i mu theta))-exp(-s^2/2)|
      <= exp(-d s^2)[(|delta theta|+B_3 |theta|^3/6)^2/2
                       +B_4 theta^4/6+|V_path-V|theta^2/2].

Average on the good event using the unconditional L2 and L1 bounds (do not renormalize). For |theta|<=1 the integrated error is bounded by integrating exp(-d s^2)(c2 s^2+c4 s^4+c6 s^6) with

    c2=(A^2+D)/(2 vL N_lo),
    c4=(A B+C)/(6 vL^2 N_lo),
    c6=B^2/(72 vL^3 N_lo).

For the good high range |theta|>=1, s>=sqrt(vL N_lo), bound actual and reference separately by exp(-d_h s^2) and exp(-s^2/2). The tail bound also covers the reference beyond the finite lattice interval. The upper Gaussian tail estimates at a=sqrt(vL N_lo) are

    integral_a^infty exp(-d s^2) ds <= exp(-d a^2)/(2d a),
    integral_a^infty s^2 exp(-d s^2) ds <= exp(-d a^2)(a/(2d)+1/(4d^2 a)).

For the moderate bad event integrate 2 Pr(bad) exp(-d_b s^2) over [0,infty). For the extreme event integrate Pr(extreme) times [1 on (0,pi sqrt(V)) plus the Gaussian over (0,infty)]. These bounds together also control the outside-of-lattice reference tail without missing it: for each path class the reference is compared with that class's mass times the Gaussian, extended to infinity.

For r=0 use Fourier multiplier 1; for r=2 use 2V(1-cos(s/sqrt(V)))<=s^2, with replacement error <=s^4/(12V) integrated against the Gaussian. Thus both scaled real integrals (density and centered second difference) differ from g=sqrt(pi/2) by at most the respective computed errors e0,e2. All integrals of s^(2r) exp(-d s^2) over the positive half-line follow from I(d,0)=sqrt(pi/d)/2 and I(d,2j)=(2j-1)I(d,2j-2)/(2d).

The interval certificate uses pi<22/7, pi>3 and e>27/10. Exponentials are upper bounded by (10/27)^min(100,floor(x)) for exp(-x). All square roots, products, and divisions in the certificate use rational upper/lower bounds or exact integers, including the Gaussian tail constants.

Executed:
- 128 z cells x 51 N cells = 6528 boxes on 160<=N<=65536; errors <0.181146, 1.032237.
- 140 N cells on [20,160] with the full z interval [0,1/1024]; errors <0.185867, 1.099285.
- In every box e0<1/5, e2<111/100, vL>=1 and positive damping.

Let h(j)=z^j F[j]/F(z). At the integral reference saddle k=mu the density is positive since g>6/5 and e0<1/5. The ratio of the centered-second-difference integral to the density integral is at least 9/140: g-111/100 >= (9/140)(g+1/5) for g>=6/5. Therefore h(k-1)+h(k+1) <= (2-9/(140V))h(k). AM-GM and V>=1 show

    1-h(k-1)h(k+1)/h(k)^2 >= (9/140)/V - (9/140)^2/(4V^2) >= 1/(16V).

Tilt cancels, and V<=m^2 by the dyadic geometric sum. This proves (A) at the mathematical/certificate level.

## 5. Sharper cubic edge independently of the Fourier argument

Set M=m-1, K=k+2, t=K^2/M, w(s)=b(s+1) for 0<=s<=M. The exact positive core is sum over j=1..m of tailFactor(m,j)(1+X)^(2j-2)numB(j)(X^2). After undoing the even dilation in the even factor, its degree-l coefficient is between zero and b(j)(2m)^l and its constant coefficient is b(j). To see the upper bound, each actual partition summand of numB(j) is a product of fewer than 2j individual dyadic binomial factors, and the tail contributes m-j finite geometric factors, each with 0/1 coefficients. For coefficient l the possible histograms of nonnegative component exponents inject into ordered words of length l over at most 2m positions. Thus the bound holds even with the actual dyadic capacities.

Write L_r=sum_s choose(2s,r)w(s), S_r=2^r sum_s choose(s,r)w(s). The exact coefficient estimate as in #139 is

    S_r<=L_r<=C_m[r]<=sum_(0<=l<=floor(r/2)) (2m)^l L_(r-2l).

But the ratio estimate in #105 (binomialMoment_ratio_step) is sharper than the half-range corollary used in #139. For a<r<=k+1, monotone w yields B_a/B_(a+1)<=(a+2)/(M-a)<=4K/(3M) if M>=4K. Hence S_(r-d)<=S_r (2K/(3M))^d. The paired binomial identity of #105 for L_r is

    L_r=sum_(d<=r/2) 2^(r-2d) choose(r-d,d) B_(r-d).

Using choose(r-d,d)<=K^d and the sharper moment drop gives L_r<=S_r sum_d (t/3)^d, i.e. (1-t/3)L_r<=S_r. The even-factor series ratio is at most (2m)*(2K/(3M))^2 <= t because m<=9M/8 when M>=8. Applying the leading comparison at every earlier index and summing the geometric series gives

    (1-4t/3) C_m[r] <= (1-t/3)(1-t) C_m[r] <= S_r <= C_m[r].

The verified scaledMoment_margin of #105 gives S_(k-1)S_(k+1)<=(1-1/K) S_k^2, S_k>0. When M>=4K^3, t<=1/(4K); the multiplier 1-4t/3 is positive and

    (1-1/(4K))(1-4t/3)^2 >= 1-1/(4K)-8t/3 >= 1-11/(12K) >= 1-1/K.

Combining the preceding coefficient comparisons establishes (B). This is unconditional in the actual core, with no lower-row PC or LC assumption. The argument uses the exact ratio theorem rather than losing a factor two twice in the even-factor estimate, and does not depend on the new numerical certificate.

## 6. Outer-region cutoff

Assume m>=2^19. Choose lambda=-log(z) from [4096/m, log(m/20)]. In the small-tilt region lambda<=1/8, N_small=m lambda>=4096, so #142 and #143 cover the range. If 1/8<=lambda<=1, N_small>=m/8>=65536, so #143 applies. If lambda>=1 and z>=1/8, N_large=m z>=65536, also #143. If lambda>=1 and z<=1/8, N_large>=20; the present result (A) covers up to 65536 (when N_large<160, z<160/2^19<1/1024) and #143 covers higher counts. Use the stated paper-level results of those PRs, NOT their CI as certification of their mathematical claims.

At the high-tilt endpoint z=20/m, the mean is <=2m z/(1-z)<41. At the low-tilt endpoint lambda=4096/m the deficit from c is <=13m by the argument of #142: small strides w<=m/4096 cost <=m by tanh x<=x and summing powers of two, and there are at most 12 larger strides, each costing <=m. The reference mean is continuous, strictly decreasing, with derivative -V; hence every integer 41<=k<=c-13m is an eligible saddle. For 1<=k<=40, M>=2^19-1>4*42^3=296352, so (B) covers the entire remaining prefix. k=0 is immediate. Reflect for the positive core whose center is c-1. The common outer-region margin is >=1/(16m^2). This reduces the proposed explicit row threshold for the WHOLE noncentral prefix from the huge cubic cutoff in #139/#142 to 524288. The central band thresholds and unbounded gap (roughly 4m to 13m) still require independent work.

For comparison with #86's absorption requirement, a simple counting bound suffices at these large rows: choose independently multiplicities of sizes 2,4,8,16 up to floor(m/(2w)), fill remaining weight with ones. This injects at least m^4/16384 distinct partitions of 2m, exceeding 128m^2 for m>=2^19. A common global positive-core margin of 1/(16m^2) would therefore satisfy the #86 count budget with integer M_margin=16m^2. But our estimate is only outer-region, and a weaker margin elsewhere may require a larger count budget.

## 7. Verification status

The rational certificate was executed locally and passed every asserted inequality. Lean/lake/elan/gh are unavailable, and direct git transport fails DNS. GitHub connector equivalents were used for the branch and claim; the requested board CLI and pinned check cannot run locally. The new Lean file contains only supporting scalar proofs (not the analytic or exact source-level edge theorem); they are uncompiled candidates pending CI. No protected or existing source has been modified. Required next command on pinned checkout: python3 scripts/check_research.py --base origin/main. The proof/refutation of the registered target, the remaining shoulder, finite base, and Lean formalization of the analytic estimates are OPEN. Do not close #1 or treat a green helper/note-only CI as verification of (A) or (B).

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
