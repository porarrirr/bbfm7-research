# Centered lag innovations, signed bit moments, and the small-tilt shoulder

Root #1; refs #86, #105, #126, #139, #142, #143, #145, #148, #149, #150. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Mathematical partial proof candidate, with executed rational continuous-parameter checks. NOT a kernel-certified source theorem or a terminal proof. The concurrent #149 uses a different capped-geometric domination and Gaussian mixture; this note instead uses conditional size-biased moments, a centered nonnegative innovation sum, and a sharp imaginary-bit estimate. No earlier-row LC/PC, reverse variation or mixed-slope hypothesis.

## 1. Proposed theorem

Let P_m=numB(2m), c=center(2m), and C_m be the literal positive core of #86, so P_m=zeroBlock(2m)+(1+X)^2 C_m. For F=P_m,(1+X)C_m,C_m take q=0,1,2 respectively. Let z=exp(-lambda), L=1/lambda, N=m lambda, w_i=2^i, m_i=floor(m/w_i), t_i=w_i/L, p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)). Define the full-path mean and variance mu=sum_i 2m_i w_i p(t_i), V=sum_i 2m_i w_i^2 v(t_i).

For

    0<lambda<=1/128, 224<=N<=4096,
    k=mu-(7/2)L an integer,

the proposed direct result is

    F[k]>0, 1-F[k-1]F[k+1]/F[k]^2 >= 1/(60 V) >= 1/(60 m^2).

Use an actual conditional Gaussian mixture on 224<=N<=512 and a single shifted Gaussian comparison on 512<=N<=4096, with the SAME fixed saddle shift. The exact companion interval checks cover these domains. With the mathematical candidates #142/#143/#148 (or #147 in place of #148), this moves the outer core boundary to c-(35/4)m at m>=2^19. It is stronger than #149's boundary 19m/2, but does not close the remaining shoulder.

## 2. Literal positive path and conditional size-biased bounds

The exact two-level expansion and prefix sum of #105 yield the path model of #126/#139: each path chooses 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2), and has 2j_i independent Bernoulli bits of width w_i and l_i=m_i-j_i bits of width 2w_i at positive tilt. For the positive families q=1,2 exclude j_0=0 and delete q unit bits. The resulting polynomials are literally (1+X)C_m and C_m. Tilting weights the paths by product r_i^l_i with r_i=1-2v(t_i); unit deletions multiply all permitted paths by the same positive factor.

Given the previous lags, write l_i=L_i+e_i with L_i the minimum admissible lag, L_0=0, and |L_i-l_(i-1)/2|<=1/2 for i>=1. The conditional law of e_i has weight proportional to r_i^e W(e), where W is nonnegative nonincreasing, extended by zero after the permissible cap C<=m_i. Indeed feasible suffix sets are nested as l_i increases. The same law applies to the truncated first lag of the positive core.

For any nonnegative increasing f, a distribution on a finite ordered set weighted by an additional nonincreasing nonnegative W has E f no larger than the original law. This follows from expanding the covariance of f and W as half the average of (f(x)-f(y))(W(x)-W(y))<=0 and dividing by E W>0. Apply first to the truncated geometric distribution of e, and second to its SIZE-BIASED law (weights e*r_i^e). Thus

    E[e_i | past] <= E G,
    E[e_i^2 | past] <= (E G^2/E G) E[e_i | past],

where G has weights r^a for a=0..C. If E e_i=0 the second assertion is immediate. Both bounding ratios increase in C and r, by restriction and the same covariance comparison with monotone likelihood ratio. This proves the following usable upper bounds on the conditional mean and on the second/first moment ratio, even if the actual suffix changes with the past:

    E G <= min(r/(1-r), C/2),
    E G^2/E G <= min((1+r)/(1-r), (2C+1)/3).

The geometric terms follow from the untruncated geometric sums, the other terms from comparison to the uniform law on 0..C and its size-biased law. The certificate sometimes evaluates the finite geometric sums themselves at an upper bound on C and r, with outward rounding. This uses neither independence nor equality of the true lag moments.

## 3. Center the nonnegative innovation sum directly

Write h_i=w_i l_i, h_(-1)=h_(d+1)=0, d=floor(log2 m), and extend p_i=p(t_i) to i=d+1. For i<=d, h_i-h_(i-1)=w_i e_i+epsilon_i, |epsilon_i|<=w_i/2, epsilon_0=0. Exact summation by parts as in #145 gives, with mu_J,V_J the actual conditional mean and variance after deletions,

    (mu-mu_J)/L = 2 sum_(i=0..d+1) p_i(h_i-h_(i-1))/L + q lambda p(lambda),
    (V-V_J)/L^2 = 2 sum_(i=0..d+1) t_i p_i(1-p_i)(h_i-h_(i-1))/L
                    + q lambda^2 v(lambda).

In particular the boundary term is retained. Set Y_i=2t_i p_i e_i, nonnegative. For the fixed window j=-12..6 relative to w*=largest dyadic <=L, let M_i and K_i bound respectively E[Y_i|past] and the ratio E[Y_i^2|past]/E[Y_i|past], by Section 2. Levels before the first actual unit level have Y_i=0. Let S be the sum in this window, shift H0=7/2. For i<j, E Y_i Y_j <= M_j E Y_i, by conditioning on the past at j. It follows by expansion that

    E[(S-H0)^2]
       <= H0^2 + sum_i max(0, K_i+2 sum_(j>i) M_j-2H0) M_i.     (M)

This is a centered bound on the actual dependent innovations, not a bound on the distance from the mean of a dominating law. The negative linear term is kept and no lower estimate of the true lag mean is needed. In a box t in [tl,tu], p in [pl,ph], r<=rh, N<=U, the untruncated/uniform bounds give

    M_i<=min(tu rh/(1-ph), U ph),
    K_i<=min(tu (1+rh)/(1-ph), 2 ph (2U+tu)/3)

as choices of upper bounds; equivalently use the right-hand sides for M_i,K_i. For cap floor(U/tl)<=256, evaluate upper bounds on E G, E G^2/E G directly, multiplying by 2 tu ph, then take the smaller bound.

The difference between the full deficit and S consists of the rounding contribution of norm <=sum_i t_i p_i, the unit deletion <=1/128, the omitted innovations, and the end boundary <=2N p_(d+1). For j<-12 the omitted sum of t_i is <=1/4096, and the geometric inequalities give E Y_i<=t_i and E Y_i^2<=4 t_i^2; hence its norm is <=2/4096. The omitted low rounding sum is <=1/8192. At j>6 the first t is >=64; deterministic e_i<=N/t_i gives sum of omitted Y_i <=4N exp(-64), and sum t_i p_i <=128 exp(-64). The final boundary has t_(d+1)>N>=224. These omitted costs together are <1/1000 (use e>27/10). Consequently the certificate's A satisfies

    ||(mu-mu_J)/L-7/2||_2 <= A
       = sqrt(upper bound in (M)) + sum_window tu ph + 1/128 + 1/1000.

For the single-Gaussian regime the variance discrepancy is bounded in L1 by

    E|V-V_J|/L^2 <= sum_window tu (1-pl)(M_i+tu ph)+1/10000 = D.

This is the second summation by parts identity, triangle inequality, rounding, and the same deterministic high tail. The omitted low sum of squares costs <1/10^6, the q deletion costs <=1/32768, and the other tails <1/10^8, so the padding suffices. For the mixture regime we instead need only the POSITIVE variance discrepancy. The direct lag formula gives

    E(V_J/V)<=1+Dpos/(vL N),
    Dpos >= sum_i t_i^2 max(0,4v(2t_i)-2v(t_i)) E l_i.

The recurrence p_i l_i<=p_(i-1)l_(i-1)/2+1/4+p_i e_i and E p_i e_i<=1/2 imply E l_i<=3/(2p_i), also <=N/t_i. Use the minimum and pad 1/10^5 for omitted terms: low t has E l<=9/2 and t^2 coefficient <=1, high t has positive part <=4v(2t) and the deterministic cap. Unit deletions only decrease V_J.

## 4. Signed Bernoulli moment and deterministic damping

For a centered Bernoulli characteristic factor f with probability p<=1/2, argument x=theta*w and v=p(1-p),

    |Im f| <= v(1-2p)|x|^3/6,
    |Re f-exp(-v*x^2/2)| <= v*x^4/24.

The first is sharper than the third ABSOLUTE centered moment used in #149. Indeed Im f=v*x*(sinc((1-p)x)-sinc(p x)), where sinc a=integral_0^1 cos(au) du, including at zero. The derivative bound |sinc'(a)|<=|a|/3 follows by differentiating under the finite integral and |sin y|<=|y|. Integrate between p|x| and (1-p)|x| to get the displayed inequality. The second is the fourth-centered-moment Taylor inequality v(1-3v)x^4/24 plus the Gaussian quadratic remainder v^2*x^4/8. They sum to v*x^4/24.

Each group at t supplies two t bits or one 2t bit. Thus B_3 (sum of w^3 v(1-2p) over actual bits) and B_4 (sum of w^4 v) have bounds

    B_3/(NL^3) <= sum_i t_i^2 max(2v(t_i)(1-2p(t_i)),8v(2t_i)(1-2p(2t_i))) =: B,
    B_4/(NL^4) <= sum_i t_i^3 max(2v(t_i),16v(2t_i)) =: C.

Use interval upper bounds and padding 1/10^6 each. At low t, use v<=1/4 and sum t_i^2 <=1/4096^2; at high t use v<=exp(-t) and geometric ratios of successive t^a exp(-t), a<=3. Similarly vL<=V/(NL^2)<=vU from the floor lower bound for j=-6..6 and upper bound using j=-12..6 plus 1/8192+10^-8. All j=-6..6 exist since L>=128,N>=224. The certificate gives vL>=1,vU<=3/2.

For s=theta sqrt(V), beta=|theta|L, |f|<=exp(-2v sin^2(x/2)). Replacing f by its real part or the corresponding Gaussian only decreases this upper bound. For beta<=b, the group exponent lower bound is beta^2 t^2 times

    min(v(t) max(0,1-(t b/2)^2/6)^2,
        2v(2t) max(0,1-(t b)^2/6)^2).

Use sin y>=y-y^3/6 whenever that lower bound is nonnegative, and zero otherwise; this is valid for absolute phases by symmetry. Sum the groups j=-6..6 using floor m_i>=N/t_i-1. Deleting q<=2 unit bits and omitting at most two arbitrary other bits costs at most (14/25) beta^2, because t^2 v(t)/2<=2/e^2, plus <=lambda^2/4 for the unit deletions, and 4/e^2+1/(4*128^2)<14/25. Hence each product, including the intermediate products of the two telescopes, is <=exp(-d_b s^2) when the corresponding certificate inequality is satisfied. There is no exceptional path event in this region.

For b=1/4,1/2,1,2,4, the certified d_b are respectively .329,.31,.26,.16,.08 on 224<=N<=512; the first improves to .33 on 512<=N<=4096. Also for the Gaussian mixture,

    a_min <= V_J/V for every path,

by using the same group sum at beta=0, multiplied by 2, subtracting only the q unit deletion variance <=1/32768 in units L^2. The exact calculation gives a_min>3/5.

For beta>=4 and |theta|<=1 choose a dyadic w with |theta|w in [1/2,1], necessarily w<=L/4, w<=m. Then t<=1/4, v(t)>=.24, v(2t)>=.23 (use e^(1/4)<4/3 and e^(1/2)<5/3). With a=|theta|w, the group exponent is >=a^2/5 since sin(a/2)>=23a/48 and sin(a)>=5a/6. Thus floor count and q deletions give |phi(theta)|<=4 exp(-N beta/10). In s units use vU<=3/2, split off exp(-N/5) at beta>=4 and retain exp(-s/2) (sqrt(N)/(20 sqrt(3/2))>=1/2 at N>=224).

For 1<=|theta|<=pi, on l_0<=m/2 at least m-2 unit bits remain, each has v>=.24 and sin^2(theta/2)>=1/5 (in fact sin(1/2)^2>.22), giving damping <=exp(-m/12) for m>=128*224. The complement has probability <=r_0^(m/2)<=exp(-m/4) since r_0<=.52. Therefore the entire remaining integral with normalized weight s^r, r=0,2, costs at most 2(pi m)^(r+1) exp(-m/12)<10^-10, using V<=m^2 and monotonicity for m>=28672. This covers the full lattice Fourier interval. The reference tails beyond beta=1/4 are separately charged.

## 5. Two real Fourier comparisons, one saddle

Write h(j)=z^j F[j]/F(z), k=mu-(7/2)L. All conditional path means and variances are for the actual path after q deletions. Inversion at integer k gives

    b'=pi sqrt(V) h(k)=integral_0^(pi sqrt V) Re psi(s) ds,
    d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))
       =integral_0^(pi sqrt V) 2V(1-cos(s/sqrt V)) Re psi(s) ds.

Here psi(s) is the characteristic function centered at k. The lattice multiplier is between zero and s^2 and differs from s^2 by <=s^4/(12V).

For 224<=N<=512 let a_J=V_J/V, b_J=(mu_J-k)/sqrt V and retain the actual Gaussian mixture G(s)=E exp(i b_J s-a_J s^2/2) as in #149. It has exact second-derivative integral

    integral_0^infty s^2 Re G(s) ds
       = g E[a_J^(-3/2)(1-b_J^2/a_J) exp(-b_J^2/(2a_J))],
    g=sqrt(pi/2).

The elementary (1-x) exp(-x/2)>=1-3x/2 for x>=0, convexity of a^(-3/2), and its tangent at 1 yield the lower bound

    g [1-(3/2)Dpos/(vL N) -(3/2)A^2/(vL N a_min^(5/2))].   (G)

Unlike comparing to a single Gaussian, the full phase-square and variance difference have already been integrated exactly. At beta<=1/4, telescope the centered characteristic product into real parts twice for the real error: the real part of any term with one imaginary factor requires a second imaginary factor. Each residual product after omitting these factors retains Section 4's damping. Hence the pair error is bounded by half the square of the sum of imaginary bounds. A single telescope bounds the imaginary error, and the real-to-Gaussian product error uses the fourth-order bound. Multiplication by the conditional phase costs at most |b_J s| times the imaginary error. Averaging and Cauchy-Schwarz give

    |Re psi-Re G| <= exp(-d s^2)(c4 s^4+c6 s^6),
    c4=(A B/6+C/24)/(vL^2 N),
    c6=B^2/(72 vL^3 N).

For 512<=N<=4096 compare instead to a single Gaussian exp(-s^2/2). The same telescope pays the phase-square via |1-cos(b_J s)|<=b_J^2 s^2/2 and uses mean value on the variance exponential; its derivative retains the all-path damping because min(V_J,V) supplies the deterministic group variance lower bound. Therefore add c2 s^2 with c2=(A^2+D)/(2vL N) to the preceding polynomial. Both regimes use the SAME shifted k.

Define I_d(r)=integral_0^infty s^r exp(-d s^2) ds. Bound the low error with the corresponding full integrals. For each beta interval [x,2x] with x=1/4,1/2,1,2, use the upper Gaussian tail at a=sqrt(vL n)x with d the envelope at 2x. For r=0,2 use respectively

    tail_0(d,a) <= exp(-d a^2)/(2d a),
    tail_2(d,a) <= exp(-d a^2)*(a/(2d)+1/(4d^2 a)).

Add the high beta>=4 tail 4 exp(-n/5) I_exp(r), I_exp(0)=2, I_exp(2)=16, and the last interval 10^-10. In the mixture case reference tail uses a_min/2 and start beta=1/4, multiplier error I_(a_min/2)(4)/(12vL n), and density upper bound I_d(0) plus actual tails. In the single Gaussian case compare b',d' to g and use the reference exp(-s^2/2) tail and multiplier error <=1/n. All omitted reference mass is covered.

## 6. Exact interval results and Turan conversion

Two companion Python 3 scripts enclose exp(-t) via positive Taylor series on [0,1] and repeated outward-rounded squaring, use exact Fraction arithmetic and integer square roots, and upper bound exp(-y) by (10/27)^min(100,floor y). The finite geometric powers use exact outward-rounded integers on denominator 10^18. The upper and lower Gaussian constants use 3<pi<22/7. The Gaussian integrals follow from I_d(0)=sqrt(pi/d)/2 and I_d(2j)=(2j-1) I_d(2j-2)/(2d). The lower bracket in (G) is asserted positive before multiplication by 6/5<g. All comparisons are exact; decimal output is only descriptive.

Executed mixture certificate in two batches (u cells 0..159 and 160..255): 256 u cells x 60 N cells covering [224,512], 15,360 boxes, all passed. Upper b'<1.546418 and lower d'>0.1056409. The actual assertions are b'<3 and d'>1/10. The first long process timed out after printing its completed row-160 result; the second independently completed rows 160..255. No missing cells, and the first 160 rows had min >.12239. The companion reproducer supports explicit row ranges.

Executed single-Gaussian certificate: 128 u cells x 48 N cells covering [512,4096], 6144 boxes, all passed. Errors |b'-g|<.186628 and |d'-g|<.972684; exact assertions <19/100 and <1. Thus b'>0, d'/b'>1/7 (in particular >1/30). In both regimes d'>0 implies h(k)>0 from nonnegativity, and t=(2h(k)-h(k-1)-h(k+1))/h(k)>1/(30V), t<=2. AM-GM gives

    1-h(k-1)h(k+1)/h(k)^2 >= t-t^2/4 >= t/2 >=1/(60V).

The tilt cancels in the coefficient ratio and V<=m^2 from sum dyadic w_i<2m and v<=1/4. This proves the proposed statement at the mathematical/certificate level, not in Lean.

## 7. Index coverage and remaining obstruction

At m>=2^19 vary lambda over [224/m,4096/m]; all lambda<=1/128. The shifted mean k(lambda) is continuous (indeed derivative -V+(7/2)/lambda^2<0 in this regime). The shift is the same across the overlapping exact boxes and both comparison regimes. At the large endpoint k<mu(4096/m), so the interval overlaps #142's unshifted small-tilt saddle candidate. At the small endpoint,

    (c-k)/m <= sum_(j>=0) tanh(112/2^j) + (7/2)/224
             < 7 + 3/4 + 7/8 + 1/64 <35/4,

where j=0..6 contribute at most 7, j=7 has tanh(7/8)<3/4, and the remaining geometric sum bounds tanh by its argument. Thus every lower index from c-(35/4)m to the existing outer prefix is covered. Combining at paper level with #142/#143 and #148 (or #147) gives lower core margin >=1/(60m^2) through c-(35/4)m and its reflection about c-1, for m>=2^19. All dependent mathematical analytic results still require Lean proof. The central-side #140/#141/#144/#150 candidates do NOT reach this radius for all mantissas. The intermediate shoulder, feasible finite-row closure, and full analytic Lean formalization remain open. No terminal theorem is added.

## 8. Verification status

Local Lean/lake/elan/gh unavailable and git DNS resolution failed. Connector equivalents used for the claim and branch. The new Lean module only supplies scalar algebra candidates and does not formalize (M), the path law, Fourier inversion or the interval certificate. The required pinned command python3 scripts/check_research.py --base origin/main cannot run locally; request Research CI and independent mathematical review. No protected or existing source was modified, no placeholder or new axiom introduced. Keep root #1 open. A green elementary-lemma CI would not verify the source theorem.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
