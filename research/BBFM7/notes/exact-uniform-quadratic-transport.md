# Exact three-uniform transport: the central region and remaining shoulder

Root #1; related #86, #101, #105, #134, #140, #141, #149, #150, #158, #159, #160. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Independent mathematical proof candidate with an exact integer certificate, NOT a Lean-certified source theorem. No earlier-row LC/PC, mixed slope, reverse-Bernoulli variation, Fourier inversion, Gaussian approximation, or B-spline derivative certificate is a premise.

## 1. Quantified target

Write P_m=numB(2m), C_m=core m in the exact positive decomposition P_m=zeroBlock(2m)+(1+X)^2 C_m, and c_m=center(2m). For q=0,1,2 respectively use F=P_m,(1+X)C_m,C_m. Let mu_m(z)=sum_i 2 m_i w_i z^w_i/(1+z^w_i), with w_i=2^i, m_i=floor(m/w_i). This is the reference all-zero-lag mean, not the actual path-average mean.

The target of the certificate in the companion note is the following unconditional mathematical result:

    m >= 2048, integer k with
    mu_m(exp(-128/m)) - 5m/128 <= k <= c_m-q/2
      => F[k]>0,
         1 - F[k-1]F[k+1]/F[k]^2 >= 1/(2^31 m^2).

Reflection gives the upper side of the actual symmetric positive polynomials. For the source P_m alone the proof works already at m>=512. This is a continuous coverage of integer indices of every such row, not tests of finitely many original rows. It would connect to the independent outer-region analytic candidates #159/#160 and then #149/#158, without using the prior central/shoulder Fourier-spline arguments. All those analytic results must still be independently reviewed and formalized; no terminal conjecture is claimed.

## 2. Exact path decomposition and coarse cut

Iterating the protected recurrence and the exact two-level identity from #105 gives the actual paths 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2), l_i=m_i-j_i, with polynomial

    prod_i (1+X^w_i)^(2m_i-2l_i) (1+X^(2w_i))^l_i.

The unique j_0=0 path is zeroBlock. For q>0 restrict j_0>=1 and delete q unit factors. Thus we use actual positive quotients, not signed inverse series.

Set H=2^floor(log2 m), W=H/256=2^s, M=floor(m/W). For m>=2048, W>=8 and 256<=M<=511. For P_m only W>=2 is enough. Condition on the fine choices i<s. Their tilted independent bit sum is X_f; at the coarse scale the exact remaining polynomial is

    Q_(M,a)(X^W),    a=floor(j_(s-1)/2),
    Q_(M,a)=P_a prod_(r=a+1..M) J_r,
    J_r=sum_(j=0..2 lowbit(r)-1) X^(2j).

The law at z in (0,1] is weighted by the actual polynomial evaluations. Put y=z^W, t=-log y. All certificate tilts y are rational in [3/8,1]. Their W-th roots need not be rational. Conditioned on a fine path the coarse law is the literal Q_(M,a) tilted at y, and the fine sum is independent of it. Denote its normalized coefficients by p_a(j). The all-zero-lag fine mean is mu_f, and exactly

    mu_m(z)=mu_f+W mu_M(y),   c_m=c_f+W c_M,
    mu_f(1)=c_f.

All statements hold for each q family. The q deleted bits multiply retained path weights by the same factor (1+z)^(-q).

## 3. Source-specific unconditional moment and tail budgets

Under the tilt the path law is proportional to prod_i r_i^l_i, r_i=(1+z^(2w_i))/(1+z^w_i)^2. Conditional on past choices, the total future completion weight is antitone in the current lag; shifting the positive tail sum gives Pr(e_i>=h | past)<=r_i^h for the excess over the minimum allowed lag. This remains true with the additional core restriction. Moreover

    l_i <= (l_(i-1)+1)/2+e_i, l_0=e_0.

For i<s, z^w_i>=sqrt(y)>=3/5. The ratio r_i<=17/32<8/15=:alpha. Geometric moments give E(e_i|past)<=8/7 and E(e_i^2|past)<=184/49<4. Minkowski and the recurrence give ||l_i||_2<=5 uniformly, with no independence of lag choices required.

For 1<=v<1/alpha, let G(v)=(1-alpha)/(1-alpha*v). Conditional tail summation yields E(v^e_i|past)<=G(v). Iterate l_i<=1+sum_(j<=i) 2^(-(i-j)) e_j. Since log G(exp(u)) is convex and zero at u=0, the factors beyond the first in the resulting product are <=G(sqrt(v))^2. Thus E v^l_i <= v G(v) G(sqrt(v))^2. At v=7/4, G(v)=7, G(sqrt(v))<=G(4/3)=21/13, so E v^l_i<33.

For the near-central certificate tilts y>=9/10 one may instead take alpha=501/1000, since sqrt(y)>=18/19 and (1+(18/19)^2)/(1+18/19)^2<alpha. With v=19/10, G(v)<11 and G(sqrt(v))<=G(7/5)<2, hence E v^l_i<100. Both are unconditional bounds.

Let delta_i=w_i/W. Conditional on a fine path J, the fine mean mu_J and variance V_J (including the q deletions) satisfy the exact replacement formulas

    d=(mu_f-mu_J)/W
      =sum_(i<s) 2 delta_i l_i (p_i-p_(i+1)) + q p_0/W >=0,
    V_J/W^2=V_f/W^2+
      sum_(i<s) delta_i^2 l_i(4v_(i+1)-2v_i)-q v_0/W^2,

where p_i=z^w_i/(1+z^w_i), v_i=p_i(1-p_i).
Since t<1, p_i-p_(i+1)<=t delta_i/4; sum delta_i^2<1/3. Thus ||d||_2<=5/6+1/W<1 for W>=8 (q=0 needs no lower W beyond W>=2). Also

    V_f/W^2 <= (M+1)/2,
    E V_J/W^2 <= (M+1)/2+2.

The first follows from m_i<=(M+1)/delta_i and sum delta_i<1. The second follows by bounding 4v_(i+1)-2v_i<=1 and E l_i<=5. These are direct unconditional moment bounds for the actual fine law.

## 4. Exact pure uniforms, not a Gaussian approximation

Call a fine path sufficient if l_i<=m_i/2 for every i<s. Each such level has at least m_i>=2M>=512 single bits (also after allowing q<=2 deletions, there are at least 510). Reserve 131 copies at every fine scale. The binary product identity gives 131 exact independent tilted uniform masks of length W, because

    prod_(i<s) (1+X^w_i)=1+X+...+X^(W-1).

Three masks are kept untouched; 128 are available for classification. A normalized tilted uniform T(u)=z^u/sum_(v=0..W-1)z^v satisfies T(u)>=y/W. Thus it is exactly the positive mixture y U+(1-y)R, where U is the unbiased uniform on {0,...,W-1} and R is a probability law. At y=1 every label is pure. Sample the 128 labels independently. On at least three pure labels, keep the first three pure uniforms, and put every other fine bit into a residual sum R_f. Conditioned on the fine path and labels, those three uniforms are independent of R_f and of the coarse law. This construction is exact: it does not change the tilted coefficient distribution.

The good event G consists of fine sufficiency, coarse cutoff a>=M-32, and at least three pure labels. The cutoff failure requires l_(s-1)>=65. On first fine deficiency at level i=s-u (u>=1), all earlier levels still supply three tilted uniforms of length 2^i. Its probability is at most C r^(2^(u-1) M+1), where (C,r)=(33,4/7) generally and (100,10/19) for y>=9/10.

A tilted uniform of length J has sup norm <=1/(y J) and its full first difference has l1 norm <=2/(y J), by monotonicity and zero extension. Hence convolution with three such masks and any other positive normalized law has centered second difference absolute value <=4/(y^3 J^3). This also holds for J=1. For cutoff and label failures on sufficient paths use the three untouched masks of length W. For a first deficiency, charge at its actual scale, not a fixed probability times W^3.

The following exact rational bounds pay all bad events. With p=3/8 (or 9/10), (C,r) as above, set

    T = C r^65 + sum_(j=0..2) choose(128,j) p^j (1-p)^(128-j)
                    + 16 C r^257.

The last term bounds sum_(u>=1) 2^(3u) Pr(first deficiency at s-u): the first term is 8 C r^257, and successive ratios are <=8 r^256<1/2. Classification uses monotonicity of the binomial lower tail in its success parameter. Then the bad probability <=T and the absolute bad contribution to W^3 times the centered second difference <=4T/p^3.

Exact fractions give, respectively,

    p=3/8:  T<10^-13, 4T/p^3<10^-12;
    p=9/10: T<10^-15, 4T/p^3<10^-14.

The approximate curvature costs are 3.991e-13 and 4.173e-16. Also the entire tilted distribution has sup norm <=3/W: sufficient paths use at least one untouched tilted uniform; the remaining first-deficiency cost is bounded by sum 2^u Pr, which is smaller than the displayed weighted tail.

## 5. The decisive exact second-difference identity

Write U_W(X)=sum_(u=0..W-1) X^u. Then

    (1-X)^2 U_W(X)^3 = (1-X^W)^2 U_W(X).

This elementary identity is the replacement for all Fourier and derivative approximation in this argument. For a fixed residual fine value R_f=r, the good conditional tilted law is p_a(X^W) U_W(X)^3/W^3 shifted by r. Set Delta_a(j)=2p_a(j)-p_a(j-1)-p_a(j+1) (zero extension). The exact centered second difference at k is

    W^-3 Delta_a(j),    j=floor((k+1-r)/W)-1.

Indeed in the remaining single uniform there is a unique residue u=(k+1-r) mod W. Consequently

    j = (k-r-3(W-1)/2)/W + epsilon,  |epsilon|<=1/2.

There is no error from lattice aliases or high frequencies. Conditional mean transport replaces an unbounded derivative budget by a quadratic moment budget.

## 6. What the finite certificate verifies

For a given M and rational tilt y, choose an integer xi_a for each actual prefix a=M-32..M (the mode of a rounded array is convenient but exact maximality is not assumed). Find B>0 and integer R2 with

    Delta_a(j) >= B (R2-(j-xi_a)^2)

for every a and every integer j, including the immediate support endpoints. Define nonnegative integers Dplus=max_a(0, xi_M-xi_a-(M-a)) and Dminus=max_a(0, xi_a-xi_M). Choose a nonnegative integer gamma, and a rational h>=0 satisfying

    S0=(M+1)/2+2+(Dminus+gamma)^2
                     +(7/2+max(0,Dplus+1/2-gamma))^2,
    (sqrt(S0)+h+1/2)^2 <= R2-2.

The exact integer certificate uses B>=2^-38 if y<9/10, B>=2^-44 otherwise. It also checks h>=1/2, R2<10^9. This is an absolute quadratic envelope of the actual tilted second difference, not a conditional log-concavity premise.

Why this proves actual curvature at all integer k with |k-K|<=h W, where K=mu_f+W(xi_M-gamma):

    j-xi_a=(k-K)/W
        + (mu_f-r-3(W-1)/2)/W+xi_M-xi_a-gamma+epsilon.

Given the fine path and labels on G, the sum of the three selected pure uniforms has mean 3(W-1)/2. Jensen shows that the second moment of the middle expression (excluding (k-K)/W and epsilon) is no larger than the second moment obtained by replacing r+3(W-1)/2 with the actual X_f. The good event depends on fine paths and labels, not on the sampled uniform values. Removing the label restriction on sufficient paths with a>=M-32 can only increase the nonnegative expectation.

Condition on a fine path. The second moment of the latter expression equals V_J/W^2+(d+xi_M-xi_a-gamma)^2. Since 0<=M-a<=(l_(s-1)+1)/2, the variable x=d+xi_M-xi_a lies between -Dminus and d+(l_(s-1)+1)/2+Dplus. Thus

    (x-gamma)^2 <= (Dminus+gamma)^2
       +(d+l_(s-1)/2+max(0,Dplus+1/2-gamma))^2.

Using the unconditional bounds ||d||_2<=1 and ||l||_2<=5 gives exactly S0 above (conditional variance is averaged as variance, not added to the mean error by Minkowski). Finally include the index rounding and k displacement by Minkowski on the subprobability G:

    E[1_G (j-xi_a)^2] <= (sqrt(S0)+h+1/2)^2 <= R2-2.

So the good contribution to W^3 times the centered second difference is at least B(R2 Pr(G)-(R2-2)). The bad curvature bound from Section 4 and R2<10^9 show the total is strictly larger than B, in either tilt regime. Indeed B>=2^-38 and bad cost <10^-12 for the general regime; B>=2^-44 and bad cost <10^-14 near the center. With normalized actual tilted coefficients H_k, we have

    2H_k-H_(k-1)-H_(k+1)>2^-44/W^3,   H_k<=3/W.

Nonnegativity implies H_k>0. The arithmetic-geometric mean inequality then gives relative Turan margin >= (2H_k-H_(k-1)-H_(k+1))/(2H_k)>1/(2^47 W^2)>=1/(2^31 m^2), since m>=256W. The exponential tilt cancels from the ratio. This is strict ordinary LC, independent of smaller-row PC/LC.

## 7. Coverage of whole integer intervals and overlap

The exact program selects adaptive rational tilts y=n/4096. Its decisions about proposed tilt steps may use floating point; every accepted envelope, h, endpoint, and interval overlap is verified by integer/rational comparisons. The intervals have real center K=mu_f(y)+W(xi_M-gamma) and radius h W. The all-zero-lag fine mean derivative with respect to log y, in units W, is V_f/W^2<=(M+1)/2. Thus for adjacent tilts y,y' with selected centers xi,gamma, a sufficient overlap condition checked by the program is

    |(xi_M-gamma)-(xi'_M-gamma')|+
      (M+1)|y-y'|/(2 min(y,y')) <= h+h'.

At y=1, check |c_M-xi_M+gamma|+1<=h. Since mu_f=c_f, this contains the true center c_m-q/2 for all q. For the final tilt verify -log(y)>=128/M by the first 12 positive terms of the series in 1-y. Also verify with the exact rational reference coarse mean

    xi_M-gamma-h <= mu_M(y)-5(M+1)/128.

For each original row m with floor(m/W)=M, t=-log(y)>=128/M>=128 W/m, hence z=y^(1/W)<=exp(-128/m). The all-zero-lag reference mean is increasing in z. The lower endpoint of the final interval is therefore <=mu_m(exp(-128/m))-5m/128. Together with adjacent overlaps and the initial center check, this proves every lattice index in Section 1, including the endpoints, for every W in the stated range. No approximation to mu_f itself is used in the finite program.

This also overlaps the #160 candidate at N=128 (that candidate uses the smaller shift 3m/128), and #159 at N=128 (shift 5m/128). At the mathematical level, if the independent #160/#149/#158 outer and edge arguments are correct, the entire infinite large-row range now has coverage without a central gap; the #160 cutoff is m>=2^19. If the #159 full certificate and all overlaps are completed, the combination can potentially use the much lower #158 outer cutoff m>=8192. These are combinations of unformalized arguments, not theorems accepted by Lean. The finite original-row base and rigorous analytic/certificate formalization remain essential.

## 8. Verification boundary

The companion reproducer uses the exact source recurrence, GMP carry-free integer packing, rigorously truncated 62-bit mantissas, fixed-point integer lower bounds on second differences, and exact overlap comparisons. It is not finite checking of the infinitely many target rows. The mathematical proof is not yet Lean-formalized; in particular the path law, conditional independence construction, moment estimates and integer certificate are not kernel checked as an end-to-end theorem. Local lean/lake/elan/gh are absent and direct git DNS failed, so connector equivalents were used for claim/branch/commits/PR. The target and protected files are untouched. Do not close #1 or treat helper-only/note-only CI as a terminal proof. Request pinned Research verification and independent mathematical review.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
