# Adaptive tilted mixed certificate beyond 4H: through 11H/2

Continuation of tilted-mixed-vertex-certificate.md in #140; root #1, issues #35/#76, related #141/#142. Status: mathematical proof candidate with fully executed exact integer/rational certificate, not a Lean-kernel-verified theorem. The following changes the tilt and coarse resolution, and retains fine-path damping in the error bound rather than applying a crude absolute Fourier error.

## Claim

For every m>=2^22, H=2^floor(log2 m), c=center(2m), q=0,1,2, at all lower-shoulder lattice positions

    4H <= c-q/2-k <= 11H/2

the actual P_m,A_m,B_m formal quotient triples as defined in the first note are positive, with

    1-u_F v_F > 1/(200H^2),
    1-u_B v_B-2(u_A-u_B)(v_B-v_A) > 1/(200H^2).

In particular this is strict actual unweighted mixed-slope for q=0, and strict PC at every p>=1100000 for the source and corrected first/second residuals on this lower shoulder. It joins the fourth-radius result at 4H. It also directly applies to the literal positive core C_m and (1+X)C_m of #86, not just signed formal quotients: restrict the path family to j_0>=1, with q=2 or q=1 respectively. The initial lag is truncated above at m-1, preserving the geometric excess bound; all paths are valid. Reflection gives the upper positive-core shoulder. This directly provides a relative core margin, bypassing global reverse variation. No earlier-row PC or unproved mixed-slope premise.

The new result extends the uniform-in-H band. It is not a claim that 11H/2 exceeds the independent #141 radius 4m for every mantissa. For m/H<11/8 it does exceed 4m (with the required row thresholds); for the remaining mantissas #141 may extend farther. Its mixed-slope and corrected residual conclusions are distinct from the direct-core result of #141. The new quantitative bulk of #142 reaches c-13m at its stated large-row threshold; this still leaves a genuine gap.

## 1. Choice of tilt, common damping, and error bounds

Use the same exact path law as the first note, N=256, Delta=1/N, s=d-8, M=floor(m/2^s) in [256,511]. At each knot interval [r/N,(r+1)/N], r=1024,...,1407, select one of the five rational coarse tilts (64+j)/64, j=1,...,5, by the normalized midpoint v=(r+1/2)/M:

    v<=63/20: j=1; v<=37/10: j=2; v<=43/10: j=3;
    v<=19/4: j=4; otherwise j=5.

Set beta=N log((64+j)/64)<=4j<=20, z=exp(+-beta/H). The fine lag ratio is <=501/1000 because beta*delta_i/2<=log(69/64)/4<.02. Thus the previous unconditional E ell_i<=3.01 and geometric exponential moment bound (<100 at 19/10) hold with unchanged constants. Good event ell_(s-1)<=64, bad probability <10^-15. All good paths have j_0>=1, so q<=2 removal is valid. The cutoff mixture uses exactly M-32..M. The invalid formal coefficient payment for signed quotients is still <10^-12: replace exp(17) by exp(111)<3^111 in the first note's estimate, so even 10^65 m^5 2^-m<10^-12 at m>=2^22. The literal core has no such error.

For |t|<=T=512 retain damping in the fine comparison. In a good path the last fine level has at least 2m_(s-1)-128>=4M-128>=3M untouched single bits. Its spacing delta_(s-1)=1/(2N), so theta=t delta_(s-1) satisfies |theta|<=1. For its normalized centered tilted bit B, log|B|<=-theta^2/10: use sech^2(beta delta_(s-1)/2)>=.99 and sin(theta/2)>=25 theta/54 for theta in [0,1]. In replacing any of the lag pairs by unit-bit pairs, retain these common 3M factors in every intermediate product. They are distinct from the replaced lag factors, even when replacement is at the last fine level. Removal of q unit bits is at level zero, distinct from the last fine level at the stated H. Thus every telescoped error retains damping <=exp(-3t^2/(40N))<=exp(-t^2/(16N)).

The full fine binomial and the reference coarse binomial each retain this latter envelope too: the fine last level alone suffices, and on the coarse level |t Delta|<=2 with sech^2(beta Delta/2)>=.99, sin y>=5y/6 for y<=1 gives log modulus per bit <=-(t Delta)^2/12. In comparing two normalized logarithms the straight-line exponential estimate now retains exp(max(Re log1,Re log2)), rather than only one. Inserting the spline uniforms also retains coarse-binomial damping. These are uniform on the good event. The conditional good-event mixture is handled by unnormalized expectations and the same 2*10^-15 discarded/renormalized error as before.

There is an additional cancellation in the fourth-order log remainder at high tilt. Write R(w)=log cosh w-w^2/2. The bound |tanh w|<=2|w| on |Im w|<=1 used in the first note gives |R'(w)|<=4|w|^3/3 by integrating tanh' - 1 = -tanh^2. Thus with w=(beta+it)delta/2 the normalized remainder difference from t=0 is at most delta^4 |t|(beta^2+t^2)^(3/2)/12. Summing with multiplicities 2m_i and 2M bounds the two remainder errors together by (8/21)Delta^3 |t|(beta^2+t^2)(beta+|t|), using m/H<2 and sum delta_i^3<=Delta^3/7. We take the minimum with the earlier fourth-order bound.

The resulting low-frequency comparison is

    |phi_q(t)-G(t)| <= E(t) exp(-t^2/(16N)) L(|t|)+2*10^-15,
    L(t)=(.81 Delta^2+1/(2H)+1/(4H^2))*(t^2+2 beta t)
       +Delta^3 min((2/21)((beta^2+t^2)^2+beta^4),
                    (8/21)t(beta^2+t^2)(beta+t)).

All terms inside the minimum are increasing for t>=0 and beta>=0. E(t) uses the six verified norm bounds for the selected tilt. The multiplier replacement errors also retain damping because the reference CF retains it. The high-frequency bounds from the first note apply unchanged on [512,pi H]: the chosen fine level with phase in [2/3,4/3] has |B|>=7/9 and log|B|<=-theta^2/10, and beta delta_i<=20*(4/3)/512<.053. The unit-level high tail uses beta/H tiny. Hence 400 exp(-|t|/8) still holds. Reference fundamental tail exp(-t^2/(11N)) is <=exp(-93-(t-512)/3) beyond 512, since 512^2/(11N)>93. The full alias integral is <=3*16*C_6*95/768^(6-r), since sqrt(11 pi N)<95. These estimates include all nonfundamental periods.

Use mesh 1/16 for the low-frequency upper sums, H=2^22, beta=4j, with left endpoint E(a) and the rational upper damping 1/(sum_(n=0)^12 (a^2/(16N))^n/n!). Round each term upward at scale 10^16. Add exact rational exponential upper bounds for the two tails, all aliases, and 10^-12 invalid-path payment. The companion scalar program gives the following budgets, rounded upward at denominator 10^7:

    tilt j | b error | d1 error | d2 error
      1    .0003601   .0013852   .0084357
      2    .0011531   .0052752   .0343624
      3    .0025078   .0133101   .0988483
      4    .0046286   .0275620   .2264883
      5    .0077941   .0509722   .4542647

The finite certificate adds a further 10^-6 in each coordinate to pay fixed-point control rounding.

## 2. Exact adaptive certificate

The recurrence, Bernstein control formula, four-corner Q certificate, and convexity/variance identity are unchanged. The five chosen tilts have separate six-norm upper bounds, explicitly listed in the reproducer, tested for every selected M and all 33 cutoffs. Every row/interval chooses its tilt by the exact integer midpoint rule above; no floating-point search is used in the certified run.

For speed, cache rounded normalized tilted P_a arrays and separately tilt the exact product of intervening jump polynomials. Convolution of their normalized approximations uses integer packing with a base >S^2, S=10^30, and each coefficient is divided by S rounded downward. Tilt weights start at 10^600 and recurse with rational 64/(64+j); their absolute error is <=65 from the geometric recurrence. The code verifies normalized L1 error <10^-35 before flooring each probability. For a prefix of length D, the component error after convolution is <5/S and the L1 error <=(2D+3)/S, by the triangle inequality for convolution of nonnegative normalized arrays and the flooring error. Thus the amplified norm error (2N)^r*(2D+3)/S is included in every exact norm comparison. Convolving the approximate prefix with the approximate normalized tilted coarse binomial, and flooring, has component error <8/S. Round this final array again down to denominator C=10^15, giving component error <2/C.

The spline control integer weights before derivative scaling have sums of absolute values at most 120,152,240. The r-th derivative scale is N^(r+1)/120. Integer dot products, then exact rational scaling and flooring to denominator 10^8, incur total absolute error bounded by

    (2/C) * sum |integer control weight| * N^(r+1)/120 + 10^-8 <10^-6.

The reproducer checks this inequality for all three coordinates, and checks bounds guaranteeing each NumPy int64 dot product, rational numerator, interval ratio numerator, and corner computation cannot overflow. All remaining large-integer and rational operations use Python integers (GMP multiplication is optional). A final ratio bound of 50 and absolute second ratio bound of 1000 guarantees the final corner expressions fit in int64.

The exact rationally perturbed controls all satisfy b>1/1000, |score|<=50, |second ratio|<=1000. At each interval check all four corners of Q(a,x,y)=-x^2+4ax-2a^2-y with global competitor endpoints and the per-vertex score/second-ratio box. All comparisons verify Q>=1/100. As in the first note, the same perturbation can be inserted into each convex vertex, then weights renormalized by their positive b. Jensen's variance term proves the bound for arbitrary actual cutoff mixtures for P/A/B and the valid core.

Executed all 16 contiguous row batches of 16 rows each, covering M=256..511:
    117612 exact norm comparisons,
    19464192 perturbed Bernstein controls,
    77856768 corner evaluations,
    98304 entire closed knot intervals,
    zero failing assertions.
Minimum normalized integer corner margin =15355006567/10^10 = 1.5355006567 (M=480, r=1024, tilt j=1). Maximum observed absolute score bound=7.45256, second ratio bound=41.05693, minimum b lower bound=.02333209. These are exact fixed-point outputs, with decimals only used to display. The deliberately looser stated bounds are the assertion bounds.

## 3. Grid payment and reverse gap

The exact determinant identity of the first note gives normalized margin >1/(200H^2), since 1000^2/(4H^2)<1/200. Positivity of all three coefficients follows from b>1/1000 and the grid ratios. With beta<=20 and H>=2^22, |z^+-1-1|<=21/H; the score bounds yield |u-1|,|v-1|<=72/H. Thus p>=1100000 implies the required strict PC, in particular p>=4m-1. For the positive core use the same argument with only the valid path family; A=B in Q certifies the individual margin.

On the q=0 lower shoulder the normalized corrected reverse-gap identity of the first note gives a positive first term >1/(1000H^2) and subtraction <=2592/(m H^2). Hence g(k)>P_m[k]/(4000 H^2) for m>=2^22. Jensen and b>1/1000 yield H P_m[k]/P_m(1)>=exp(-110)/1000. Consequently g(k)>exp(-110) P_m(1)/(4000000 m^3). Combining with the still-unformalized global negative-variation bound from #133 or #138 would pay VariationBudget here at sufficiently large m. The direct source/residual/core curvature proof above does not require that bound.

## Verification and remaining work

The proof is analytic plus exact Python certificate, not yet Lean-certified. The scalar Lean helpers in the first #140 commit are unchanged. The independent current #141 direct-core band covers through 4m; #142 proposes bulk from deficit 13m at an enormous threshold. The union with our band still leaves the shoulders between max(11H/2,4m) and 13m, and infeasible finite thresholds. Do not infer global mixed-slope, global inverse variation, or the root theorem. A source-level Lean proof of the analytic/certificate steps remains required. No existing or protected source changed.
