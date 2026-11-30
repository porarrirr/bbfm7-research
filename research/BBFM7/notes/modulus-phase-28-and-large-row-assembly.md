# Modulus-phase refinement to N=28 and large-row coverage assembly

Refs #1, #86, #105, #148, #149, #156, #158, #160, #162. This is a mathematical proof candidate, not a Lean-certified source theorem. The first part is an independent improvement of the #160 argument. The second part connects contemporaneous mathematical candidates; those dependencies have not been independently proved or kernel-verified here.

## 1. New small-tilt phase estimate

Use the notation and actual path law of #160 (head 7adf8d248e8210ec6683f5626a2b3560a3a9cf7e). For m>=2^19, 28<=N=m*lambda<=48, and integral k=mu-3/lambda, the new candidate proves relative Turan margin >=1/(10m^2) for P_m, (1+X)C_m and C_m. The pointwise modulus/phase identity, fine/high omitted-level estimates, conditional geometric domination and Fourier inversion are as in #160. We improve two separate estimates:

**Endpoint square bound.** In the modulus-weighted law write phi=h-Y, h in [hLo,hHi], 0<=Y<=Z+E, where Z is the independent nonnegative geometric dominator of #160 and ||E||_2<=pred. For y in [0,Z], (h-y)^2<=max(h^2,(Z-h)^2)=h^2+(Z^2-2hZ)_+. If A=E[Z^2]=var+mu^2, then Cauchy-Schwarz gives

    E[(Z^2-2hZ)_+] <= (A-2h*mu+sqrt(A*(var+(mu-2h)^2)))/2.

This uses only the first two moments. For h=midpoint, take square root and add the half-width and pred by Minkowski. Alternatively bound h^2 by max(hLo^2,hHi^2), use hLo inside the positive part (monotone in h because Z>=0), then add pred. The clipping y=min(Y,Z) changes the phase by at most E. Both bounds are combined with the two existing #160 bounds. In contrast to paying the sum of both endpoint squares, this estimates their maximum; the bound improves by the nonnegative term (sqrt(A)-sqrt(E[(Z-2h)^2]))^2/4 when h is fixed.

**Real-tilted amplitude MGF.** The upper bound on E_real A in #160 uses a deterministic maximum of each group's two moduli. Write d_i=max(0,L2_i-L1_i). Omitting unlisted fine/high amplitude factors (each is <=1), the upper bound is

    E_real A <= exp(sum_i m_i L1_i + (lambda*beta)^2)
                    E_real exp(sum_i d_i l_i),

where the deletion correction is unchanged. On a chosen cutoff use l_i<=1+sum_(j<=i) 2^(-(i-j)) G_j+2^(-(i+13)) l_-13, with independent G_j dominating the conditional excesses under the ORIGINAL real tilt (ratio r_j, not R_j of the modulus law). Above the cutoff use the deterministic cap. Conditional inverse CDF coupling with independent uniforms provides G_j, jointly with l_-13, using fresh uniforms after the predecessor. With c_i=d_i+c_(i+1)/2 within the retained range, the log MGF budget is

    sum_(i>cut) cap_i d_i + sum_(i<=cut) d_i
    + sum_(i<=cut) min(cap_i c_i, log((1-r_i)/(1-r_i exp(c_i))))
    + 5 c_-12/2.

If r_i exp(c_i)>=1, omit that log alternative. The cap bound is valid for a capped geometric, and the log expression uses its untruncated geometric majorant. For the predecessor term, all omitted fine real ratios are <=.51, and the log MGF of a geometric(.51) at x<=.1 is <=2x (derivative r exp(x)/(1-r exp(x))<2). Iterating the conditional geometric domination and the lag recurrence gives log E exp(x l_-13)<=x+2x sum_(j>=0)2^-j=5x. Use this plan only when c_-12/2<=.1; otherwise fall back to the deterministic modulus upper bound. Absent fine levels can only enlarge the positive dominator. The program precomputes these independent-of-N coefficients and uses outward interval arithmetic throughout.

The two estimates apply under different laws as required: the phase is under the modulus-tilted law, the amplitude MGF is under the original real tilt. No independence of the actual lags is assumed.

## 2. Domain and certificate

All low-frequency omissions in #160 continue to hold on N=28..48: beta<=8, lambda<=48/524288, and the included count bounds use j>=-9. The Fourier multiplier lower .99999*beta^2 still holds. The high-frequency argument needs a dyadic w<=m with theta*w<=1 maximal: for beta>=8 we have m*theta>=224, which suffices. The same sum x>=3/4 and sum x^2<=4/3 bound gives 4 exp(-3N beta/20) on theta<=1/4. On theta>=1/4 the same exceptional-event/unit-bit argument yields 2 exp(-m/300). Now pi/lambda<=m/8 instead of m/12. Both integrals of this bound (powers 0 and 2 of beta) are <10^-15 since the larger one is at most m^3 exp(-m/300)/768 and 30!*300^30/(768*(2^19)^27)<10^-15 by exact integer comparison. Thus no old N>=48 restriction is silently used in the tails.

The companion reproducer is the actually executed C++ source (11859 ASCII characters, FNV-1a 0x8517c13d), with directed MPFR transcendental calls, outward binary64 arithmetic, no fast math and no contraction. Parameter u in [1/2,1] is split into 128 intervals and N into 40 half-unit intervals [28,48]; unsuccessful boxes are recursively bisected (u, then N, alternating), and the frequency mesh refined. Every accepted box must have scaled curvature lower >.015 and scaled density upper <2. The entire domain was completed, not sampled. The first parallel run timed out, so only completed progress prefixes were credited and every remaining suffix was explicitly completed. Half-open u-index ranges, accepted cells, total attempts and conservative displayed lower minima:

    [0,21)       840   840    .0377456114
    [21,25)      166   172    .01820806699
    [25,32)      290   300    .01669806137
    [32,41)      386   412    .0168358933
    [41,45)      167   174    .02048173655
    [45,50)      200   200    .01847216213
    [50,57)      280   280    .04546618993
    [57,64)      280   280    .09516346920
    [64,93)     1160  1160    .128487859
    [93,96)      120   120    .16514069533
    [96,125)    1160  1160    .159967203
    [125,128)    120   120    .12050153587

Total 5169 accepted continuous boxes, 5218 attempts; maximum displayed upper 1.27834224052. All accepted curvature bounds >.015. As in #160 inversion, the tilted relative centered second difference is >=.015*lambda^2/(2N), which gives Turan margin >=.015*N/(4m^2)>=.105/m^2>1/(10m^2) by AM-GM. Tilt cancels. At N=28,

    (c-k)/m <= sum_(j>=0) tanh(14/2^j)+3/28
             < 4+3/4+7/8+3/28 < 23/4.

Use tanh(7/8)<3/4 (exp(7/4)<7), and tanh x<=x for the remaining geometric tail. The saddle position at N=48 exactly joins #160. This moves that independent outer radius from 6.5m to 5.75m, but is not necessary for the stronger new #162 center-to-saddle candidate.

## 3. The actual large-row remaining obligations after #162

Read #162 head 53a55d12a0b789342de5699de47b95199dc4b420: its new proof candidate claims all integer k from mu(128/m)-5m/128 through c-q/2, for m>=2048, with global-on-that-band margin 1/(2^31 m^2). Unlike earlier central estimates it reaches the outer saddle. The theorem is not Lean-formalized, but it is more consequential for the target than improving N further.

The combination for m>=8192 can use the already-completed #156 centered-innovation candidate rather than the at-opening incomplete #159 certificate. The overlap is as follows. The #158 outer/edge construction (b843bbcbe2e06a4174219fa5d4f4655d3fb0aa77), together with its cited #142/#143/#147/#148/#149, claims coverage from zero through the shifted saddle k_5(384)=mu(384/m)-5m/384. The first #156 candidate covers k_5(N) for 192<=N<=384. The newer #156 note at head 1f14f9732b000d3d4c07b5ead97db7357b7bd193 has margin 1/(600m^2) for 84<=N<=208, lambda<=1/32 and shifted position

    k_R(N)=mu(N/m)-(7/2+Rc(N))*m/N,
    Rc=q lambda p_0 + sum_(i>=1) t_i p_i (1/2-b_(i-1)).

Here the parities b_(i-1) are fixed for a fixed m, so k_R is continuous. For lambda<=1/32, |Rc|<=1/32+2: indeed sum t_i p_i<=4, splitting t_i<=1 (sum t_i<=2) and t_i>1 (t_i exp(-t_i)<=1/t_i, geometric sum<2). Thus 0<7/2+Rc<6. The domain lambda<=1/32 holds for m>=8192 and N<=208.

For a fixed m and N in [N_1,N_2], w<=m/N_2 implies t=N w/m<=1, v(t)>=3/16, floor(m/w)>=(1-1/N_2)m/w. Summing ALL dyadic w up to the largest w*<=m/N_2 gives sum w=2w*-1>m/N_2-1. As mu'(lambda)=-V(lambda), integration yields

    (mu(N_1/m)-mu(N_2/m))/m
      >= (3/8)(1-1/N_2)(1-N_2/m)(N_2-N_1)/N_2.

At m>=8192 the lower bound is 309879/11075584>5/192 for [192,208], so k_R(208)<=mu(208/m)<k_5(192). At [84,128] it is 264033/2097152>6/84, so k_R(84)>mu(128/m)>=k_5(128). Therefore continuity joins the actual endpoints, without any monotonicity or equality assumptions on the shifted saddle maps. This covers every integer in the connecting region, and #162 covers from k_5(128) to the center. The margins of #156 and the outer candidates are stronger than 1/(2^31 m^2); the positive-core endpoints have margin 1 by zero padding. Reflection and the verified interval support in #86 give Margin (2^31*m^2) on all integer indices, if the cited mathematical arguments are correct.

## 4. Count absorption with the weak #162 margin

The actual #86 theorem source_lc_of_core_margin requires 8*M<=b(2*m) for integer margin factor M, not merely eventual positivity of b. The previous simple four-part rectangle is insufficient for M=2^31*m^2 at m=8192. The following independent elementary argument supplies the missing explicit count bound.

Take all eight-tuples a_1,...,a_8 of nonnegative integers summing to <=m. There are choose(m+8,8). Map a_i to c_i=floor(a_i/2^(i-1)). Then sum_(i=1..8) 2^i c_i<=2m; use c_i copies of part 2^i, and fill remaining weight with ones. Each output is an actual binary partition counted by b(2m); the c_i are recoverable. Each fiber has size at most prod_(i=1..8) 2^(i-1)=2^28, as the eight remainders determine the original tuple. Hence

    b(2m) >= choose(m+8,8)/2^28
           >= m^8/(8! * 2^28)
           >= 2^34*m^2                 (m>=8192=2^13),

using 8!<2^16 and m^6>=2^78. Thus the precise count premise holds with M=2^31*m^2, without scanning rows or relying on asymptotic partition growth. The two overlap comparisons, count scalar inequalities and high-tail budget passed exact rational checks.

Consequently the combined paper-level candidates would prove every m>=8192 (even n=2m, and the odd partner by the verified even reduction) IF the cited analytic and certificate arguments are correct. The remaining finite base is 3<=m<=8191, plus the major obligation to independently review and fully Lean-formalize all these arguments. This is not a completed theorem, not a claim that the finite base has been checked, and not a substitution of CI success for the proof. No prior-row LC/PC assumption enters the new phase or count arguments; the combination explicitly depends on unformalized results. No protected files changed. Local lean/lake/elan/gh unavailable, direct Git DNS failed; pinned check and terminal kernel/axiom audit not run. Keep root #1 open.
