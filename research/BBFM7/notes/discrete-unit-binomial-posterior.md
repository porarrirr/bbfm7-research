# Direct discrete unit-binomial posterior margin and the finite-row bridge

Root #1; refs #86, #101, #105, #126, #139, #142, #143, #144. Mathematical partial proof candidate with executed exact arithmetic; not a kernel-verified source-level theorem or a terminal result.

## 1. Result

Let P_m=numB(2m), c=center(2m), and C_m=core m be the literal positive double quotient in the verified #101/#86 identity

    P_m = zeroBlock(2m) + (1+X)^2 C_m.

For F=P_m, (1+X)C_m, or C_m, take a positive tilt z<=1/128 and let N=m z. Let mu be the full-path reference mean from #126, i.e. sum_i 2m_i w_i p_i, where w_i=2^i, m_i=floor(m/w_i), and p_i=z^w_i/(1+z^w_i). The result of this note is

    32 <= N <= 65536, mu=k integral
    => F[k-1], F[k], F[k+1] > 0,
       1-F[k-1] F[k+1]/F[k]^2 >= 1/(32 N).        (T)

No smaller-row LC/PC, reverse variation, or mixed-slope premise occurs. This uses no local limit theorem or Fourier comparison. Instead it controls the exact posterior variance of the adjacent unit-binomial ratios, including the contribution of the large-lag and large-stride events that would otherwise cause parity/end-point errors.

Combining at the mathematical level with #139's cubic-edge margin, #142's small-tilt interval, and #143's all-tilt N>=65536 estimate reduces the sufficient finite-row bridge cutoff from 1+32(2^18+2)^3 = 576473946543620353 to

    M0=1+32*66^3=9199873.

In particular for every m>=M0 the entire 0<=k<=c-13m portion of C_m (and its reflection about c-1) has relative margin at least 1/(32m^2). The center-to-bulk shoulder and finite rows below M0 remain unsolved. The cutoff is still large, but it is smaller by over ten orders of magnitude and the present proof is discrete instead of a new Fourier approximation. This is not a claim that the full conjecture is proved, or that checking millions of rows exhaustively is currently feasible.

## 2. Actual law and the random unit binomial

Iterate the verified two-level sourceBlock identity as in #126. A path is indexed by 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2), and l_i=m_i-j_i. Its factors are

    prod_i (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.

At the positive tilt z path weights are proportional to prod_i r_i^l_i, where r_i=1-2p_i(1-p_i). To obtain the actual positive core, restrict to j_0>=1 and delete two unit factors; for (1+X)C_m delete one. This changes all valid path weights by the same factor. For P_m use all paths and delete none. Denote the deletion count by q=0,1,2.

Conditional on a tilted path, the selected unit-bit count U has binomial law with parameters

    a=2m-2l_0-q,  p=p_0,

and the contribution S from strides at least two is independent of U given the path. This gives the actual tilted probability h(t)=z^t F[t]/F(z) as E B_a(t-S), where B_a is the binomial mass with parameters (a,p), extended by zero.

The full-path reference uses 2m_i stride-w_i bits. Each lag substitutes one double-stride bit for a pair, so for the conditional mean deficit delta=mu-E(U+S|path) we have exactly

    delta=sum_i 2w_i l_i(p_i-p_(i+1))+q p >=0.

For the joint law of path and S define d=k-a p-S, with k=mu. Conditional on the path, E d=delta and Var d=Var(S|path). Thus E d^2=E delta^2+E Var(S|path).

## 3. Explicit second moment and tail bounds

The geometric conditional lag excess e_i over its minimum has Pr(e_i>=j|past)<=r_i^j by antitonicity of future completion weights, including the truncated core family. Summing the tail gives E(p_i e_i)^2<=3/4 (the sharp scalar factorization from #143). Consequently ||p l_0||_2<=7/8. Since the minimum allowed next lag is <=(l_0+1)/2,

    ||p_1 l_1||_2 <= (p_1/(2p))*7/8+p_1/2+7/8 <9/10.

Indeed p_1/p=z(1+z)/(1+z^2)<=z(1+z) and p_1<=z^2. The deterministic cap also gives ||p_1 l_1||_2<= (m/2) z^2<=N/256. At all strides w>=4, use l_i<=m/w_i, p_i<=z^w_i and the dyadic sum bounded by the geometric sum over positive multiples of four. The contribution to ||delta||_2 is at most 2N z^3/(1-z^4)<=N/10^6. The unit deletions cost at most 1/64. By the triangle inequality,

    ||delta||_2 <= 113/64 + min(18/5,N/64) + N/10^6.

For 32<=N<=256 this is <=177/100+N/64. Its square divided by N is convex in N (a^2/N+2a/64+N/4096), and at the two endpoints is <=1/6. For 256<=N<=65536 the displayed norm bound is <11/2 and (11/2)^2/256<1/6. Hence E delta^2<=N/6 uniformly over the whole stated range.

The number of bits at stride w>=2 is 2j_i+l_(i-1)<=4m/w, including the final stride. This gives the conditional high-stride variance bound

    Var(S|path)<=4m sum_(w>=2 dyadic) w z^w
             <=8N z/(1-2z^2) <= N/15.

The geometric estimate uses successive dyadic term ratios <=2z^2. We have proved E d^2<=7N/30.

Two exponentially small events are needed. At level zero the lag tail gives

    Pr(l_0>m/4)<=exp(-2p(1-p)m/4)<=exp(-2N/5).

For the high-stride count, condition on any path and apply 1+x<=exp(x):

    E(4^S|path)<=exp(4m sum_(w>=2 dyadic) (4z)^w/w)
                <=exp(32N z/(1-8z^2))<=exp(13N/50).

Since k>=2m p>=256N/129 and log 4>4/3, Markov gives Pr(S>k/4)<=exp(-2N/5), uniformly and unconditionally. In particular the complement of

    G={l_0<=m/4, S<=k/4}

has probability epsilon<=2exp(-2N/5). For N>=32, epsilon<=1/60 and 8 sqrt(N) epsilon<=1/(100N). For the latter N^(3/2) exp(-2N/5) decreases on N>=32, and at N=32 use sqrt(32)<23/4 and exp(64/5)>(27/10)^12 sum_(j=0..3) (4/5)^j/j!. These are exact rational comparisons in the reproducer.

## 4. Absolute binomial mass lower/upper bounds

Write g(t)=E[1_G B_a(t-S)], a subprobability mass. All three actual h(t) are g(t) plus a nonnegative error at most epsilon. Since m>=4096, on G the unit count satisfies a>=3m/2-2>=m and

    (37/25) N <= a p <= 2 N.
    (256/129) N <= k <= (256/127) N,
    k+1 <= (33/16) N.

The reference mean upper bound uses sum_(w dyadic) z^w <= z/(1-z). Thus s=k-S on G satisfies 3k/4<=s<=k and all of s-1,s,s+1 are valid unit counts in [0,a].

For an integer s with |s-a p|<=sqrt(N) and a satisfying the good unit-count condition, we have (13/10)N<=s<=(109/50)N, s/a<=1/50. Indeed sqrt(N)<=9N/50 for N>=32. The same bounds apply to any real point between s and ap. We use the elementary Stirling inequalities

    sqrt(2*pi*n)(n/e)^n <= n! <= sqrt(2*pi*n)(n/e)^n exp(1/(12n))  (n>=1).

Applying them to the binomial coefficient yields

    B_a(s) >= exp(-a KL(s/a||p) -1/(12s)-1/(12(a-s)))
                    / sqrt(2*pi*s*(1-s/a)).

The function t -> a KL(t/a||p) vanishes with its first derivative at t=ap, and its second derivative is 1/t+1/(a-t). Taylor's theorem bounds a KL by d^2/(2*(13/10)N*(49/50))<2/5. The two factorial corrections sum to <1/100 (a>=4096 and s/a<=1/50). Also sqrt(2*pi*s*(1-s/a))< (15/4)sqrt(N) and exp(41/100)<8/5 (use exp(x)<=1+x+x^2/[2(1-x/3)] for 0<=x<1). Thus B_a(s)>=1/(6 sqrt(N)).

By the second moment bound and Markov, Pr(|d|>sqrt(N))<=7/30. Subtract epsilon<=1/60 to retain probability at least 3/4 on G intersect {|d|<=sqrt(N)}. This proves

    g(k)>=1/(8 sqrt(N)).

For the upper bound on every B_a(t) with good a, the usual adjacent-ratio formula makes the integer r=floor((a+1)p) a mode. It obeys r>=ap-1>=(7/5)N and r/a<=p+1/a<1/50. The other Stirling inequality and nonnegative KL bound the mode by

    B_a(r)<=exp(1/(12a))/sqrt(2*pi*r*(1-r/a)) <=7/(20 sqrt(N)).

For the last step use exp(1/(12a))<=1001/1000 and pi>3; the squared rational comparison passes. No limit estimate is used here. These binomial bounds apply to actual conditional paths, not to a different approximate polynomial.

## 5. Exact posterior covariance payment

At the coefficient k restrict to G and reweight by B_a(s)/g(k). Denote expectation for that probability law by E*. The preceding upper and lower mass bounds give

    E* d^2 <= (8 sqrt(N))*(7/(20 sqrt(N)))* E d^2
             <= (49/75)N <= (13/16)^2 N.

Define the exact conditional *tilted* adjacent ratios

    u=(1-p)s/[p(a-s+1)] = 1+(d-p)/[p(a-s+1)],
    v=p(a-s)/[(1-p)(s+1)] = 1-(d+1-p)/[(1-p)(s+1)].

All denominators are positive; on G both p(a-s+1) and (1-p)(s+1) are >=(7/5)N. This follows from ap>=(37/25)N, p<=1/128, s<=k<=256N/127, and s>=3k/4>=192N/129. The exact conditional ratio identities give

    g(k-1)/g(k)=E* u,   g(k+1)/g(k)=E* v.

There is no endpoint/parity boundary term on G: the selected event is independent of the subsequently sampled unit count, and s-1,s,s+1 are in [0,a]. All discarded contributions at all three indices were paid by epsilon.

The posterior squared-discrepancy bounds imply

    ||u-1||_2 <= (33/40)*(5/7)/sqrt(N),
    ||v-1||_2 <= (5/7)/sqrt(N).

Indeed 13/16+p/sqrt(N)<=33/40 and 13/16+1/sqrt(N)<=1. Also u*v = [s/(s+1)]*[(a-s)/(a-s+1)] <= 1-1/(k+1) <= 1-16/(33N) pointwise. By covariance Cauchy-Schwarz and Var(u)<=E*(u-1)^2, Var(v)<=E*(v-1)^2,

    E*u E*v <= E*(u v)+||u-1||_2 ||v-1||_2
             <= 1-(16/33-165/392)/N
             <= 1-3/(50N).

The sum of the two means is <=2+(33/40+1)*(5/7)/sqrt(N)<=9/4.

An alternative purely algebraic finite-expectation payment (used in the accompanying Lean candidate) follows by Jensen on (u+v)^2:

    E*u E*v - E*(u v) <= (E*(u-1)^2+E*(v-1)^2)/2
                      <= ((1089/3136)+(25/49))/(2N).

This slightly weaker bound still pays the final stated margin; the exact rational check is 16/33 - (1089/3136+25/49)/2 - (9/4)/100 - 1/(10000*32) >= 1/32.

Finally h(k)>=g(k)>0, h(k+-1)<=g(k+-1)+epsilon and epsilon/g(k)<=1/(100N). Therefore, using either covariance bound,

    h(k-1) h(k+1)/h(k)^2
       <= (E*u + epsilon/g(k))*(E*v + epsilon/g(k))
       <= 1-1/(32N).

The neighbor probabilities are positive on G because g(k)>0 and all relevant conditional binomial counts are interior. Exponential tilting cancels identically in the original Turan ratio. This proves (T) at the mathematical level, including every binary carry.

## 6. Explicit coverage of the actual finite bridge

Use m>=M0=9199873. The full-path mean is continuous strictly decreasing as lambda=-log z runs from zero to infinity (derivative minus the positive reference variance); restrict lambda to [4096/m,log(m/32)]. At the small-tilt end the center deficit is <=13m by the same dyadic stride count as in #142 (12 large strides and <=m from the fine strides). At the large-tilt end z=32/m and the reference mean is <=64/(1-32/m)<65. Every integer 65<=k<=c-13m therefore admits a saddle in this interval.

* If lambda<=1/8 and 4096<=m lambda<=2^21, apply #142's mathematical direct curvature. Above that effective count #143 applies.
* If 1/8<lambda<=1, then m lambda>=m/8>=65536, so #143 applies.
* If lambda>1 and z>1/128 then m z>=m/128>=65536, so #143 applies.
* If lambda>1 and z<=1/128 then m z>=32. For m z<=65536 use (T); beyond that use #143.

The reference V<=m^2 and N<=m^2, so all these core margins are >=1/(32m^2). The independent mathematical cubic-edge margin of #139 applies for 1<=k<=64 because m-1>=32*66^3. The endpoint k=0 is trivial by zero padding, and the upper side follows from the positive core's exact symmetry about c-1. This covers the full noncentral prefix at the stated row cutoff, not merely a bounded scan. The prior threshold 1+32(2^18+2)^3 follows by applying the uniform #143 effective bound alone at the large-tilt endpoint and the cubic edge. Neither threshold resolves the intermediate shoulder.

## 7. Evidence and remaining frontier

The companion script performs exact rational comparisons for all scalar budgets above and an exact truncated integer recurrence check of the actual P, (1+X)C, C at m=4608,6144,8192 over integer k between 65 and floor(2m/129). All 303 curvature comparisons passed; these indices have saddles in the stated interval, and the integer comparison uses the stronger 127*k*gap>=8*middle^2. No floating-point arithmetic is used for any assertion.

The separate Lean candidate implements the finite weighted Jensen/covariance payment, not the full source-level path law, moment, Stirling or probability argument. Local lean/lake/elan/gh are absent and direct git transport failed DNS. Board/branch operations use the connector. No protected or existing files changed. The pinned verification command remains python3 scripts/check_research.py --base origin/main; no kernel/axiom verification of the full theorem is claimed. Keep root #1 open.

Next: close the remaining central shoulder by an overlapping relative-curvature argument, reduce the still substantial finite row threshold or develop a certified symbolic finite closure, and formalize the discrete posterior estimates and earlier analytic estimates on the pinned toolchain.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
