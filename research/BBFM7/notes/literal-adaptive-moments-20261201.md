# Literal adaptive large-tilt moments (2026-12-01)

Refs #1, #228, #442, #397, #410, #462, #471, #480, #483, #507.
Claim 7309783130. Base pinned to the exact Research-successful #410
head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. The imported
OuterEndpoints module is byte-identical to the successful #397 head
0d17defb1037d4aca03aaf7e4669557600ec50cc. Reuse these dependencies only
once upon integration. #471's sole reported compile diagnostic in
46622763959 was the unused ha binder in shiftedLoss_cons; that binder
is renamed and an explicit endpoint audit is requested. The new core
ports the real rows and analytic tail from #480 but omits its failed
recursive rational count-mesh module.

## Literal source transport, not a new scalar hypothesis

Use N=m*z, z in (0,1/3], m>=2048, N>=49. Let G=10^6, and let
S=1+correction(d,m,z) for the actual carry identity of #471. The
literal root-only reweighting is q=1/(1-v(z)/16). The signed recursion
gives

    E[q^l0 (meanLoss-1)^2] <= rootMass * (S^2 + extra(d,m,z,q,S)),
    rootMass <= 32/31.

The exact signed score unrolls extra into a list of scaled source rows.
#480's finite-capacity/geometric-saturation comparison bounds each
retained row by the corresponding rational upper row. Its uniform
all-depth tail bounds the omitted strides >=64 by
sumU,sumV <= sqrt(N)*10^-12 and sumB <=10^-12.
Its head sumU <=189 <=40 sqrt(N). Consequently the tail and correction
can be paid by at most 10^-9 N outside the six-row head score.

For each cell [L/288,R/288], replace the exact rational upper row by
the checked integer coefficients (s,v,c,b) divided by G. The four
cross-product inequalities are the exact RowOK predicate:

    G*w*f*(288^w+R^w) <= s*g*288^w,
    2*G*w*f*(288^w+R^w) <= v*g*288^w,
    2*G*R^(w-1) <= c*288^(w-1),
    2*G*w*R^(2*w) <= b*288^(2*w),

where f/g=32/31 at the root and 1 otherwise. Positivity of every
denominator makes these precisely upward rounding, not an assumed
equality to an external computed ceiling. Since N>=0, each min and
each sum is monotone in all nonnegative row bounds. With integer head
rows I, the rounded correction cap is

    B/G = 1 + sum_i b_i/G + 1/G,

and its final pad 1/G exceeds 10^-12. Scaling each rounded row's
u,v and the center by G gives

    G^2 * ((B/G)^2 + signedScore(roundedRows,1))
      = total(I,N).

The exact saturation-point guard of #507 pays total(I,N) <= H_j*N
throughout the unbounded count half-line, including the final
saturated interval. Here H_j=1000*(1000*W_j^2-1) and
H_j/G^2+10^-9=(W_j/1000)^2=D_j^2. Thus the literal weighted square
is <= (32/31)*D_j^2*N, without a supplied source moment or tail budget.
Finally 2*a*max(0,L)<=L^2+a^2 with a=D_j*sqrt(N) and L=meanLoss-1
pays the actual adverse first moment under the SAME root weight.

The adaptive cell cover is [0,4,9,19,41,56,66,75,83,90,96]/288.
The Fourier reference mean at depth log2(m)+6 is identical to
OuterEndpoints.mean: all terms after log2(m) vanish because their
literal floor capacities are zero. The nonzero terms have exactly
the same p(z^w), w=2^i, and floor(m/w). Therefore at the actual
coverage coordinate k=OuterEndpoints.largeShift m z, the centered
square and adverse payoff are exactly the expressions needed by
#462. The new candidate actual_large_shift_moments has only the
physical hypotheses; no separate finite depth, arbitrary cell
membership, stochastic moment, or numerical acceptance hypothesis.

## Repair of #507 exact-head CI failure

Research run 46636656803, job 142604822531, failed building
BBFM7BellmanExactIntegerReplay with interpreter memory_exception,
exit 134, before the real endpoint transport could build. The
other compact scalar attempt #506 run 46636474831 also failed with
the same memory error. We replaced the closed check of nested
large powers and divisions by a literal integer row table with
separately proved multiplication-only RowOK guards, then split the
closed breakpoint comparisons into individual arithmetic proofs.
This avoids large natural division in the closed count checks.
The row table is *not* trusted: the source comparison uses its
explicit proved cross-product guards. The corrected #507 head
182ce886ae77541ef3570e4ca07a0b9676d48150 and this branch carry the
same corrected integer and real breakpoint modules; integrate them
only once. The new arithmetic proof strategy is not yet CI verified.
The full rational scalar replay is deliberately not imported in
this actual-moment branch so a scalar replay failure does not mask
source-law compilation.

## Independent exact diagnostics

Reproduced #507's original 82 eligible saturation-point comparisons
and ten positive scalar margins, minimum 100327/500000. In addition
verified all 240 multiplication-only row guards (10 cells * 6 rows
* 4 coefficients). All comparisons used integer/Fraction arithmetic.

For an independent literal-law check, use integer homogeneous masses
at tilt a/b. At one layer the source block for j has common
denominator b^(2*m) times the common child denominator, so its
integer weight is

    ((a+b)^2)^j * (a^2+b^2)^(m-j) * childMass(floor(j/2)).

Propagate the unnormalized first and second moments of
D*meanLoss using an integer common denominator D for the exact
coefficients 2*2^i*(p(z_i)-p(z_i^2)). With t the integer lag increment
and child moments (P,A,B), the new block moments are proportional to

    P, A+t*P, B+2*t*A+t^2*P.

Prefix sums give the exact conditional capacity law at each layer.
At the root multiply by q_num^(m-j)*q_den^j before summing and
divide by originalMass*q_den^m. Hence the weighted centered square
is (second-2*D*first+D^2*mass)/(D^2*originalMass*q_den^m).
No independence or approximated real probabilities is used.

Executed GMP exact integer comparisons on two physical cases:

    cell 1: m=2049, z=1/32: W≈1.02809, square/cap≈0.115669
    cell 9: m=2049, z=1/3:  W≈1.01567, square/cap≈0.295002

Both W<=32/31 and the centered square bound passed by exact
cross-multiplication; decimals here are display only. Longer
all-cell tests exceeded the session time limit; no full actual-law
sample sweep or runtime claim is made. The recurrence above gives a
reproducer independent of the original Bellman inequalities.

## Verification boundary and exact next dependency

The candidate theorems actual_adaptive_square,
actual_adaptive_three_moments, reference_mean_eq_coverage, and
actual_large_shift_moments connect the actual law to the count
certificate. They are not locally compiled: Lean/Lake/elan/gh absent,
and both GitHub and the Lean release server fail DNS in the execution
container. Required local check_research.py, leanchecker, and
endpoint audit have not run. Exact-head Research and review are
required, with all errors repaired before merging. The corrected
#507 run 46638556973 was still in progress when checked.

The remaining LC obstacle is the literal low-angle polar comparison
of #462, the deterministic variance/cubic/quartic and recovered
reserve transport #476/#483, and the real Gaussian/tail scalar
soundness and signed integral composition #479. No completed
numB coefficient inequality or terminal conjecture is asserted.
Keep #228/#442/#1 open. No protected source changes.
