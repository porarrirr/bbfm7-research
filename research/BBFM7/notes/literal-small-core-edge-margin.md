# Literal positive-core small-index margin

Root #1, task #243; dependencies #86 head c8b0260bca8e0a1a4956c938aae6e244d1bff084 (Research verification 46465607711, success). This addresses the k=1..10 part of the all-row assembly in #160, separately from the quadratic k>=11 variance route #235/#239 and saddle overlap #228.

## Mathematical proof

Let M=m-1>=8191, C_r=(core m).coeff r, w(s)=b(s+1), and define

    B_r = sum_{s=0}^M choose(s,r) w(s)
    S_r = 2^r B_r
    L_r = sum_{s=0}^M choose(2s,r) w(s).

The actual core recurrence, unrolled by induction, gives

    core m = sum_{s=0}^{m-1} tailFactor(m,s+1) (1+X)^(2s) numB(s+1)(X^2).

Each even-factor coefficient is nonnegative, its constant is b(s+1), and its half-scale l-th coefficient is at most b(s+1)(2m)^l by the existing halfBlock_bound. Therefore, with no coefficient-envelope assumption,

    S_r <= L_r <= C_r <= sum_{l=0}^{floor(r/2)} (2m)^l L_{r-2l}.

For r<=11, monotonicity of the actual partition weights and binomialMoment_ratio_step give, at any a<r,

    (M-a) B_a <= (a+2) B_{a+1}.

Since M>=8191 and a<=10, M <= (4/3)(M-a) and (4/3)(a+2)<=16. Thus B_{r-d} <= R^d B_r for R=16/M and all d<=r. The exact paired binomial expansion

    L_r = sum_d 2^(r-2d) choose(r-d,d) B_{r-d}

with choose(r-d,d)<=12^d bounds L_r by S_r times a finite geometric sum with ratio x=12R/4=48/M. This proves (1-x)L_r<=S_r. Substitute this into the actual core upper comparison and use the same step bound on B_{r-2l}; the second geometric ratio is y=(2m)R^2/4=128(M+1)/M^2<=144/M. Therefore

    (1-y)(1-x) C_r <= S_r.
    x+y <= 192/M <= 1/40.
    (39/40) C_r <= S_r <= C_r.                 (0<=r<=11)

The existing normalized moment margin gives, at each 1<=k<=10,

    S_{k-1} S_{k+1} <= ((k+1)/(k+2)) S_k^2 <= (11/12) S_k^2.

Also S_k>0 because its top summand is strictly positive. The exact rational payment
(11/12) <= (39/40)^2(31/32) now proves

    C_k > 0,
    C_{k-1} C_{k+1} <= (31/32) C_k^2,

i.e. C_k^2 <= 32(C_k^2-C_{k-1}C_{k+1}). This is uniform for every row m>=8192, not a finite coefficient scan. It is stronger than the common all-row 1/(2^31 m^2) margin on these indices. It uses no prior-row LC/PC hypothesis and no external computation result. No special cases at k=1 or k=10 are dropped: r=0..11 is covered by the envelope.

## Formalization

New module Swarm/Contributions/BBFM7SmallCoreEdge.lean; endpoint
Swarm.BBFM7.SmallCoreEdge.small_core_margin. It contains the actual core
recurrence unrolling, coefficient comparisons, exact geometric estimates
and the final integer coefficient inequality. No terminal theorem or
general claim about the other regions.

Local lean/lake/gh are absent; git ls-remote failed DNS. Hence the required
python3 scripts/check_research.py --base origin/main cannot be run in this
environment. Used connector equivalents of board claim and branch/commit.
The new Lean file is a candidate pending the pinned Research verification,
not yet a kernel-certified result. This PR is stacked on #86 so that its
diff does not duplicate #86. Keep root and task open until the relevant
kernel verification and review; retarget/rebase on main after the dependency
is merged.
