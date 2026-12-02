# Exact saddle-overlap audit (#187)

Root #1, refs #158, #149, #160, #162. This is an independent
proof of the literal reference-mean connection condition, **not**
a proof of the analytic curvature estimates or the conjecture.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

Use the exact finite reference mean at effective count N:

    mu_m(N) = sum_(0<=i<=floor(log2 m)) 2 floor(m/2^i) 2^i / (1+exp(N 2^i/m))
    k_c(N) = mu_m(N) - c m/N.

The sign of the shift is important. To connect the #158/#149 edge
endpoint k_5(384) to the #162 inner endpoint k_5(128), the #160
shoulder map k_3 needs k_3(512) <= k_5(384) and
k_5(128) <= k_3(128). The exact required mean difference is
(5/384-3/512)m = 11m/1536.

## Direct secant proof (no differentiability premise)

For 0 <= x <= y <= 1, exp(x)>=1, exp(y)<=3 and
exp(y)-exp(x)=exp(x)(exp(y-x)-1)>=y-x. Therefore

    1/(1+exp(x)) - 1/(1+exp(y)) >= (y-x)/16.

For every integer m>=8192 choose w=2^floor(log2 floor(m/512)).
Then 512w<=m<1024w and w is one of the literal reference
scales. Since m=w floor(m/w)+(m mod w) and floor(m/w)>=1,
2 floor(m/w) w>=m. Set x=384w/m, y=512w/m. Its single
nonnegative contribution to mu_m(384)-mu_m(512) is at least
m * (128w/m)/16=8w>m/128. All other summands are nonnegative
by monotonicity of exp and inversion of positive denominators.
Hence

    mu_m(384)-mu_m(512) > m/128 = 12m/1536,
    k_5(384)-k_3(512) > m/1536,
    k_3(128)-k_5(128) = m/64 > 0.

This is weaker than the derivative-based bound in #160 but
already strictly stronger than the needed endpoint separation.
It applies uniformly to all integer m>=8192 without numerical
samples, a finite mesh, or a dyadic approximation to the mean.

The map k_3 is continuous on [128,512]: the finite sum has
positive logistic denominators and N is positive. The
intermediate value theorem therefore gives, for every real k
between k_5(384) and k_5(128), some N in [128,512] with
k=k_3(N). In particular it works for every integral coefficient
index, even if the shifted saddle map is not monotone. The
candidate #160 already covers this parameter subinterval
externally at m>=8192. Its analytic estimate itself is not
established by this transport theorem.

## Lean status

New module Swarm/Contributions/BBFM7ExactSaddleOverlap.lean:
reference_mean_gap, outer_overlap, inner_overlap, bridge_covers.
The definition uses Nat.log 2 m and the exact finite dyadic
reference sum from the notes, not a surrogate or a real mean
supplied as a hypothesis.

Remaining terminal requirements: kernel-certified #160/#158
analytic estimates and #162 coarse certificates, full finite
bridge replay, count absorption and source-margin assembly.
Other current tasks #166, #169, #174/#175, #177/#178, #183
and PRs #179, #180, #181, #182, #184, #185, #186 cover
different layers; do not duplicate them.

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). No protected sources were changed.
Do not close #1 until the terminal criteria are met.
