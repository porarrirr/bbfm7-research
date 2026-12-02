# Fixed-index eventual log-concavity via binomial moments

Root #1; task #22. Mathematical derivation, not a source-level verified Lean theorem yet. The accompanying modules contain candidate proofs of convexity of binomial tail ratios, LC of their positive complementary mixtures, and the discrete Abel identity transferring this to the normalized binary-partition moments.

## 1. Exact normalized moment inequality

Fix m and a nonnegative nondecreasing weight w(j), j=0,...,m. Define
B_r = sum_{j=0}^m choose(j,r) w(j), M=m+1.
Set d_0=w(0), d_i=w(i)-w(i-1) for i>0; all d_i>=0.
By finite summation and the hockey-stick identity,

    B_r / choose(M,r+1)
      = sum_{i=0}^m d_i [1 - choose(i,r+1)/choose(M,r+1)].

For i<M put q_t=choose(i,t)/choose(M,t) for 0<=t<=M.
For t+2<=M and t+1<=i, write u=M-t, v=i-t. The exact adjacent
recurrences are u q_{t+1}=v q_t and (u-1) q_{t+2}=(v-1) q_{t+1}.
They give

    u(u-1)(q_t - 2 q_{t+1} + q_{t+2}) = q_t (u-v)(u-v-1) >= 0.

When i<t+1 both q_{t+1},q_{t+2} vanish, and convexity still holds.
Also 0<=q_t<=1. Consequently the normalized B_r are nonnegative and
arithmetically concave as r varies. Arithmetic concavity implies LC.

In particular, for 1<=k and k+1<=m,

    B_{k-1} B_{k+1} <= B_k^2 * (k+1)/(k+2) * (M-k-1)/(M-k)
                     <= B_k^2 * (k+1)/(k+2).

The strict uniform margin for each fixed k is stronger than a bare LC
statement. This works for every nonnegative nondecreasing weight, not
only binary partition counts.

## 2. Source recurrence approximates these moments

Write a_r(n)=coeff_r(numB n), A_r(m)=a_r(2m), b(n)=a_0(n).
Let B_r(m) use w(j)=b(j), and S_r(m)=sum_{j=0}^m j^r b(j).
All bounds below are uniform in m, with constants allowed to depend on the
fixed index r. Use the checked source recurrence, the geometric jump,
b_even_sum and b_mono.

First, a_r(n) <= b(n)(2n+1)^r for every fixed r>=0. Indeed the summand
hBPartition has at most sum_j floor(n/2^j)<=2n individual slots, each
of positive integer weight. A subset contributing degree r has at most
r slots. Encode it injectively by the ordered selected slot IDs padded
with a sentinel to length r. Thus at most (2n+1)^r choices per partition.
For r=0 the bound is exact.

For m>=1, the recurrence gives

    A_r(m)-A_r(m-1)
      = choose(2m,r)b(m)
        + sum_{1<=t<jumpLength(m-1), 2t<=r} A_{r-2t}(m-1)
        + sum_{1<=i<=floor(r/2)} choose(2m,r-2i) a_i(m).

Every omitted term is nonnegative. Since
b(2m-2)=sum_{j=0}^{m-1} b(j)<=m b(m), the first additional sum is
O_r(m^{r-1} b(m)): each summand is at most
(4m+1)^{r-2t} m b(m).
In the second additional sum each summand is bounded by
(2m)^{r-2i}(2m+1)^i b(m)=O_r(m^{r-1}b(m)).
There are at most r terms of each kind.

Also choose(2m,r) >= 2^r choose(m,r) by grouping the 2m objects into m
pairs and choosing r distinct pairs and one object per pair. The difference
counts subsets selecting both objects of some pair and is bounded by
m choose(2m-2,r-2)=O_r(m^{r-1}) for r>=2; it is zero for r=0,1.
Telescoping the recurrence and using A_r(0)=0 for r>=1 gives

    A_r(m) = 2^r B_r(m) + E_r(m),  0 <= E_r(m) <= C_r S_{r-1}(m).

For r=0, A_0(m)=B_0(m) exactly.

## 3. Relative error tends to zero

For r>=1 the nonnegative weights j^{r-1} b(j) are nondecreasing. Pairing
j with m-j, or applying BinaryMoments.mean_ge_half, yields

    m S_{r-1}(m) <= 2 S_r(m).

For m>=2r, the contribution to S_r from j>=2r is at most 2^r r! B_r,
since choose(j,r)>= (j/2)^r/r!.
The remaining j<2r contribute at most (2r)^{r+1} b(2r), which is at
most (2r)^{r+1} B_r by the term j=2r. Thus S_r <= D_r B_r, and

    2^r B_r(m) <= A_r(m) <= 2^r B_r(m) (1 + K_r/m)

for some finite K_r depending only on r (take K_0=0).

For any fixed k>=1, choose m large enough for r=k-1,k,k+1. Combining
the exact moment margin with the relative bounds gives

    A_{k-1}(m) A_{k+1}(m) / A_k(m)^2
      <= (1+K_{k-1}/m)(1+K_{k+1}/m) (k+1)/(k+2) < 1

for all sufficiently large m. Here B_k(m)>0 follows from b(m)>0 and
m>=k. Odd n uses numB_odd. Thus mathematically:

    for every fixed k>=1, there exists N(k) such that
    for every n>=N(k), the source coefficient inequality is strict.

This is not the original all-index conjecture: N(k) may grow rapidly,
and no estimate here handles k growing with n. In particular it does not
justify a terminal theorem.

## 4. Formal status and next work

Candidate Lean core: Swarm.BBFM7.BinomialMoments.tailRatio_convex,
tailMixture_concave, tailMixture_logconcave; normalizedMoment_concave,
normalizedMoment_logconcave, normalizedBinaryMoment_logconcave.
Remaining: formalize a source coefficient bound, quantitative recurrence
error bounds, and combine with
the strict margin. Investigate sharper estimates for k increasing with m,
or a different central-region proof.

The binomial-moment core now compiles locally with `-M6144` and
`-DwarningAsError=true` after narrowing the root import away from all of
`Mathlib` (the broad import exceeded the 6 GiB interpreter budget). It supplies
`normalizedBinaryMoment_logconcave`; the source-level cubic edge is completed
in the companion modules described in `uniform-cubic-edge.md`. This is still
not a terminal theorem. Full verification command:
`python3 scripts/check_research.py --base origin/main`.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
