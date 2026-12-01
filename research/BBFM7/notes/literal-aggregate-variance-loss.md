# Literal all-tilt aggregate retained-variance loss

Refs #1, #143 section 4, #194/#199, #234/#236, #175/#186, task #237.
Stacked on #186 head 230baefbd359e45f0ecf0788d9a9f24ff50fa590 (Research verification success at inspection). Main inspected at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The new module is a mathematical proof with a Lean candidate, not a verified terminal theorem.

## 1. Exact conditional MGF, uniform in the actual tilt

Use the literal source/core conditional block weights and normalized transitions from #176/#186. For 0<z<=1 set p=z/(1+z), r=(1+z^2)/(1+z)^2=1-2p(1-p). The zero-extended excess weights satisfy w(e+1)<=r w(e); for the top positive-core law truncate at j>=1. The new bound does not require the fine-scale assumption z>=3/5 used by #209.

For v=exp(p/2), the finite affine-test theorem actual_excess_mgf of #186 gives
    (1-rv) E[v^e | prefix] <= 1-r.
The supporting line exp(-x)>=1-x gives v<=1/(1-p/2). The exact scalar inequality
    (1+2r)(1-p/2)-3r = p*(1/2-2p^2)>=0
shows rv<=(1+2r)/3<1 (since p>0 and r<1). Hence
    E[exp(p e/2) | prefix] <= 3/2.
This uses a finite sum, not an infinite geometric distribution or an independent coupling.

For the child of row M with previous lag l, the minimum child lag is
    h=floor(M/2)-floor((M-l)/2)<=(l+1)/2.
The child probability p'=z^2/(1+z^2) is at most p and at most 1/2. Therefore
    E[exp(p' l'/2) | l] <= (3/2) exp(p l/4+1/8).
For X=exp(p l/4), use
    X <= 7/8+(2/7) X^2
from (X-7/4)^2>=0, and exp(1/8)<=8/7. This yields the affine conditional bound
    E[exp(p' l'/2) | l] <= 3/2+(24/49)exp(p l/2).
The initial excess equals the initial lag. Since 3/2+(24/49)*3=291/98<3, induction by actual finite conditional expectation proves at every depth
    E exp(p_i l_i/2) <= 3.
This is stronger than the constant 10 in #143 (and covers the complete 0<z<=1 range). No assumption on the preceding moments or source LC/PC is used.

## 2. One actual aggregate event

Define the full finite joint expectation by successive actual normalized block choices, prepending the chosen lag to the remaining path. The marginal at each retained level is the existing pathExpect from #186. For any finite set of stride weights w_i (zero permitted for omitted levels), put S=sum w_i^2>0 and R=2 sum w_i^2 p_i l_i. With alpha_i=w_i^2/S, the deterministic supporting-line proof of Jensen gives
    exp(R/(4S)) <= sum alpha_i exp(p_i l_i/2).
Indeed put t=sum alpha_i x_i; then exp(t)*(1+x_i-t)<=exp(x_i) and summing with weights alpha_i proves the inequality. Taking the actual joint expectation gives E exp(R/(4S))<=3. Markov in its pointwise indicator form now proves
    Pr(R>=V/8) <= 3 exp(-V/(32S)).
This includes equality and is a single event, not a union bound or independent-lag estimate. For the #143 retained strides w_i<=8L, S<=256L^2/3. When V>=N L^2/2,
    Pr(R>V/8) <= 3 exp(-3N/16384).
No new deterministic reference variance result is claimed; #236 supplies a separate candidate for those bounds.

## 3. Verification

New module Swarm/Contributions/BBFM7AggregateLoss.lean: excess_scaled_mgf, conditional_scaled_mgf, child_scaled_mgf, actual_scaled_lag_mgf, joint_marginal, actual_weighted_bad_probability, actual_retained_bad_probability and effective_count_exponent.

Independent exact Python Fraction diagnostic: 1000 scalar comparisons, 1176 literal conditional MGF inequalities, 324 actual marginal laws, all PASS. Rows m in {1,2,3,5,8,13,21,32}; tilts in {1/100,1/10,1/3,1/2,3/4,1}; top cutoff b=0,1. Compute exact B(M,j,t)=(1+t)^(2j)(1+t^2)^(M-j)*sum_{h<=floor(j/2)}B(floor(M/2),h,t^2) with B(0,0,t)=1, normalize each actual conditional law, propagate prefix masses to floor(j/2), and test the marginal exponential with the rational upper bound (1-p/32)^(-16*l). These diagnostics are not kernel evidence or the proof of the infinite domain.

Local lean/lake/gh unavailable and git ls-remote fails DNS. Mandatory python3 scripts/check_research.py --base origin/main cannot run here. Board CLI replaced by connector-equivalent claim and release; new files only, no protected modifications, no added axioms or placeholders. Draft pending pinned Research verification and independent review. Keep #237 open until verified; #1 remains open. The rest of the Fourier comparison and integration, central and outer interval replay, and original finite-row certificate remain separate.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3340 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
