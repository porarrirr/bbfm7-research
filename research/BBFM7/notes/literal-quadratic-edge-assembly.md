# Literal quadratic-edge assembly and failed scalar-budget repair

Root #1, issue #235. Base: PR #251 at 1ee12af64fc07fc178991b4a9961e9bae6ffa828; depends on verified #86 head c8b0260 and imports its actual positive-core bounds. Reuses the verified #232 moment module at 699f3ee6ecdd7b10f587712a1904443646b92d56 and the four candidate joint-slice modules of #239 at 789fc51ccb2c88849500dc3635dffa7423c00c48. This is an alternative stacked continuation; do not merge both copies of the joint modules.

New mathematical result at source level: for all natural M,k with k>=11 and 4(k+2)^2<=M, put A_r=(core (M+1)).coeff r. Then

    A_k^2 <= 32(k+1) (A_k^2 - A_(k-1) A_(k+1))
          <= 2^31 (M+1)^2 (A_k^2 - A_(k-1) A_(k+1)).

The first inequality follows from the literal joint slice estimate of #239, not from an extra probabilistic or block-envelope assumption. Define H(M,s,l) to be the coefficient of tailHalf(M+1,s+1)*numB(s+1) at l, cast to rationals. The actual H is nonnegative, H(M,s,0)=b(s+1), and H(M,s,l)<= (2(M+1))^l b(s+1) for s<=M by #86. The identity from #251's core_unrolled and block_half is
A_r = sum_{s=0}^M sum_{l=0}^{floor(r/2)} H(M,s,l)*choose(2s,r-2l).
Exact even-index reindexing, including zero binomial tails, and finite sum interchange prove this identity. Applying the joint theorem and multiplying the resulting inequality by 32 gives the first displayed margin. Its right-hand factor is nonnegative since A_k^2>=0 and 32(k+1)>0; the hypothesis implies k+1<=M+1, so increasing the factor to 2^31(M+1)^2 is valid. The range is unbounded in both parameters.

The last CI of #239 (46542161140) failed on the polynomial potential recurrence (unqualified pow_succ rewrote a square), missing explicit nonnegativity of a Y-power, a no-goals tactic and ordinary Rat decide reduction stuck. The copied budget uses the explicitly instantiated pow_succ, linear_combination of the telescoping equality, the existing Ypow_nonneg, and norm_num with all rational budget definitions explicitly unfolded for the closed scalar cases. This is kernel-proof tactic arithmetic, not an imported numerical certificate. No new axiom or placeholder is used.

Limits: no local Lean/Lake/gh and direct git DNS unavailable, so the required local check_research.py could not run. The source-level assembly and budget repairs are Lean candidates until the pinned Research CI checks the new head. Parent #251's verification is also pending. The other all-row analytic regions and complete finite checker are not proved. Keep #235 and #1 open until verified, and rebase on integrated dependencies rather than merging duplicate copies.
