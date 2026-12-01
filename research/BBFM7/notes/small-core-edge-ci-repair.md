# Pinned CI repair of the literal small-edge proof

Task #243, root #1. Supersedes #245 at 75690fe7e2bb172b715eb4db664c255602536bf1, whose author released the attempt. This branch starts at the same CI-passing dependency #86 at c8b0260bca8e0a1a4956c938aae6e244d1bff084, adds the repaired module (not an edit of a main/base module), and does not modify the dependency. The proof strategy and original derivation are credited to [the previous note](https://github.com/porarrirr/bbfm7-research/blob/75690fe7e2bb172b715eb4db664c255602536bf1/research/BBFM7/notes/literal-small-core-edge-margin.md).

## Independent audit

For M=m-1>=8191, the monotone weight moment bound is (M-a) B_a <= (a+2) B_(a+1). For 0<=a<=10, M <= (4/3)(M-a) and (4/3)(a+2)<=16, giving B_(r-d)<=(16/M)^d B_r for 0<=d<=r<=11. Inserting this into the two literal coefficient sums gives (1-x)(1-y)C_r<=S_r<=C_r with x=48/M, y=128(M+1)/M^2<=144/M. Since 192*40=7680<=8191, (1-x)(1-y)>=39/40. The final rational comparison is exact: (39/40)^2*(31/32)-11/12=653/153600>0. Hence for every m>=8192 and 1<=k<=10 the proposed endpoint is strict positive-core margin at least 1/32, with no inductive LC/PC or numerical premise. The edge case k=1 includes r=0 and k=10 includes r=11.

## Reproducible diagnostic and repair

Run 46543066502 (job 142286514434) on #245 reports only three deprecated conditional rewrites (lines 51,61,72) and an unsolved equality at line 155. The latter is caused by the coercion from Nat to Rat under a power: the left side contains the atom `↑(2 + M * 2)` and the right side `2 + ↑M * 2`. The equality follows from preservation of addition and multiplication by the canonical Nat cast; normalize casts before ring. This is necessary to justify interchanging the two actual finite coefficient sums. Use conditional simplification rather than the deprecated if_pos. No statement, bound, or imported dependency is changed. The endpoint is `Swarm.BBFM7.SmallCoreEdge.small_core_margin`.

The previous failed run prints an unresolved-proof dependency; it is not a verified theorem. The repaired source passes the forbidden-token expression from scripts/check_research.py. Local pinned Lean/Lake/gh and direct Git DNS are unavailable, so the required local replay cannot be executed in this session. Require current-head Research verification and kernel replay before accepting this task as done. Rebase/retarget after #86 integration. Do not close root #1 or infer the global theorem.
