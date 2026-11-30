# Geometric-source PC at arbitrary parameter

Refs #1, #62, PR #52. Status: candidate Lean theorem, not a terminal solution.

The large-index obstruction reported in #35 and PR #52 rules out simply assuming the strong mixed-power condition of the earlier residual-only induction. The relaxed DoublePC approach needs geometric source PC at 4m-1 for the new source index n=2m. There is no need to require a second residual in this part of that route.

Let t be the previous half-index, c=center(2t), q=jumpLength(t), R=residual(2t), G=jump(t)*numB(2t). The exact existing decomposition gives

    G = uniform(2q)*R + geometricCorrection(t).

For any p>=1, suppose R satisfies PC(p). The upstream uniform closure gives PC(p+1) of the uncorrected geometric core.

- At lower-half k with k+1<c, all three coefficients agree exactly with the core, including the left zero boundary.
- At k=c-1, if t is even then q=2. The existing lower-bound curvature estimate (3^(2t)+2*2^(2t)) absorbs the correction curvature, bounded below by -4*amplitude(2t). This is ordinary concavity, hence PC at every parameter >=1.
- If t is odd, the correction is nonpositive and only changes the right member of this boundary triple. For p>=1 and nonnegative left/middle coefficients, reducing the right member preserves PC(p); use the exact linear-in-right-coefficient characterization.
- For c<=k<=center(2t+2), the unconditional geometric central curvature theorem gives ordinary concavity. Reflection and support cover every remaining index.

The simple identity

    D_p(a,b,c)=(p-1)(b^2-ac)+b(2b-a-c)

shows that nonnegative ordinary concavity implies PC(p) for all p>=1, without needing the monotonicity of the triple or treating the peak separately.

Candidate theorem `Swarm.BBFM7.GeometricPower.geometric_source_pc_of_residual` therefore closes the entire geometric transfer for all t>=49 and all p>=1. Its specialization `doublePC_geometric_of_residual` is the exact geometric premise of PR #52 assuming PC(4m-2) on the previous first residual.

The required residual PC is still open. The separate PR #58 gives a reverse-Bernoulli variation estimate, which can also be applied to the center-corrected source as input and first residual as output, if its variation budgets are established. The mixed slope-proximity inequality of PR #52 is independent and still open.

No protected file changes. Candidate Lean module commit 1ea7b430af2b8ad05b11d591f8147f8f7ffa6e41. Local Lean/lake/gh unavailable and direct Git DNS fails; Research CI must compile and replay. No claim of kernel verification yet.
