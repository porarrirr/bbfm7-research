# Lower-half interior window (candidate)

Related: #1 and #2. Claim: 7274313663.

The remaining sufficient condition is, for every m >= 3, k >= 2 with
k + 1 < center (2*m), the original coefficient Turan inequality for numB (2*m).

The first edge is already covered by numB_first_edge. At the center,
unimodality gives both neighboring coefficients <= the central coefficient,
and nonnegativity permits multiplication. The index immediately below the
center is covered by BBFM.binaryLogConcavityBesideCenter. For k >= twice the
center the right neighbor vanishes. The other upper-half indices reflect
to the lower half with the two factors interchanged. Odd parameters use
evenParametersSuffice. No claim is made about the remaining window itself.

Candidate Lean theorem: Swarm.BBFM7.EdgeWindow.interiorWindowSuffices,
commit d299dcea16ce241ca5f114ca8ade488e500c2cfe.
The local execution environment has no lean, lake or gh executable and
cannot resolve github.com for git clone. GitHub connector equivalents were
used for branch, claim and commit. Local check_research.py was not run.
Next: run Research verification on the PR; correct any elaboration failures.
A second-edge estimate was not established. No terminal proof or refutation.
