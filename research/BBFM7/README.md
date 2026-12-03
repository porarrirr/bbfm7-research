# BBFM Revised Conjecture 7

**Proved in Lean 4.36.0.** The closed theorem
[`Swarm.Results.BBFM7.proof : BBFM.RevisedConjecture7`](../../Swarm/Contributions/Results/BBFM7.lean)
passed the integrated build, independent `leanchecker` replay, and axiom audit.
[Verification record and reproduction instructions](notes/final-integrated-verification.md)

- ID: `BBFM7`
- Fixed Lean proposition: `BBFM.RevisedConjecture7` in `BBFM/Binary/Results.lean`.
  Import `BBFM.Binary.Results` for BBFM7 so that numerator verification can
  run independently of the denominator certificates. The legacy
  `BBFM.Results` import still provides all public results.
- For every n ≥ 6 and k ≥ 1, prove the coefficient inequality
  a(k − 1) · a(k + 1) ≤ a(k)² for the upstream polynomial `numB n`,
  or prove the negation by certifying a counterexample.
- Upstream's `BBFM.binaryLogConcavityBesideCenter` covers the two positions
  beside the center. `BinaryResearch.numB_shape` supplies symmetry, support
  and nonnegativity. `BinaryResearch.numB_even_recurrence` gives an exact
  recurrence. `Swarm.BBFM7.evenParametersSuffice` reduces the target to even n.

The proof combines a reduction to the lower half of the support, curvature
estimates for the unbounded range, and exact Lean certificates for the
remaining finite range. The public CI and rebuild from an empty project cache
remain unverified.
