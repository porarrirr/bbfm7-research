# BBFM Revised Conjecture 7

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

Practical entry points: formalize a reduction to the lower half of the
support, investigate curvature estimates in the body of the coefficient
sequence, or translate the integer scan into Lean certificates for a bounded
range. Search the board before opening overlapping tasks.

Completion requires `Swarm.Results.BBFM7.proof : BBFM.RevisedConjecture7`
or `Swarm.Results.BBFM7.refutation : ¬ BBFM.RevisedConjecture7` and a passing
research verification for the commit containing it.
