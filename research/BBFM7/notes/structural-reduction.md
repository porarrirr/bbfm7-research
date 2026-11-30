# Structural reduction for BBFM7

Status: candidate contribution, pending full repository verification. Related: root #1 and task #2. Claim comment: `#issuecomment-7274129562`.

## Verified reduction intended by the new module

`Swarm/Contributions/BBFM7StructuralReduction.lean` isolates the ordinary lower-half obstruction and the smaller strict-interior obstruction.  The module deliberately uses only the binary endpoint `BinaryResearch.CorrectedBinaryLogConcavity` in its reduction statements; that is definitionally the proposition used by the registered public endpoint, but the module avoids importing the protected denominator endpoint while it is being compiled.  It is not a terminal proof and does not add `Swarm.Results.BBFM7.proof`.

The structural steps are:

1. Odd parameters reduce to even parameters by `BinaryResearch.numB_even_part`.
2. `BinaryResearch.numB_shape` gives support `[0, 2*center n]`, symmetry, nonnegativity, and lower-half monotonicity.
3. Outside the support the right neighbor is zero, so the Turan inequality is just nonnegativity of a square.
4. An upper-half index `k` reflects to `j = 2*center n - k`; the two outer factors are interchanged, so ordinary multiplication commutativity finishes the reflected inequality.
5. At the center both neighbors are bounded by the center (lower monotonicity on the left and reflected upper monotonicity on the right), so the central Turan inequality follows from nonnegativity.
6. The first edge `k = 1` is `BinaryResearch.numB_first_edge`.
7. The index immediately below the center is the first component of `BinaryResearch.source_adjacent_to_center_logconcavity_all`.

Consequently the exact ordinary remaining hypothesis is

```lean
Swarm.BBFM7Structural.InteriorEvenLowerHalfLC
```

namely, for every `m >= 3`, every `k >= 2` with `k + 1 < BinaryResearch.center (2*m)`,

```lean
(numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1)
  <= (numB (2*m)).coeff k ^ 2.
```

The reduction theorem is `Swarm.BBFM7Structural.revisedConjecture7_of_interiorEvenLowerHalfLC` / `interior_even_lower_half_reduction`.

## Quantitative route

The module also exposes two power-concavity reductions:

* full source power-concavity `BinaryResearch.SourcePowerConcavity` implies the coefficient conjecture;
* the stronger even lower-half predicate `EvenLowerHalfPC` reflects to full power-concavity and then implies the coefficient conjecture.

These statements do not solve power-concavity.  They are included because existing upstream refinement and smoothing theorems preserve quantitative power-concavity, while ordinary log-concavity is not known to be preserved by the same recurrence transformations.

## Evidence and dead ends

The exact integer scan reported in the earlier research thread checked 463,352 interior inequalities at even parameters through `n = 512` with no counterexample.  This is computation only, not a Lean certificate.  Small experiments warn that naive additive or convolution closure of log-concavity/power-concavity is false without extra mixed-defect or interlacing hypotheses.  Thus the recurrence cannot be closed merely by adding separate log-concavity conclusions for its two summands.

At `n = 6`, one exploratory coefficient triple had negative discrete curvature but still positive ordinary log-concavity slack.  Hence negative curvature alone does not refute the power-concavity route; the exact quantitative parameter and support position matter.

## Remaining obstruction

No terminal proof or refutation has been obtained.  The smallest ordinary sufficient obstruction exposed by this module is exactly `InteriorEvenLowerHalfLC` above.  The stronger quantitative obstruction is `EvenLowerHalfPC` (or the already registered proposition `BinaryResearch.SourcePowerConcavity`).

The repository-wide baseline currently has an independent infrastructure blocker recorded as issue #17: Research verification on `main` can fail in protected denominator modules with excessive-memory errors.  No protected source was changed here.  Full verification must therefore distinguish contribution errors from that baseline failure.
