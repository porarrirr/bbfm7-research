# Literal large-shift exact-head CI repair (2026-12-01)

Refs #1, #228, #442, #508, #518, #519, #524, #529, #536, #538, #540.
Board claim 7313820494. Independent branch from #540 exact head
785bb61b7fce327769a0d4af3952b358286f1ad7; comparison to main
076a1cd75734ec8b7b2f9411fd373035d2ce6d27 showed only new files.

## Reproducible frontier

Research runs 46660055429 (#540), 46659729042 (#538), 46659496804 (#536)
and 46658760868 (#529) all failed. #540 built AdaptiveDeterministicBudget,
ExactPolarFactors, TwoLayerPolarDamping (including actual_weighted_two_layer),
and LiteralRootArc. Its six failed modules are the six repaired below.
#538 additionally exposed LiteralPolarIntegral failures after a different
LiteralPolarTail attempt. No verified final endpoint was reported.

## Changes on this branch

- AdaptivePolarScalarData: import the finite-type instance for Fin; leave
  all ten cells, 470 fields, and rational values unchanged.
- BellmanExactBreakpoints: remove a tactic after denominator clearing that
  was reported unused.
- AdaptiveDeterministicCell: fold the exact same rational quartic rounding
  argument before transitivity; preserve the row and cap.
- ExactPolarSource: use the complete cis addition identity; explicitly fold
  the actual path amplitude on both sides of the signed comparison.
- LiteralPolarTail: remove an unused tactic, match the signed exponent
  literally without changing the high-arc charge.
- BellmanSourceCore: repair denominator identities, explicit casts, the
  exact recursive unrolling, unit-interval power antitonicity by a finite
  exponent decomposition, and the dyadic tail/sum comparisons.
- LiteralPolarIntegral: use #538's logged integral diagnostics to repair
  pointwise nonnegativity, the integral split, explicit continuity/volume
  inference, and the signed curvature proof syntax.
- LiteralLargeShiftLC: explicit depth/stride power identities, associativity
  and root variance transport. Keep its theorem statement and actual cell
  selector unchanged.

The original #508 two-layer proof is untouched. The cell match and #529
scalar data are unchanged except for the finite-type import. No new
partition, analytic acceptance premise, new axiom or native shortcut.
The literal target is still
Swarm.BBFM7.LiteralLargeShiftLC.actual_large_shift_lc.

## Verification status

Local lean/lake/gh are absent and git ls-remote fails to resolve github.com
in the local runtime. The board claim was posted through the GitHub
connector using the board protocol. The mandatory local
python3 scripts/check_research.py --base origin/main could not be executed.
All repairs are uncompiled candidates, not evidence of a complete proof.
Research verification for the exact PR head and main base must build every
dependency and audit the terminal theorem. Check fresh diagnostics,
particularly BellmanSourceCore, the dependent moment/phase modules, scalar
soundness, LiteralPolarIntegral and LiteralLargeShiftLC. Do not close #1,
#228 or #442 or merge as a verified theorem on this evidence.
