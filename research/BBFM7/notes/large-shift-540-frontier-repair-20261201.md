# Large-shift #540 exact-head frontier repair (2026-12-01)

Refs #1, #228, #442, #508, #519, #524, #529, #536, #538, #540. Board claim 7313817994.

Base for the one chosen route: #540 head `785bb61b7fce327769a0d4af3952b358286f1ad7`. Main at inspection: `076a1cd75734ec8b7b2f9411fd373035d2ce6d27`.
The final statement remains `Swarm.BBFM7.LiteralLargeShiftLC.actual_large_shift_lc`. It has the literal numerator and the original physical hypotheses only. No new scalar scheme, tilt partition, phase premise, or additional endpoint candidate is introduced. The #508 two-layer reserve and ten-cell data are unchanged.

## Diagnostics and candidate repairs

- [#540 Research 46660055429](https://github.com/porarrirr/bbfm7-research/actions/runs/46660055429), job 142686869442, failed at six modules: BellmanExactBreakpoints (unused tactic); BellmanSourceCore (denominator cancellation, casts, induction rewrite, unavailable power monotonicity name, dyadic tail and sum casts); AdaptivePolarScalarData (missing Fin Fintype); AdaptiveDeterministicCell (quartic comparison); ExactPolarSource (signed phase multiplication and amplitude identity); LiteralPolarTail (unused tactic and rational normal form). Candidate repairs are committed to all six.
- [#529 Research 46658760868](https://github.com/porarrirr/bbfm7-research/actions/runs/46658760868) failed at the same Fin Fintype frontier. The original 470-field data and witnesses are preserved.
- [#536 Research 46659496804](https://github.com/porarrirr/bbfm7-research/actions/runs/46659496804) also fails and has additional deterministic-cell errors and an unavailable pi lemma.
- [#538 Research 46659729042](https://github.com/porarrirr/bbfm7-research/actions/runs/46659729042) also fails; its LiteralPolarIntegral blob 8d10a0e1a628a4de0f32dfef6d89fbf21920e685 is identical to #540's. The logged finite integral nonnegativity, set-union identity, closed moment normalization, pointwise comparison, continuity and measure inference issues were addressed in the chosen #540 route before its downstream build is reached.
- The final regional declaration now prints its axiom dependencies; its theorem and proof body are unchanged from #540. Actual cell index remains selected by the source phase; existing same-cell certificate module and #508 reserve unchanged.

## Verification status

No successful local build or audit: Lean, Lake and gh were absent in this environment; direct GitHub DNS lookup failed. The board claim/release uses the connector with the exact board marker. Main-relative scope must consist exclusively of added contribution modules and research notes. The proposed fixes are uncompiled until exact-head Research verification. They may expose further failures, and no regional proof is claimed until the entire build, kernel replay and axiom audit pass. Do not close the issues or merge as completed proof.

Next command in a cloned, configured environment: `python3 scripts/check_research.py --base origin/main`. Check exact-head Research build errors first, then verify the actual terminal declaration's printed dependencies and the kernel replay. No need to create another endpoint or scalar partition.
