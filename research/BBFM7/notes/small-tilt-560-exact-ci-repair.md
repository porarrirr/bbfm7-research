# Small-tilt exact #560 CI repair

Refs #314, #560, #558, #494, root #1. Claim 7317206705.
Base candidate 23151e0f9863d41b9adfe7905e4d987c3c490322.
Research run 46680559719/job 142760413013 failed in six modules. #558 run 46678775764 was cancelled after replay bands 1–3; #494 run 46632787101 succeeded.

Commit d2bea07381e855a132bcf4d5f002ccbfff1e62d7 addresses the exact diagnostics:
- AdaptiveReplayStaged: remove unused fallback tactics after successful rfl.
- ClippedDeficitPayment: isolate rational rounding casts, normalize square notation, increase only the theorem elaboration heartbeat budget.
- ConcreteAngularTable: explicit filter identity, modern ite lemmas, physical index syntax and real casts.
- LiteralLowArcTable: qualify probability, normalize reference variance sum and even absolute power, transport the three inequalities using exact division identities rather than nonlinear arithmetic across divisions.
- SlabQuadrature: specify volume via typed IntervalIntegrable.
- DirectedQuadratureSoundness: infer the restricted measure for the nonnegative AE premise.

No change to scalar evaluator, 305 cells, 155 interval witnesses, strict 9/500 acceptance threshold, or endpoint statement. No modification to main-tracked files (compare checked). No new mathematical assumptions. Exact repository build and audit are required; this is a repair candidate, not an assertion of the theorem. The standalone queue successfully imported Mathlib and checked signatures plus a generic staging identity (batch 5242303e-3764-4d25-9117-f2a727f2081d); the independent actual first-cell pilot and algebra jobs are submitted in batch 606f5dc0-5d22-4340-ad48-03b685c0ff46, not yet verified at writing.

Local board/checker CLI not available via connector; use equivalent claim and Research CI. Keep #314/#1 open. Next: inspect exact-head build and audit, particularly the first actual row and staged acceptance decisions and downstream source soundness.
