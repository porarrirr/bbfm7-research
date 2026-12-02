# BBFM7 large-tilt kernel replay repair (2026-12-01)

Refs #1, #228, #442, #507, #508, #511, #512. Claim 7312552162. Exact parent 59265e76e9d7875cb567167abebaea8e75f4cd96; main at inspection 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

The exact head #512 failed Research run 46640379514: ExactPolarFactors lines 120, 166, 198 and interpreter memory exceptions in both ExactIntegerReplay and SourceCountCore. #508 exact head a980447b592bcb231278303d9065d8d6a5008c25 passed run 46638398501. No new mathematical cell partition, moment assumption or scalar guard is introduced.

* Split unchanged integer definitions and ten cell proofs into separate modules. Each of the 60 RowOK propositions and 130 endpoint propositions has its own ordinary kernel decision; no monolithic norm_num/min_def expansion and no native_decide. The original row_guards, points_checked, checked statements and downstream physical_count interface are retained. Independently recomputed exact integer arithmetic from the literal Lean rows using BigInt: 240 cross-product guards, 130 endpoints including 82 eligible; all passed. Largest eligible total numerator 75 bits. These computations only diagnose the existing constants, not prove them in Lean.
* Split real Bellman count core at theorem boundaries; replace the multi-hypothesis nonlinear eliminations in score_append_bound, score_bound, tail_payment by direct inequalities and a coefficient comparison. In particular the tail coefficient is 80/10^12+3/10^24 < 1/10^9. All source definitions and public theorem statements unchanged.
* Repair derivative normalization by exposing the pointwise power of id; remove reported unused tactic/binder. This is a candidate fix, not a claim that actual_large_shift_low_phase builds yet.

No local Lean/Lake/elan/gh available; direct git DNS failed. No local check_research.py or kernel replay. Exact-head Research CI required. Remaining: verify all modules, actual_large_shift_moments/actual_large_shift_low_phase, same-cell deterministic transports and scalar guard, repair #479 integral and prove literal source LC. Keep #228/#442/#1 open. No protected or existing main modules changed.

## Follow-up to exact-head Research run 46656199866

The split data-only modules still hit interpreter memory_exception with full import Mathlib. Independent #518 run 46656480002 built BBFM7BellmanExactIntegerReplay after narrowing imports; adopt exactly its Nat/List/Tactic and Real/Rat/Tactic imports here. Replace the failing dependent convert for the cubic derivative by hasDerivAt_pow 3 s, an explicit function equality, and HasDerivAt.congr_deriv (checked in pinned Mathlib). Also remove the now-reported sequence focus warning. All statements and constants are retained. No kernel verification claimed before the follow-up run.
