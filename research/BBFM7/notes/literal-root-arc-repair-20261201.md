# BBFM7 literal root arc CI repair (2026-12-01)

Refs #1, #228, #442, #479, #508, #512, #514. Claim 7312627538. Exact parent 8ff59dc084f90df46832e64d66c41218542b7e00; main at inspection 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

Research run 46624503893, job 142562561189, failed first in BBFM7LiteralRootArc.lean. Preserve the literal finite root MGF and all theorem types, including source_middle and source_high. Repair the complex cast of one and the child squared tilt (normalize the child's norm bound before using it), real one multiplication, redundant post-field_simp tactic, exponent multiplication order, nonnegative geometric prefactor, and final exponent identities. The printed root MGF theorem already had only standard axioms at that failed head, but the source_middle/source_high dependencies were not clean. No additional mathematical estimates or premises introduced.

This branch is independent of the separate #514 replay repair so CI can expose the next actual Fourier integral frontier without being blocked by the unrelated Bellman integer memory failures. The remaining LiteralPolarTail and LiteralPolarIntegral modules are inherited unchanged from #479 and not yet known to build. Local Lean/Lake/elan/gh unavailable, direct Git DNS failed, no local verification or axiom audit. Exact-head CI and review required. No completed actual source LC or issue closure claimed.

## Exact-head follow-up

Run 46656486028 (job 142674243226) built BBFM7LiteralRootArc and then failed in BBFM7LiteralPolarTail. The second repair aligns exp_nat_mul's multiplication order in the high arc and square_decay, preserves the exact power of 3/8 rather than normalizing only one side, names the high-arc exponent using N, supplies volume and a typed continuous integrand, and removes the no-progress dsimp. The existing high/middle arc statements and 1/50000 payment are unchanged. Pending exact-head Research. Local verifier still unavailable.
