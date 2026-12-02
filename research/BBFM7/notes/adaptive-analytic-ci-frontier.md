# Adaptive small-tilt CI frontier repair

Refs #314, #526, #520, #522, #523, #515, #509. Claim 7313784349.

Base: exact #526 head `3b253a91df0e489d8c10d40ee4f629a85008da63`. Main checked at `076a1cd75734ec8b7b2f9411fd373035d2ce6d27`. The exact #526 run 46658182443 / job 142680221406 failed (clipped-law unused binder, adaptive existential cover recursion, literal row casts, actual Gaussian algebra and quadrature casts/measure inference); independent #523 run 46657212098 / job 142676780519 exposes the downstream rounded-power and deficit arithmetic frontier. #520 and corrected #522 were still running at the time of comparison; no measured replay speed claim.

This candidate keeps the exact 305 cells, original scalar evaluator, directed rounding, 9/500 threshold, actual law and coefficient theorem statements, including the already verified #410/#494 branches. The finite cover now checks a proposed deterministic index (length of the edge prefix minus one), so the kernel need not enumerate all possible witnesses. The proof still checks the bound and both containment inequalities for every original elementary interval; no external acceptance bit is used.

Proof-body changes only: explicit nonnegative exp-bound numerator, probability definitional changes, typed rational-to-real casts, explicit maximum and rounding comparisons, Gaussian exponent identity using the actual variance, explicit measure for adjacent interval integration, nonnegative integrand applications, clipped law unused binder and rounded-power zero equation. The deficit proof has a bounded heartbeat increase to expose its remaining goals.

Local lean, lake and gh are unavailable; direct git DNS failed. Consequently this is **not verified**. Research CI on the exact new head must build, replay and audit the adaptive aggregate, actual integrals, `hlow_margin_small_tilt`, `actual_small_tilt_log_concavity`, and `actual_shift4_small_tilt_lc`. No theorem is credited on this branch before that. Do not close #314 or #1. No changes to files on main, protected sources, toolchain, dependency lock, or verification code.
