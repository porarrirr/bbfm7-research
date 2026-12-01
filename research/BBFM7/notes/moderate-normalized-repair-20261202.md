# Repair normalized moderate suffix exact CI frontier

Refs #1, #446, #454, #550, #541. Board claim 7315758478.
Base: audited #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
Main rechecked at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. This is an additive replacement of #550 relative to #410; do not integrate both versions.

## Evidence and delta

Exact #550 head 34004283bdb7e24116cc812065022cc876919db3, Research run 46665279562, job 142705413267, failed at lines 226 (large rational power), 318 (reflexive inequality), 347/350 (deprecated if rewrites). The marginal cap, normalized root, lower/upper row and unrounded cell cap printed the three standard axioms, but the high suffix still printed sorryAx from an elaboration failure.

* Use the exact natural inequality 8^512 * 10^25 <= 9^512, proved by kernel decision, then transfer to real cross multiplication; no huge rational norm_num exponent.
* Use le_of_eq and ring for the exact half-decay relation, instead of leaving a reflexive inequality after ring_nf.
* Replace the two deprecated ite lemmas.

Independent Lean 4.36.0 queue batch 1de4bcce-2f10-4a9f-a0d5-400f71ab3654 completed successfully: 8^32*40 <= 9^32, 10^25 <= 40^16, 8^512*10^25 <= 9^512, and 3072*10^20 <= 10^25 all print no axioms. Repository is Lean 4.34.0-rc2; queue has no Mathlib (batch 7278091c-3e8d-4a72-aec3-e11fb2916ece failed at import), so the actual source module needs exact-head Research CI. Local lean/lake/gh unavailable; direct git DNS failed; local check_research.py not run. No claim of complete source verification.

The mathematical same-law bound remains E[(p_i L_i)^2] <= (3/2) p_i m/2^i, derived on CapOK. For omitted i=9+j, w_i*t_i <= 512/10^25*4^-j and hence normalized L2 <= 10^-10*2^-j. Literal joint Minkowski gives <= 2*10^-10 < 10^-9, with L1 bounded by L2. No independent actual lags, no new cells.

Still open: directed cell rounding and total momentBudget soundness, full signed Fourier integral, detilt and moderateShift seam. Keep #454/#446/#1 open.
