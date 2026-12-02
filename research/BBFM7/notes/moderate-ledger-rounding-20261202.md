# Directed square-root enclosure and existing cell replay

Refs #1, #446, #454, #541, #550, #556. Board claim 7315758478.
Main rechecked at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Stacked on the additive corrected suffix branch #556, head 59d9e63155c85d47106ed159d9c4d67d2596a94b. No existing modules on that base are edited. The nine #541 modules are copied from exact head 9b521819b86ef04c5d3346d2a3222748e6f9c8f0; the scalar ledger and all four Band modules are byte-identical. The only changes in those copies are the observed accept_spec dependent equality (rfl) and two unnecessary-sequence-focus linter failures in the moment recurrences. Do not integrate both overlapping #541 copies.

New directed arithmetic proof: put G=10^20, N=x.num.toNat*G*G, D=x.den>0, s=Nat.sqrt(N/D). For x>=0, Nat.sqrt_le' gives s^2 <= N/D and Nat.lt_succ_sqrt' gives N/D < (s+1)^2. Natural division equivalences give s^2*D <= N < (s+1)^2*D. Since num is nonnegative and casts agree, positive cross multiplication gives (s/G)^2 <= x < ((s+1)/G)^2. Taking nonnegative square roots shows sl(x)<=sqrt(x)<su(x), using the original sl/su definitions without an extra rounding pad. Also sl(M)>0 for every positive integer M from sqrt(M)>=1 and 1/G<1. These are the rounding primitives used in the existing tailPayment and momentAt.

Prior #541 CI run 46660349803 built all four bands and printed standard axioms for the cover/acceptance list; it failed in accept_spec and the moment recurrence linter. This replacement has NOT yet passed Research CI. The independent Lean queue verified the four #556 integer inequalities but has no Mathlib and uses 4.36.0, not the repository 4.34.0-rc2. Local Lean/Lake/gh absent and direct git DNS failed; mandatory local checker not run.

The proof of row tailPayment and complete momentAt/momentBudget, Gaussian rounding and signed integral remain open. No scalar decision values changed, no independent actual law or terminal LC theorem claimed. Keep #454/#446/#1 open.
