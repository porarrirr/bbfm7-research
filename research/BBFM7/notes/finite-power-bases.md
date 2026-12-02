# Finite quantitative bases for the residual-only induction

Kernel-verified Lean module. Root #1, task #31, dependency of the conditional reduction in PR #30.

The recursive checker pcCheck tests the exact signed-integer inequality (b-a)(c-b) <= p(b^2-ac). The two padding zeros include the index-zero and last-supported-coefficient inequalities. The proof of listPoly_pc handles the rest of the zero tail. Each concrete source list is linked to numB by the existing packed certificate; each residual list is linked to residual by the existing exact division certificate. For n=98 the source list already has centralBase098_source, and the new residual list r098 is certified by residual_eq_of_check.

The verified theorems:
- sourcePC_even_le98: even n=6..98, p=n-1.
- residualPC_even_le98: even n=12..98, p=n-2.
- pairPC_bases: exactly the finite simultaneous premise of ResidualBridge.conditional_full_conjecture.
- smallLC: the other finite premise, 6<=n<12.

An independent exact BigInt recurrence evaluation checked 12183 source triples and 12076 residual triples over these ranges, including the zero-padded edges; all passed. The computed source list for 98 matched centralBase098 (547 entries), and its exact divided residual list matched r098 (546 entries).

Evidence: Swarm/Contributions/BBFM7FinitePower.lean, originally committed as b059a752a0a8984826bc152ba4694d63281a6b0e and repaired through 2b701e19789fe17c8a8f1769a57008eafb7e30ef. On this branch `python3 scripts/check_research.py --base origin/main` completed successfully (3243 jobs), replayed the contribution modules with the kernel checker, and reported `BBFM7: open` because this finite-base result is not a terminal proof. If this and PR #30 pass, the remaining sufficient condition is ResidualStep (geometric residual power defect and mixed power defect for all m>=49 under the inductive hypotheses).
