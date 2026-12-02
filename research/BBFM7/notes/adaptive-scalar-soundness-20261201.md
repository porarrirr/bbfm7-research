# Same-cell scalar certificate: original ten #507 cells

Refs #1 #228 #442 #507 #508 #511 #512 #514 #519 #521. Claim 7312744990.
This branch isolates scalar proof checking from the failed moment/phase and
integral dependencies. The sole imported data module is the byte-identical
#514 integer data with the exact #507 left/right/witness/baseNum. No change
to the physical cells. #508 exact head is Research-verified.

The original six stride row caps, grid 10^6, Taylor-6 exp upper bound,
22/7 Gaussian base bound, and closed #479 moments are retained. For the
reserve replace the original three-layer term by the verified #508
coefficient: R/N >= (191/192)*rlo(1)+(11/3)*(1-2/2048)*rlo(4).
The high rate still uses (9/10)*(rlo(1)-2/n), where n=max(49,2048*lo).
Q4 is rounded upward from 2*(sum fourthRow + 10^-12), hence also pays
the omitted quartic tail. J is rounded upward from sum cubicRow + 10^-12.
The low cutoff s0 and variance floor v0 are rounded downward, and q,c2,c4,c6
upward. All scalar guards are denominator-positive closed rational
propositions, not assumptions. The table uses #479's 1/50000 high payment
and closedTail, rather than #507's looser 1/1000 and larger tail bracket.

Independent BigInt exact rational replay: all ten margins exceed 1/5;
min approximately 0.2030605538344 at cell 7. Each source row equality
is checked independently in Lean candidate modules; closed rational
physical and integral witnesses are checked one field at a time.
No native proof shortcuts. No local lean/lake/gh, direct git DNS failed.
Mandatory local checker and axiom audit not run. Exact-head Research
verification is required; external arithmetic does not prove the target.

## Analytic connection

AdaptiveScalar.cell_margin targets the exact #479 lowBudget with >1/5 reserve, using Real.sum_le_exp_of_nonneg at 7 and Real.pi_lt_d4 (both checked in the pinned Mathlib source). AdaptiveScalar.normalized_phase_and_scalar transports all four normalized coefficients, cutoff, variance upper and high rate simultaneously. Its only remaining inputs are continuous actual source bounds on V, C, Q, R, and root, as targeted by #521/#524/#525; it takes no assumed scalar guard. The exact rate lower bound is the two-layer #508 reserve. Real caps are compared with the original rational row expressions by kernel candidate checks. The duplicate closedTail/closedEven/lowBudget/lowComparison formulas are isolated from the failed #479 build and are definitionally the same; an importing adapter can use change/rfl. This is a partial source-proof dependency, not the complete source coefficient theorem. Local verifier unavailable; no kernel pass claimed.

## Import-footprint correction

#514 run 46656199866 showed that even its data-only modules importing all of Mathlib exceed the interpreter memory budget. #518 run 46656480002 built its narrowed integer module. Apply the same narrow Nat/List/Tactic imports, and add only Real.Basic, Rat.Floor, Rat.Cast.Order for the scalar data and Pi.Bounds/Complex.Exponential for analytic soundness. The integer data definitions remain identical to #514's follow-up. No changes to the table or the source obligations.
