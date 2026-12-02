# Actual deterministic costs on the ten existing physical cells

This is an unverified source proof candidate porting #476 to the exact
#507/#511 ten-cell boundaries and 10^6 outward grid. It depends on
#518, which repairs the integer and exact-polar frontiers of #512.
It does not create another partition.

The deterministic denominator guard is analytic: for w=1 the rounded
upper ratio is <=1 and the angular factor is 1/16; for w>=2 the
rounded upper ratio is <=1/2, Z<=1/3 and the angular factor is <=4.
Hence all lower denominators are strictly positive without evaluating
the high powers in the guard. The common omitted-level majorant from
#476 pays the tail at any depth >=6. The variance and cubic aggregates
are the #507 formulas, the quartic aggregate is twice its C4, including
the tail pad. The final lemma explicitly identifies the literal #512
cubicBudget and quarticBudget at cutoff 1/4.

Remaining: compile and audit these files, verify the closed scalar
ledger (including list/sum aggregate normalization and the two-layer
reserve), discharge #511/#512 and #479 actual bridges, and close the
original numB coefficient goal. No claim that the proof is complete.
Local Lean/lake/gh unavailable, no successful Research verification
for this commit at submission.
