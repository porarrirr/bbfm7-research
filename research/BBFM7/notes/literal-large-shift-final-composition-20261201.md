# Literal large-shift final composition candidate

Refs #1, #228, #442, #507, #508, #511, #512, #516, #518, #519, #524, #529.
Claim 7313035148. Exact base #524 cdb77d61046189c2d8bc6a990de67c38df45c748. Ported the three scalar modules of
#529 bd947b2a4042196d594fb1071961cbb55562303f and the four literal integral modules of #519
ceaa16b927a6b287186a5c22f3c1aab5ed6ae494 without altering their theorem statements.

New source compatibility: split the same ten cells into ten modules.
Stage each actual #524 rlo/rhi/Jhi/Qhi value (25 individual rows per cell)
then check the actual aggregates against the #529 data and literal #507
left/right/witness. The directed root and two-layer reserve also checked
on this same index. Independent Python Fraction arithmetic evaluated
all 250 row values and all ten aggregates; no new physical partition.
The conservative scalar #529 threshold is unchanged.

New literal terminal declaration
Swarm.BBFM7.LiteralLargeShiftLC.actual_large_shift_lc
quantifies exactly m>=2048, 0<z<=1/3, 49<=m*z, 1<=k,
(k:Real)=OuterEndpoints.largeShift m z, and concludes the literal
numB (2*m) coefficient inequality. It uses #512's actual cell, transports
the #524 actual deterministic bounds and #508 actual two-layer reserve,
normalizes via #529, then applies the #519 actual source integral.
No new acceptance premise, moment premise, variance premise, supplied
Fourier sign, or separate cell index is introduced.

The terminal declaration is a proof candidate, NOT a verified proof.
The upstream #524/#518 moment and deterministic modules, #529 scalar
modules, and #519 integral modules are themselves pending or failed
Research. Local lean/lake/gh absent; git DNS failed; mandatory local
checker and axiom audit cannot run here. Require exact-head Research
and review; keep #228/#442/#1 open. All files are additions relative
to main. The earlier independent scalar sharding attempt was superseded
by concurrent #529 for this endpoint; it is not part of this stack.

Follow-up: exact Python Fraction assertions matched the #529 scalar fields vl/vu/j3/q4/root and checked r <= 2*two-layer lower reserve on all ten cells (60 comparisons). #518 run 46656480002 job 142674224476 built the formerly memory-failing ExactIntegerReplay in 9.2s and printed only standard axioms, then failed CountCore, Breakpoints and ExactPolarFactors. Port the byte-identical #536 fixes of those three unmerged modules and LiteralPolarTail from head 939f73f12160ef5ffc051a38b528c24c085eb0fe; those repairs are not yet audited. #536 is a concurrent terminal alternative using #527; this branch uses the stronger #529 scalar and independent staged source row matches. Keep both claims distinct, no double-counting.

New #524 exact run 46657440312 / job 142677587268 exposed additional AdaptiveDeterministicCell diagnostics: cast floor normalization timeout; cast of cellHi <= 1/3; redundant Rat.cast_min/max rewrites after push_cast; unused cubic_part parameter; missing explicit real cast in quartic change. This commit uses an abstract rational-to-real comparison lemma, explicit casted expressions, a separate real cellHi lemma, and removes the redundant rewrites. Applies the real cellHi lemma in deterministic source too. The mathematical definitions and theorem types are unchanged. These fixes are uncompiled candidates, not successful CI.
