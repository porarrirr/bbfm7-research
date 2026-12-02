# Repair frontier of the literal large-shift proof (2026-12-01)

Refs #1 #228 #442 #507 #508 #511 #512. This is a repair of the unmerged
#512 candidate, not a proof of the large-shift LC inequality. No change to
the fixed target or physical cells and no new hypothesis.

## Evidence and exact repair
* #508 head a980447b592bcb231278303d9065d8d6a5008c25, Research run
  46638398501, passed. Its root-plus-child damping code is untouched.
* #507 head 182ce886ae77541ef3570e4ca07a0b9676d48150, run 46638556973,
  failed with interpreter memory_exception (exit 134).
* #511 head b54e2fd39ad1387ee9693e4c329032ea21c88715, run 46639613349,
  failed in ExactIntegerReplay and SourceCountCore.
* #512 head 59265e76e9d7875cb567167abebaea8e75f4cd96, run 46640379514,
  additionally failed in ExactPolarFactors: unused tactic at line 120,
  two id / pointwise-power goals at 166–167, unused ha at 198.

The integer replay now independently states the normal forms for each of
240 directed row guards, and each of the 130 endpoint occurrences (82
eligible, 48 below the physical minimum). The normal forms were computed
by exact BigInt arithmetic from the original 10 cells and original
witnesses; all 240/82 comparisons passed. Each normal form is checked by
Lean definitional equality with the original expression (change), and
each literal comparison by ordinary kernel decide. No native_decide,
external acceptance or new axiom; no change to the RowOK, totalNum,
points_checked, or checked propositions. Largest eligible LHS was 75 bits.
The purpose of the individual proofs is to avoid a large norm_num tree
with branching min_def, not to change the envelope.

For the real count core, replace the global nonlinear search by
monotone multiplication and additive transitivity. In particular, with
the original hypotheses the cross payment is at most 80 T^2 / 10^12
and the tail score is at most 3 T^2 / 10^24. Their sum is at most
T^2 / 10^9 by a single rational coefficient comparison. This retains
the original conclusion of tail_payment. The source of the real-core
memory exception has no line diagnostic, so the change is a candidate
repair, not a confirmed diagnosis.

For the cubic derivative, the pointwise power of the identity function
is simplified to the scalar power before ring normalization; the
derivative coefficient is likewise simplified. The real-part derivative
uses explicit simp normalization and the unused square-order hypothesis
is renamed, without changing the theorem type.

## Verification and next obligation
Local Lean/Lake/elan/gh are absent and git ls-remote fails with DNS.
Mandatory local check_research.py and kernel/axiom audit could not run.
Use the Research verification of the new exact head; check all three
modules before claiming even actual_large_shift_moments or
actual_large_shift_low_phase. The main branch at inspection was
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. All patched files are additions
relative to main; no protected sources are changed. The first PR base was the unmerged #512 branch. Research run 46656424414
failed the source-scope check because the checker prohibits modifying modules
relative to the PR base. PR #517 was retargeted to main; every contribution
is an addition relative to main, and the branch still derives from pinned #512.

Remaining after this repair candidate: deterministic same-cell variance,
cubic, quartic and reserve transport; rational-to-real scalar soundness
and accepted positive margin; #479 middle/high signed Fourier integral
and original coefficient endpoint. No issue closure or verified
unconditional LC claim is warranted.
