# BBFM7: SparseCarry CI frontier, 2026-12-01

Refs #1, #178, #367, #486, #530, #531. Claim 7313819610.

Main at comparison: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Pinned prior successful assembly base: 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287 (#367, Research 46607230480).
Independent branch starting from #530 head 5ff889136f040d08a06a78c29d8d90d81e0c1f81.

## Exact observed CI frontier

Both Research runs 46658890950 (job 142682710883) and 46658989977 (job 142683064175) passed scope/source checks and built BBFM7CommonScaleCarry. Both failed in BBFM7SparseCarry at lines 111, 112 and 122 (unused simp argument coeff_C) and line 123 (mod_cast produces digit 161 S (k+1) <= 0, while the target is a real coefficient of the polynomial unit multiplied by S). No replay resource failure has yet been observed on these heads. CentralReferenceConverse and CentralConcreteBand also built, with the ordinary axiom sets reported by CI.

## Repair candidate

Commit 94b8099c8c6eaee1fa4d96add7b61039027b6ae0 changes only BBFM7SparseCarry.lean relative to #530. Remove the redundant simp arguments in the two decode hypotheses. In the successor case of initial_rep, separate the coefficient simplification from the cast: use the ring homomorphism identity C(1)=1 and simp to derive that the coefficient at k+1 is zero, then use the original integer bound after rewriting the real RHS to zero. This does not change the state, recurrence, guard, or acceptance proposition.

All 32 group modules, 1270 group decision candidates, schedule_eq, rollingFull_true, fullReplay_true and actual_numB_central_lc are unchanged byte-for-byte relative to #530. Counts are descriptions of inherited data, not newly evaluated acceptance evidence. No new mathematical replay has run in this session.

## Verification boundary and next step

Local lean/lake/elan/gh commands are unavailable; git ls-remote failed with "Could not resolve host: github.com". The required local check_research.py cannot be run here. Connector-equivalent claim and commit used; exact-head Research CI must check the new candidate. The compare against main and #367 before this note showed added files only, no source edits relative to either base. No sorry, native_decide, or new axiom introduced by this repair. Existing Lean files on main and the verified PR base are unchanged.

Next command on a checked-out branch with the toolchain:
```sh
python3 scripts/check_research.py --base origin/main
```
Inspect the first actual downstream error, then require all 1270 mathematical guard decisions, exact schedule equality, the full replay and literal endpoint, kernel replay and axiom audit. Keep #178 and #1 open. Not a verified completion.
