# Central rolling replay: SparseCarry initial state frontier

Refs #1, #178, #367, #486, #530, #531. Claim 7313829127.

## Reproduced CI evidence

- #530 exact head `5ff889136f040d08a06a78c29d8d90d81e0c1f81`: [Research 46658890950](https://github.com/porarrirr/bbfm7-research/actions/runs/46658890950/job/142682710883).
- #531 exact head `21e39b2116c25f568254c2a65e8a770fbd74426c`: [Research 46658989977](https://github.com/porarrirr/bbfm7-research/actions/runs/46658989977/job/142683064175).
- Both passed source scope checks and built CommonScaleCarry (3389/3433). Both stopped at SparseCarry (3391/3433), with the same four diagnostics: unused coeff_C simp arguments at lines 111, 112, 122; at line 123 exact_mod_cast establishes a bound by zero but the target still contains the real polynomial unit's successor coefficient. No rolling group decision ran in either build.
- The CI logs also show CentralConcreteAssembly, CentralReferenceConverse, CentralConcreteRows and CentralConcreteBand building successfully. These establish the conditional reference-to-band transfer, not finite acceptance.

## Repair candidate

Commit `1ba094c799ac4aae89267d8526bcf58548cb1062` derives the unit polynomial coefficient at k+1 explicitly from the constant embedding C(1)=1 via map_one and coeff_C, then rewrites the target before exact_mod_cast. Remove the three unused simp arguments. No change to arithmetic, witness records, group checker, schedule, theorem statements, or protected source. The file is newly added relative to #367; the #530/#531 branches themselves are not modified.

Retain all 1270 actual groupCheck decisions, their exact schedule equality and the final original numB endpoint. Group acceptance checks the actual directed coefficient and signed envelope inequalities; a count, checksum or list of task identifiers cannot substitute for this.

## Verification boundary

Lean, Lake and gh are not available in the session; direct git access failed with DNS resolution error. Mandatory local check_research.py and leanchecker could not run. The patch is an uncompiled repair candidate, not a verified initial_rep theorem or full replay.

Next exact-head Research must build SparseCarry, its soundness dependents and CentralRollingClosure, all 32 block modules (1270 group checks), CentralRollingKernelAll (schedule_eq, rollingFull_true, fullReplay_true and actual_numB_central_lc), then independently recheck kernel proof objects and audit axioms. Do not close #178 or #1 or merge this draft on the basis of structural diagnostics. If resource failure occurs, record the exact declaration and split/reuse kernel-checked prefix states rather than weaken acceptance.
