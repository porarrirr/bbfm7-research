# Shared-tilt central kernel replay

Issue #178. Lean and Mathlib are pinned to v4.36.0. The input column for
tilt `2471/4096` comes from the exploratory shared-tilt witness table. The
first proof uses rows `M = 256..270` and timelines starting at `a = 224..270`.
It verifies all 15 witnesses and all 33 prefixes per witness using the exact
window guard in `CentralSparseRows.checkTiltRange`.

`CentralSharedReplay.tilt2471_ok` uses five closed kernel decisions
(`224..239`, `240..247`, `248..255`, `256..263`, `264..270`) and
`checkTiltRange_of_ranges` to join them. Width 512 passes all the original
guard conditions. The unsharded width-5000 attempt exceeded its memory cap
at 91.23 s, and the unsharded width-512 attempt exceeded its cap at 94.58 s.

Serial verification of the sharded module on arm64 macOS:

| Check | Wall time | Maximum RSS |
| --- | ---: | ---: |
| `lean -j1 -M4608 -DwarningAsError=true -o … BBFM7CentralSharedTilt2471.lean` | 32.02 s | 4,816,175,104 bytes |
| `leanchecker Swarm.Contributions.BBFM7CentralSharedTilt2471` | 59.54 s | 3,589,193,728 bytes |

`#print axioms tilt2471_ok` reported only `propext`, `Classical.choice` and
`Quot.sound`. The known external exact scan is diagnostic input only.

## Bounded center calculation

`degree9_eq_center` proves once that the protected center sum stops at
scale eight for all coarse rows from 256 through 511. The bounded checker
uses this identity while retaining the original window guard, the same
carry recurrence and the remaining metadata. Its soundness theorem
`checkTiltRange_of_boundedRange` establishes the original checker Boolean.

The bounded checker accepted all of tilt `2471/4096` in one kernel decision
in 11.56 s (3,253,256,192 bytes maximum RSS). The committed first proof
retains its independently replayed five-shard form.

`tilt2544_ok` verifies all 1,056 guards for `M = 256..287` and
`a = 224..287` at width 528. Its sharded build took 28.72 s
(3,632,988,160 bytes maximum RSS). Independent `leanchecker` replay took
75.76 s (2,110,111,744 bytes maximum RSS). The theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

Two more columns were checked with the bounded checker and independently
replayed on the same toolchain.

| Tilt numerator | Coarse rows | Timeline starts | Guards | Build (max RSS) | Replay (max RSS) |
| ---: | --- | --- | ---: | --- | --- |
| 2618 | 256–307 | 224–307 | 1716 | 26.28 s (4,107,173,888 bytes) | 67.87 s (2,963,570,688 bytes) |
| 2694 | 256–329 | 224–329 | 2442 | 34.44 s (4,074,749,952 bytes) | 75.21 s (3,340,173,312 bytes) |

A resource pilot at the widest tilt, `4096/4096`, also accepted the
timeline starting at `a = 400` in `boundedRange` at width 4032. It
covered the 33 prefixes along that timeline and took 6.48 s
(5,051,564,032 bytes maximum RSS).

The adjacent-range join theorem was used for the next two columns.

| Tilt numerator | Coarse rows | Timeline starts | Guards | Build (max RSS) | Replay (max RSS) |
| ---: | --- | --- | ---: | --- | --- |
| 2772 | 256–354 | 224–354 | 3267 | 68.87 s (3,194,781,696 bytes) | 87.16 s (4,241,522,688 bytes) |
| 2850 | 256–383 | 224–383 | 4224 | 79.56 s (4,153,737,216 bytes) | 95.31 s (4,079,239,168 bytes) |

The first all-row geometry run used 16 rows per decision and hit the
repository memory cap after 305.78 s, with peak RSS of 7,552,040,960 bytes.
The revised geometry proof uses four rows per decision and proves the
center equality symbolically with `degree9_eq_center`.

## Coarse-row schedule and source transport

The initial geometry declaration also attempted a monolithic sum of all
column lengths. Isolating the sum reproduced the kernel memory failure.
After setting the sum aside, checking four rows through whole-column
lookups still hit the cap (80.86 s and 6,913,654,784 bytes peak RSS).

The verified geometry reads each witness through its indexed column.
`lookupWitnessChunks_eq` checks chunk lengths and proves that this read
returns the same witness as the replay array. The schedule then proves
that each transposed row is the original row of replay witnesses.
The four blocks cover `M = 256..511` without gaps. The exact row checks
include all scalar tests, overlaps and both endpoints.

`sharedRowCheck` and `actual_numB_central_lc_of_sharedColumns` pass
serial Lean and independent kernel replay with only the standard
axioms. The latter reaches the literal `numB` inequality for
`m ≥ 512` and complete reference depth, conditional on the concrete
column decisions.

## Additional accepted columns

| Tilt numerator | Coarse rows | Timeline starts | Guards | Build (max RSS) | Replay (max RSS) |
| ---: | --- | --- | ---: | --- | --- |
| 2928 | 256–415 | 224–415 | 5280 | 80.13 s (4,269,228,032 bytes) | 117.28 s (3,485,319,168 bytes) |
| 3005 | 256–450 | 224–450 | 6435 | 108.21 s (4,325,851,136 bytes) | 129.66 s (4,669,030,400 bytes) |
| 3080 | 256–491 | 224–491 | 7788 | 149.25 s (5,579,194,368 bytes) | 152.07 s (5,557,501,952 bytes) |
| 4096 | 256–511 | 224–511 | 8448 | 349.98 s (5,687,607,296 bytes) | 339.79 s (6,107,758,592 bytes) |

## Checked lookup in guard replay

The first replay of tilt `3153/4096` reached the memory cap on starts
`470..479` and `480..491`. The revised replay uses the geometry's
checked witness lookup and proves `ws.size = top - 255` once for the
column. The soundness theorem `checkTiltRange_of_boundedRangeUsing`
recovers the complete original checker, including that size condition.
The late shards also use a smaller guard budget. The rerun accepted all
8,448 guards for `M = 256..511` and `a = 224..511`.

## Complete central-band replay

All 27 shared-tilt columns now have closed `checkTiltRange` theorems.
For each column, the theorem covers its full range of starting rows
`224..top`, with witnesses on coarse rows `256..top`. The schedule has
5,599 witnesses and 33 prefix guards per witness, totaling 184,767 exact
guards. Each column was built with ordinary `decide +kernel` and
independently replayed in a serial `leanchecker` process.

`BBFM7CentralSharedFullReplay` supplies the fully verified schedule to
the original source transport. `sharedColumnsAccepted` covers each
witness produced by the transposed schedule. `actual_central_band`
proves the strict coefficient inequality and the stronger relative gap
for `m ≥ 512`, `q ≤ 2` and complete reference depth on the original
central band. `actual_numB_central_lc` specializes it to literal
`numB (2*m)`. Both the build and independent kernel replay of the
assembled module passed, with only `propext`, `Classical.choice`
and `Quot.sound` in the axiom audit.

Source scope check:

```sh
python3 scripts/check_research.py --base origin/main --source-only
```

The serial validation also runs `leanchecker` on each replay module
and the final `Swarm.Contributions.BBFM7CentralSharedFullReplay` module.
