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
