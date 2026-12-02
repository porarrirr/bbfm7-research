# Central rolling replay: first failing module repair

Refs #1, #178, #367, #486; claim 7312943700.
Replacement branch of #486 pinned head a5d075396bc4129561afd95a681fe1204b990d68,
PR base #367 pinned head 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287
(Research 46607230480 success). Main was 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
All files are additions relative to #367; no protected files modified.

## Reproducible failure and repair

Research run 46625888247, job 142567374241, failed in
BBFM7CommonScaleCarry.lean at 109:33 with
`(C 2 = 2 ∨ z = 0) ∨ 1 + z = 0` and at 130:26 with
the unnecessary sequencing warning promoted to an error.
Commit 1481834a85196acc37aab517b3f344782eb095b5 explicitly proves
the polynomial numeral equality from map_add at 1 and 1, and replaces
the unnecessary sequencing combinator with sequential tactics.
No bounds, guards, or source recurrence changed.

Commit 4d73942ae7a087cc933af2356f33f0d2507688f9 exposes
`CentralRollingKernel.actual_numB_central_lc`, with the exact original
numB central-band hypotheses of the verified #367
`actual_numB_central_lc_concrete` except the Boolean acceptance premise,
discharged by the existing candidate `fullReplay_true`.
This includes an explicit axiom print for the original numerator endpoint.

## Independent structural audit (not mathematical acceptance)

Read all 16 literal witness files and all 32 group block files at
4d73942ae7a087cc933af2356f33f0d2507688f9 through the GitHub connector.
Witnesses: 256 rows, 6469 entries, 33 modes each, 213477 total modes,
1270 distinct tilt numerators. Schedule: 1270 unique increasing tilt
groups, 6469 task pairs, each group with its explicit closed kernel
decision candidate. Every block's group list agrees with its definitions;
tasks are strictly ordered inside groups. Blocks 00–15 have 640 groups
and 1842 tasks; blocks 16–31 have 630 groups and 4627 tasks.
A non-cryptographic 64-bit sum/xor checksum of (n,M,j) matches between
literal witness files and the group schedule:
sum 12937610332532935086, xor 900238216473556674.
For reproduction, hash x=(n<<24)+(M<<8)+j by
x=((x xor (x>>30))*0xbf58476d1ce4e5b9) mod 2^64,
x=((x xor (x>>27))*0x94d049bb133111eb) mod 2^64,
h=x xor (x>>31); aggregate sum mod 2^64 and xor.
This is only structural evidence, not a proof of schedule_eq, group
acceptance, or any coefficient bound. No guard was evaluated in this audit.

## Verification boundary

Lean, Lake, Elan and gh are absent in the local environment;
git ls-remote fails with "Could not resolve host: github.com".
The mandatory local check_research.py cannot be run there.
The previous CI stopped before downstream replay. This repair is uncompiled
until exact-head Research CI succeeds; further elaboration, kernel
resource failures, or actual failed guards may remain. No claim that
fullReplay_true or the unconditional central theorem is kernel verified.
Require exact-head verification of all 1270 group decisions, schedule_eq,
fullReplay_true, the actual numB endpoint, and axiom audit; keep #178/#1 open.
