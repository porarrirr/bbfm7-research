# Full shared-prefix replay closure attempt

Refs #1, #178, #345, #362, #367, #375, #376, #470, #477.
Claim 7307956996. Base #367 pinned head 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287
(Research 46607230480 success). Byte-identical audited #375 packed
primitives and #296 shift-stream. The #470 source candidates are included
with repairs for the observed first-module errors in Research 46622759816.
No existing base files or protected files are modified.

## Exact mathematical/computational closure

For fixed tilt n/4096 and starting row a, the protected prefix at every
later M is obtained by multiplying the preceding prefix by the normalized
literal jump at M-1. Hence a directed lower state and its outward mass
can be propagated forward once and used by all target witnesses with
that starting row and tilt. The timeline invariant is proved on the
actual polynomial and the actual normalized mask, not on a supplied
array. At each target we use the signed global deficit guard, including
both exterior indices. Every actual witness is mapped to all 33
starting prefixes; schedule equality and target filtering certify
coverage, and every guard includes the actual degree equality.

The new reference_of_henv theorem is the reverse of the verified
referenceCheck_sound: the real envelope implies the exact homogeneous
integer cross-product by multiplying through by the positive
4096^D * 2^60. Positive mass and the actual source coefficient identity
are proved, so the exact reference Boolean can be proved without running
its slow exact checker. Consequently rollingFull_true -> fullReplay_true
-> actual_central_band has no acceptance premise in the final statement.
This is an attempted full finite closure, not a smaller conditional lemma.

## Executed exact diagnostic

Parsed the actual pinned 16 witness modules, 6469 witnesses and 1270
distinct numerators. Old per-target prefix propagation performs
6,827,143 individual sparse Bernoulli factor applications; shared
timelines need 3,028,683 (55.64% less). This count excludes the shared
source row generation and final guard. It is not a runtime measurement.

Independently executed exact BigInt arithmetic for the entire n=4096
group: 256 literal witnesses, 8448 actual signed guards, zero failures.
The sparse source recurrence and shared timelines were computed at
S=2^64 and radix=2^161; 27,394 total sparse factor applications including
source generation. Max outward upper mass=1545943046892280253703,
max deficit=38835356 in units 2^-64, all checked guard and carry caps
passed. This group is represented by tilt4096_accepted. Other groups
are not independently executed in this session.

## Reproduction of schedule counts

```python
from pathlib import Path
from collections import defaultdict
import re
groups=defaultdict(list)
for start in range(256,512,16):
    s=Path(f"Swarm/Contributions/BBFM7CentralWitness{start}.lean").read_text()
    for row in re.finditer(r"def row(\d+) : List Witness := \[([\s\S]*?)\n\]",s):
        M=int(row[1])
        for j,w in enumerate(re.finditer(r"⟨([\d, ]+),\s*\[([\d, ]+)\]⟩",row[2])):
            n=int(w[1].split(",")[0])
            groups[n].append((M,j))
def val(m):
    return (m & -m).bit_length()
old=new=0
for n,ts in groups.items():
    steps=set()
    for M,j in ts:
        for a in range(M-32,M+1):
            for m in range(a,M):
                old+=val(m+1)
                steps.add((a,m))
    new+=sum(val(m+1) for a,m in steps)
assert sum(map(len,groups.values()))==6469
assert len(groups)==1270
assert (old,new)==(6827143,3028683)
print(old,new)
```

## Verification boundary

32 block modules contain 1270 closed ordinary-kernel decision candidates.
The complete endpoint is present in BBFM7CentralRollingKernelAll.
The previous #376 attempt failed before expensive replay because of
dependency errors; #470 failed while compiling CommonScaleCarry.
The observed first-module failures have been addressed in the new
branch, but subsequent elaboration or resource failures may remain.
Local Lean/Lake/Elan/gh unavailable; direct GitHub DNS blocked.
The mandatory local check_research.py, actual kernel computation and
axiom audit could not be run. No assertion that the new declarations
have compiled or that fullReplay_true is verified. Require exact-head
Research CI and review; do not merge on external computation alone.
The other slope regions and the terminal conjecture remain open.
