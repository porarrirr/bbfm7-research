# Adaptive central-prefix cutoff: omit 79,550 actual envelope obligations

Refs #1, #178, #345, #362, #367, #470. Claim 7307733732. Stacked on
#367 exact head 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287. No existing
source or protected files changed.

## Mathematical mechanism

For the actual path law, let M be the coarse row and a its remaining
prefix. For arbitrary natural c, a < M-c implies last lag >= 2c+1
by the exact floor-half identity for the last step. Applying the existing
uniform geometric tail estimate to the literal path expectation gives

    P(a < M-c) <= 63 (4/9)^(2c+1).

The first-deficiency stopped cost and exceptional 131-mask mass are
unchanged. Their combined budget with the omitted coarse paths is

    T(c) = 63 (4/9)^(2c+1) + 1008 (4/9)^257 + 10^(-20).

For a witness with curvature B and radius R2 the full original curvature
argument needs only R2*T(c) < 1/2 and (4/(3/8)^3)*T(c) < B/2.
The moment bound for retained paths is still <= R2-9: its proof drops
nonnegative contributions and is independent of the discarded cutoff.
The exact decomposition on each omitted path pays its negative curvature
with the same bad-charge bound used by #345; no sign or independence of
those omitted coefficients is assumed. Thus the same strict margin
8*B and the same 2^28*m^2 relative Turan bound follow, with the same
overlap, widths, and endpoints. Only a >= M-c now needs a source
coefficient envelope. This is a logical reduction, not a faster
implementation of the same set of inequalities.

For all admissible R2 < 10^9, c>=16 suffices for the mass payment.
For c=16,...,24, the following lower bounds on the stored integer b=2^60 B
suffice for the signed payment (last threshold relaxed upward to the
already guaranteed minimum 65536):

    c   b
    16  26309547305
    17   5196947618
    18   1026557556
    19    202776803
    20     40054679
    21      7912037
    22      1562873
    23       308718
    24        65536

The new Lean cutoffFor_budget has no coefficient or acceptance premise.
The concrete-band theorem assumes only adaptiveFullReplay=true, i.e.
the reduced set of actual source envelope comparisons. The old full
contract implies the new one; the reverse implication is not required.

## Executed exact data diagnostic

Parsed all 16 #362 witness modules at the pinned #367 tree; 6469 witnesses,
no missing cutoff. Integer arithmetic only, no floating point in selecting
cutoffs or checking payments:

| cutoff | witnesses |
|---:|---:|
|16|35|
|17|691|
|18|1331|
|19|1487|
|20|1008|
|21|677|
|22|422|
|23|353|
|24|465|

Original 213477 source envelopes; retained 133927; omitted 79550
(37.26%). Min b=65536, max R2=137050. These are counts of
prefix/tilt envelopes, not individual coefficient checks or a measured
runtime improvement.

Independent reproduction from the pinned checkout:

```python
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import re

hist = Counter()
thresholds = [26309547305,5196947618,1026557556,202776803,
              40054679,7912037,1562873,308718,65536]
for start in range(256,512,16):
    s = Path(f"Swarm/Contributions/BBFM7CentralWitness{start}.lean").read_text()
    for row in re.finditer(r"def row(\d+) : List Witness := \[([\s\S]*?)\n\]",s):
        for w in re.finditer(r"⟨([\d, ]+),\s*\[([\d, ]+)\]⟩",row[2]):
            p = list(map(int,w[1].split(",")))
            R,b = p[3:5]
            c = next(i+16 for i,t in enumerate(thresholds) if b>=t)
            T = 63*F(4,9)**(2*c+1)+1008*F(4,9)**257+F(1,10**20)
            assert 10**9*T < F(1,2)
            assert F(2048,27)*T < F(b,2**61)
            hist[c] += 1
assert sum(hist.values()) == 6469
assert sum((c+1)*n for c,n in hist.items()) == 133927
print(hist)
```

## Verification boundary

The analytical proof was ported into a separate Lean namespace, importing
the public #345 helpers and reproducing its private path/moment steps with
the modified cutoff. The concrete assembly reuses the verified geometry
of #362/#367. The source checker itself is unchanged. The exact count
theorems are closed kernel-decision candidates.

Local Lean/Lake/Elan/gh unavailable and direct git DNS blocked; required
local check_research.py, compilation and kernel replay could not be run.
All new declarations are candidates pending Research CI; no claim of
kernel verification, actual adaptiveFullReplay=true, or terminal theorem.
The next step is to apply the #470 sparse-carry checker only to the retained
prefixes, then prove adaptiveFullReplay in groups. Keep #178 and #1 open.
