# Same-cell scalar guard with a cheap directed exponential bound

Refs #1, #228, #442, #507, #508, #512, #519, #521, #524, #525.
Independent branch from #508 exact Research-successful a980447b592bcb231278303d9065d8d6a5008c25
(run 46638398501); the previous requested branch name was already in use,
so this branch is `agent/bbfm7-scalar-guard-pi4-exp16-1201`.

## Mathematical delta

The original ten physical intervals and D witnesses of #507 are unchanged.
For the actual reserve of #508 use
`G/2=(191/96*root.vl+(22/3)*(1-2/2048)*child.ul)/2`.
Use the exact closedTail and closedEven formulas of #479, not an additional
integral assumption. For x>=0, exp(x/16)>=1+x/16 implies
exp(-x)<=(1+x/16)^(-16). Using pi<4, the initial half-Gaussian moment
sqrt(pi/d)/2 is bounded above by any A>=0 with 1<=d*A^2.
Each following moment is bounded using its rational recurrence.
No high-precision exp, sqrt, rational gcd replay, or native proof shortcut
is required. Each guard uses small directed rational constants and each
of the ten cells is a separate Lean module.

`all_accepted` proves all closed guard fields; `scalar_guard` gives the
exact #479 scalar sufficient inequality with an extra margin 1/20
for every real V>=vl*n. These are Lean candidates until CI passes.
The formula definitions are identical to #479's closed scalar expressions.
No new partition, source law, or moment hypothesis is introduced.

## Independently executed exact Python Fraction replay

The previous #507 formula with the #508 two-layer reserve was independently
reproduced with minimum 100327/500000; the old three-layer variant also
has that minimum. For this simpler certificate, independently computed
exact margins:
0.440147924082, 0.182156385109, 0.140743758563, 0.074896506390,
0.073323368925, 0.085728323976, 0.075868021950, 0.069208600982,
0.073698045649, 0.089488771710.
All ten exceed 1/20; minimum 34604300491/500000000000.
Each tail upper bound was obtained by rounding exp upper and then the
closed tail product upward on the existing 10^6 grid. The Gaussian initial
bound uses upward sqrt of 1/d (integer square root of the scaled rational,
plus one grid unit); successive moments are rounded upward after each
recurrence. The quartic Q is twice #507 C4 including the doubled pad.
The table is recorded literally in BBFM7AdaptiveScalarData, and the
closed guards check the necessary inequalities, independent of its producer.

## Boundary

This is not source-level LC and does not certify the actual variance,
cubic or quartic comparison: those are the separate #524/#525 source
transports. The actual reserve is from verified #508, with cell comparison
in #521/#516. The normalized pointwise phase is #512/#521. The adapter
from these scalar definitions to #479's repaired integral theorem #519
and the exact numB endpoint remains. No additional assumptions may be
left at the terminal theorem. Local Lean/Lake/gh absent, direct Git DNS
failed; mandatory local verifier and kernel audit were not run. Do not
merge or close tasks before exact-head Research and review.
