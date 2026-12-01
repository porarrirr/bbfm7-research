# Large tilt: kernel frontier repair and same-cell two-layer compatibility

Refs #1, #228, #442, #507, #508, #511, #512. Claim 7312574008.
Stacked on #508 exact Research-successful head a980447b592bcb231278303d9065d8d6a5008c25 (run 46638398501).
The remaining actual-law and polar files are ported from #512 59265e76e9d7875cb567167abebaea8e75f4cd96; the
three identified failed frontiers are changed, not the physical partition.

## Exact failures and repairs

* #507 run 46638556973 and #511 run 46639613349: ExactIntegerReplay still
  exited 134 after the previous multiplication-only repair. The proposed
  replacement splits the 240 component row guards into 60 row theorems and
  130 endpoint occurrences into 130 separate closed natural-number checks
  with ordinary kernel reduction. No integer division is involved.
  Each positive-denominator/eligible-endpoint proposition is recovered by
  its own checked Boolean equality, not an external trust premise.
* #511/#512 also fail independently in BellmanSourceCountCore with interpreter
  memory_exception. The proposed replacement avoids simplification and
  nonlinear arithmetic over the recursive list score in the append and
  coarse score bounds. First apply exact addition/multiplication monotonicity,
  then normalize the small polynomial expression. Tail payment uses the
  explicit numeric inequality (80000000000003/10^24)<=1/10^9.
* #512 run 46640379514 ExactPolarFactors: unused tactic at line 120,
  remaining function id^3 / id derivative goals at 166-167,
  unused hypothesis name at 198. Replace the derivative of the real part by
  a direct simp proof, explicitly change the power-function goal and
  simplify the identity in its derivative. Do not change the theorem types.

## Same physical cells

The verified #508 two-layer damping has
R2=(191/192)m*v(z)+(22/3)floor(m/2)*v(z^4), with v(x)=x/(1+x)^2.
On the exact #507 ten cells [l,Z] and m>=2048, let root.vl be the existing
down-rounded lower cap for v(z)/z and child.ul the down-rounded lower cap
for v(z^4)/z (stride 2 in the existing table).
Since floor(m/2)/m>=1/2-1/2048,

    2 R2/(m z) >= (191/96)*root.vl+(22/3)*(1-2/2048)*child.ul = Gtwo.

This replaces only G in #507's scalar formula (d=down(Gtwo/(2*vu)));
all other row, moment, Gaussian and outer-arc constants remain identical.
Independent exact Python Fraction replay gave margins in units 10^-6:
450998, 200654, 220191, 222141, 206330, 216620, 207919, 202066,
206116, 220150. Minimum 100327/500000 >1/5, all ten pass.
The old formula's minimum was reproduced exactly.
Independent BigInt checking also confirmed 240 row component guards,
130 endpoint occurrences, 82 eligible comparisons.
These are computations, not proof of the real-cell transport or scalar
soundness. The replacement G is intended to avoid introducing any different
cell mesh or improved-root weight.

## Verification boundary

Local lean/lake/gh are absent, direct GitHub DNS fails; mandatory local
check_research.py and leanchecker were not executed. Only the verified #508
parent has a successful Research run established at submission; all new
Lean repairs are candidates. No completed unconditional large-shift LC.
After the exact-head Research check, fix any remaining diagnostics in the
actual moment/phase modules, prove same-cell deterministic coefficient
bounds and directed scalar guard, and connect #479 to the literal numB
coefficient inequality. Keep #1, #228, #442 open.
