# Initial exact-integer scan

`python3 scripts/scan_bbfm7.py 128` evaluates the polynomial coefficient arrays
using the upstream even-parameter recurrence and the geometric form of its jump.
Odd parameters reuse the preceding even numerator. See
`BinaryResearch.numB_even_recurrence`, `BinaryResearch.jump_geometric`
and `BinaryResearch.numB_even_part`.

Status: computational evidence. No counterexample through n = 128. The
script tests interior indices and omits the trivial zero-tail inequalities.
If a future scan finds a violation, certify the three coefficient values
in Lean and use them to prove the registered negation.
