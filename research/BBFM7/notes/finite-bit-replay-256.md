# Exact bit replay of the second finite range

Refs #166, #528, #533, #389, and root #1. Claim 7339553663.

#528 at `3e09ead19d63db86134b6a0d4f976fb0eb1996d1` passed Research
verification (run 46826544332) for `LazyCarry.source_through257`.
#533 at `e09c7ae5d3aa5fc6359b64c4bf266bd1353d9000` completed the same
prefix, then failed on the closed decision `accept256` in
`BBFM7LazyCarryRange256.lean:12` with kernel memory exhaustion (run
46659006687). This is the block `129 ≤ m ≤ 256`, with the same
`(p, N, d) = (1024, 2306, 9)` used here. #389's build stopped in the
earlier whole-word soundness module.

`LazyCarry.BitReplay.rangeBits_eq` proves equality to the audited Boolean
for arbitrary range parameters. Bitwise masking and shifting extract the
same radix digits, with both boundary halo digits retained. Each carry
factor is applied by exact shift and addition. Clipping the intermediate
word preserves the final residue because the modulus is a power of two.
The original stream invariant, exact coefficient products, mass bound, and
connection to `numB` are used through #528. The bit-slice and shift-add
approach follows #557 and #564.

`LazyCarry.BitReplay.accept256` uses eight adjacent sixteen-row
`decide +kernel` declarations at the original radix, modulus, and cache
depth. The first and last decisions pass individually with Lean 4.36.0
and `-M6144`. Putting all eight in one module exhausted the process limit
in Research run 46843896700. Each window now has a separate module,
with serial build dependencies. The final module transports the exported
Boolean equalities and uses `join_range_checked` to compose the original
certificate. The source endpoint `LazyCarry.BitReplay.source_through513` combines it with
`source_through257` and uses `BinaryCertificate.numB_reduce_half` for
odd indices.

This endpoint covers only `6 ≤ n ≤ 513`. The reduced finite target through
`n = 4095` still needs `257 ≤ m ≤ 2047`. Issue #166's original upper bound
is `m = 8191`.
