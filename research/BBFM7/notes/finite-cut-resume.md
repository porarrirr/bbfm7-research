# Resume the exact finite-cutoff replay

Refs #166, #577 and #578. The input row is `numB (2*m)`.

`BBFM7LazyCarryCutResume.lean` starts both streams at row zero with
`start_rep`. On each checkpoint edge, `sameState` checks both roots, all cache
words and fixed factors, and both list lengths through the list comparison.
`checkpoint_rep` transports the representation and cache-depth invariants
across that equality using `advance_rep` and `advanceBits_eq`. Each row
comparison then starts at a verified state and uses `replayBelow_sound`. The
row window includes both adjacent digits, retains the mass guard and requires
the cache capacity to cover the entire block.

The generator stores the value root as a tree of bounded hexadecimal
literals. For cache depth `r`, it stores the child polynomial at a smaller
radix, spreads its digits into the original slots, and multiplies by the
smoothed factor to exponent `m / 2^r`, clipping at the original modulus.
Every decoded checkpoint participates in full state equality before its
representation theorem is available. The Python/GMP computation and the
decoder do not supply any hypotheses of the source theorem.

The symbolic modulus follows the approach in #564 at `1402572e`. The
compact digit decoder follows the sparse checkpoint encoding in #564, and
the local equality uses the complete state as in #554. The only contribution
import is #577's `BBFM7LazyCarryCutReplay`.

The exact cutoff equality checks by `rfl` when importing both
`BBFM7LazyCarryCutReplay` and `BBFM7TerminalCutAudit`.

```lean
example : Swarm.BBFM7.LazyCarry.BitReplay.finiteCut =
    Swarm.BBFM7.TerminalCutAudit.finiteCut := rfl
```

`BBFM7TerminalCutAudit.lean` is the same Git blob in #574 at `c17ae888`
and #578 at `f50eb267`. Below 512, #577 covers all indices `k ≥ 1`.
Starting at 512, this route supplies `1 ≤ k ∧ k < finiteCut m`. Once
all rows through 2047 are joined, these two statements imply #578's
`FiniteInteriorLC`, which also assumes `2 ≤ k` and
`k + 1 < BinaryResearch.center (2*m)`.

[The driver](finite-cut-resume-driver.md) generates checkpoint modules and
the final source theorem. Its verifier builds and replays each generated
module and audits the final theorem. The generated files are kept outside
the repository because the checkpoint data are large.

## Validated row 1152

The closed generated theorem is
`Swarm.BBFM7.LazyCarry.BitReplay.Resume.sourceAt1152`. For every
`1 ≤ k < finiteCut 1152`, it supplies
`CoefficientLC (numB (2*1152)) k`.

The macOS arm64 run used Lean/Mathlib 4.36.0, `p=4607`, `N=4167`,
`d=11`, stride 144, and `-M12000`. Its checkpoints were
0, 144, 288, 432, 576, 720, 864, 1008 and 1151. All eight transitions,
the final comparison module and the closed source module passed
`leanchecker`. The source module reports only `propext`,
`Classical.choice` and `Quot.sound`.

| 1152 run | Build seconds | Build peak RSS (KiB) | Replay seconds | Replay peak RSS (KiB) |
|---|---:|---:|---:|---:|
| Original `rangeBelow`, Linux Colab, `-M47500` | 86.85, memory failure | 48,653,044 | | |
| All generated modules, macOS arm64, `-M12000` | 314.65 | 8,625,504 | 273.54 | 8,491,856 |
| Resumed row comparison alone, macOS arm64 | 8.67 | 4,360,384 | 11.41 | 3,977,840 |

The totals exclude checkpoint generation and prerequisite compilation. The
platforms differ. The original result is in the high-RAM expanded snapshot
`middle-1536/bbfm7-middle-results/1152/results.tsv`.

The new contribution builds and replays independently. The full-repository
verification with the default `-M6144` reaches inherited memory failures
in `BBFM7LazyCarryCutWindows/M527.lean` and
`BBFM7LazyCarryBitWindows/M336.lean`. The source and scope checks pass.
