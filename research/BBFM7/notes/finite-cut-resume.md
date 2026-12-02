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

Lean computes `finiteCut 1152 = 4166` and `finiteCut 2047 = 9013`.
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
| All generated modules, Colab CPU High-RAM, `-M47500`, stride 288 | 252.41 | 21,513,600 | 185.20 | 20,993,748 |
| Resumed row comparison alone, Colab CPU High-RAM | 8.10 | 4,820,364 | 9.90 | 4,473,648 |
| All generated modules, macOS arm64, `-M12000`, stride 144 | 314.65 | 8,625,504 | 273.54 | 8,491,856 |
| Resumed row comparison alone, macOS arm64 | 8.67 | 4,360,384 | 11.41 | 3,977,840 |

The totals exclude checkpoint generation and prerequisite compilation.
The Colab checkpoint rows were 0, 288, 576, 864 and 1151. The Colab
source theorem passed the build, replay and the same axiom audit.
The original result is in the high-RAM expanded snapshot
`middle-1536/bbfm7-middle-results/1152/results.tsv`.

The new contribution builds and replays independently. The full-repository
verification with the default `-M6144` reaches inherited memory failures
in `BBFM7LazyCarryCutWindows/M527.lean` and
`BBFM7LazyCarryBitWindows/M336.lean`. The source and scope checks pass.

## Continuous range through row 1152

`sourceFiniteThrough1152` joins the archived lower interval with resumed
comparison windows. It proves all `k ≥ 1` for `3 ≤ m < 512` and all
`1 ≤ k < finiteCut m` for `512 ≤ m ≤ 1152`. Its build, `leanchecker`
replay and standard axiom audit pass.

The earlier independent Colab run finished with continuous coverage through
947. We used its retained proof objects through 915. Its final artifacts
contain source and logs for 916–947, so those 32 rows were replayed from the
verified checkpoint at 864 to recover importable proofs for the assembly.
The new interval 948–1023 uses windows ending at 979, 1008 and 1023.
The row-1024 comparison was also re-emitted from checkpoint 1008 to link
the earlier isolated result. Windows ending at 1072, 1120 and 1151 close
1025–1151, with the pilot supplying row 1152.

[The reuse driver](finite-cut-resume-reuse.md) reproduces the adjacent
comparison windows without building new checkpoint candidates.

## Continuous range through row 1280

`sourceFiniteThrough1280` extends the joined proof with the checked windows
1153–1184, 1185–1216, 1217–1248 and 1249–1280. The first three windows reuse
checkpoint 1152 and the fourth uses checkpoint 1248. The checkpoint stream
uses `p=5119`, `N=4817`, `d=11`, and 96-row transitions from row zero to
1248. Each transition and comparison passed the ordinary kernel and
`leanchecker`.

On macOS arm64 with `-M12000`, the 13 checkpoint modules took 717.47 seconds
to build and 577.64 seconds to replay, with peak RSS of 12,054,496 KiB and
10,477,216 KiB respectively. The four comparison modules and their aggregate
took 276.35 and 417.75 seconds, with peak RSS of 10,339,776 KiB and
10,165,696 KiB. These totals exclude generator time and the earlier range
through 1152. The joined `finiteInteriorThrough1280` passed independent
replay and depends only on `propext`, `Classical.choice` and `Quot.sound`.

`BBFM7LazyCarryCutResumeProject.lean` also proves that a verified state at
digit capacity `N` can start a block at any smaller capacity. The kernel
proof reduces the value root, cache words and fixed factors modulo the
smaller power of the same radix using divisibility of the moduli. The mass
stream and cache-length bounds carry over. The original checker still
enforces the mass guard and the digit capacity for both adjacent coefficients
at every row.

## Upper-row experiment

For `m=2047`, the replay uses `p=8174`, `N=9014` and `d=11`. The
original row-from-zero check failed at `-M47500` after 98.30 seconds and
48,706,420 KiB peak RSS. A 192-row checkpoint transition on Colab from
576 to 768 failed at the same cap after 418.12 seconds and 48,910,200 KiB.
The 192-row transition from 1152 to 1344 failed after 495.00 seconds and
49,051,792 KiB. The retry splits those memory-intensive blocks at verified
adjacent boundaries and retains the same representation checks.

`BBFM7LazyCarryCutResumeStrict.lean` proves that forcing each closed word
before the next transition yields the same `next` and `replayBelow`.
For the local transition 384 to 576, forcing increased the build time
from 422.14 to 500.73 seconds and peak RSS from 11,002,176 to 12,471,200
KiB. The shorter retries use the original transition evaluator.

The closed Boolean comparison of all 9,012 centers for row 2047 passed
from the generated row-2046 candidate. The comparison alone does not prove
a source inequality. The eventual source theorem must also consume the
row-2046 representation proof derived by composing all validated edges.
