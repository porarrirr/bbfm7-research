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

## Closed upper row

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

The verified checkpoint chain is

```text
0 → 192 → 384 → 576 → 672 → 768 → 864 → 960 → 1152
  → 1248 → 1344 → 1536 → 1632 → 1728 → 1920 → 2046
```

The 672-to-768 edge decodes the input once with `withStream`. The
1920-to-2046 edge uses the strict evaluator. Each variant is proved equal
to the original transition under the same representation and capacity
conditions. Every edge passed a normal Lean build and independent
`leanchecker` replay. The final comparison from the proved row-2046 state
checks all 9,012 centers and closes `sourceAt2047`. The separate
`sourceAt2047AssemblyCutoff` module checks the same claim using #578's
cutoff directly and establishes that the cutoff is 9,013. These endpoint
audits report only `propext`, `Classical.choice` and `Quot.sound`.

The longest accepted Colab build was the 768-to-864 edge at 768.46 s
with 28,214,464 KiB peak RSS. Its independent replay took 758.36 s and
27,821,540 KiB. The highest accepted Colab peak RSS was at the
1248-to-1344 edge, with 30,055,444 KiB in the build and 29,784,340 KiB
in the replay. The original expression failed at 48,706,420 KiB at the
same `-M47500` cap. These are per-module measurements from a run split
between macOS arm64 and Colab CPU High-RAM.

The `m2047-sources-logs.tar.gz` bundle contains the exact ordered Lean
sources and per-module logs. Rebuild from a checkout of this branch with
the pinned toolchain and already compiled Mathlib prerequisites.

```sh
out="$(mktemp -d)"
tar -xzf /path/to/m2047-sources-logs.tar.gz -C "$out"
lake build +Swarm.Contributions.BBFM7LazyCarryCutResumeStrict
bash "$out/verify.sh" "$out" 47500
```

## Reduced-modulus continuation through row 1536

The verified full-capacity row-1248 state projects to `N=5148` at the
same `p=8174`. A 32-row transition reaches 1280. Four subsequent 16-row
windows cover every strict-cutoff center through 1344.
`finiteInteriorThrough1344` joins those windows to the previous
continuous proof and uses #578's definitionally equal cutoff.

The full-capacity row-1344 state also projects to `N=6170`. Twelve
successive 16-row windows cover 1345–1536 and provide
`finiteInteriorThrough1536`. The joined endpoints passed the ordinary
build, `leanchecker` and the standard axiom audit. The full
`FiniteInteriorLC` still requires continuous coverage of 1537–2046 at
this checkpoint.

`BBFM7LazyCarryCutResumeFused.lean` checks each row and then equality of
the complete destination state in the same traversal. `checkedLink_eq`
proves that this Boolean is exactly the conjunction of `replayBelow` and
`sameState` at the destination. Thus `block_sound` and `checkpoint_rep`
apply with their original hypotheses. The fused windows 1409–1424 and
1425–1440 both built and replayed independently at `-M13000` on macOS.
Their build times were 98.04 s and 100.73 s, with peak RSS of 6,431,024
KiB and 7,038,160 KiB. Their replay times were 118.67 s and 122.21 s, with
peak RSS of 8,263,904 KiB and 8,088,592 KiB.

The `finite-through1536-extension-sources-logs.tar.gz` bundle contains
the ordered modules from 1281 onward, the exact joined endpoint and the
per-module logs. Build the prior continuous proof through 1280 and the
upper-row bundle first. Set `deps` to the colon-separated compiled import
directories for those two proofs and their prerequisites. Use the
compiled #578 cutoff and current contribution modules in the same
`Swarm` search root when the two come from separate checkouts.

```sh
out="$(mktemp -d)"
tar -xzf /path/to/finite-through1536-extension-sources-logs.tar.gz -C "$out"
lake build +Swarm.Contributions.BBFM7LazyCarryCutResumeProject
bash "$out/verify-replay-extension.sh" "$out" "$deps" 15000
```

## Joined intervals through 1632 and from 1921

The full-capacity checkpoint at 1536 projects to `N=7226`. Six
16-row windows cover 1537–1632 and close `finiteInteriorThrough1632`
when joined to the previous result.

The full-capacity checkpoint at 1920 projects to `N=9013`. Eight
windows cover 1921–2046. The upper endpoint above joins with those
windows as `finiteFrom1921Through2047`, using the #578 cutoff throughout.
All windows and both joined modules passed the ordinary build and
independent replay. Each joined module uses only the three standard
axioms. The remaining interval at this checkpoint is 1633–1920.

The `finite-through1632-and-from1921-extension-sources-logs.tar.gz`
bundle contains the numerals, exact ordered sources and verification
logs. Include compiled outputs from the row-2047 and through-1536
bundles in `deps`, together with their prerequisites as above.

```sh
out="$(mktemp -d)"
tar -xzf /path/to/finite-through1632-and-from1921-extension-sources-logs.tar.gz -C "$out"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH="$out/project1728:$out/project2046:$out/assembled:$deps:$(lake env printenv LEAN_PATH)"
for group in project1728 project2046 assembled; do
  (
    cd "$out/$group"
    while IFS= read -r module; do
      lean -j1 -M19000 -DwarningAsError=true -o "$module.olean" "$module.lean"
      leanchecker "$module"
    done < build-order.txt
  )
done
```

## Closed finite input for #578

`Swarm.BBFM7.LazyCarry.BitReplay.Resume.finiteInteriorLC` has type
`Swarm.BBFM7.FinalCoverageAssembly.FiniteInteriorLC` from #578 at
`f50eb267`. The final module joins the lower proof through 1344,
the four projected intervals 1345–1536, 1537–1728, 1729–1920 and
1921–2046, and the closed row-2047 proof. The statement retains the
strict interior and the exact #578 cutoff, including the seam at 512.
Every certificate in the join has a proved starting representation
and retains the mass guard and both adjacent coefficients.

All certificate modules were built and independently replayed with
Lean and Mathlib 4.36.0. The final assembly built in 4.04 s and replayed
in 12.31 s on macOS arm64, with peak RSS of 3,576,736 KiB and 3,060,320
KiB, respectively. Its axiom audit reports only `propext`,
`Classical.choice` and `Quot.sound`. The last two Colab windows ended
at 1888 and 1904. Their builds at `-M24500` took 198.80 s and 208.60 s
and peaked at 19,487,020 KiB and 19,290,388 KiB. Their independent
replays took 223.52 s and 223.80 s.

The `finite-interior-final-extension-sources-logs.tar.gz` bundle
contains the exact consumed sources, per-module logs, build order
and `FinalFiniteInterior.lean`. Set `deps` to the compiled import
directories from the through-1536 and row-2047 bundles, their lower
prerequisites and the #578 assembly. As above, use a common
`Swarm` search root for the compiled contributions when importing
modules from separate checkouts.

```sh
out="$(mktemp -d)"
tar -xzf /path/to/finite-interior-final-extension-sources-logs.tar.gz -C "$out"
bash "$out/verify-final-extension.sh" "$out" "$deps" 47500
```
