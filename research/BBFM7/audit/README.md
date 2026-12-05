# BBFM7 checkpoint 673

The [build and replay log](checkpoint-673-progress.tsv) records successful
Lean builds of 673 distinct modules and `leanchecker` replay of 672. The
exception is the separate Challenge, which intentionally declares the target
as an axiom. It is not imported by the Solution. The [Lean endpoint check](endpoint-check.txt)
shows the Solution's theorem is
`BBFM7PaperAudit.paperConjecture7_proved : BBFM7PaperAudit.PaperConjecture7`;
`#print axioms` on the restored Linux artifacts lists only `propext`,
`Classical.choice` and `Quot.sound`.

The run used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and the repository's pinned Mathlib. Its inputs were the v1.0.0 source
(`33934df7`), two certificate-split commits through `8addb7fe`, and the
three paper audit modules and comparator configuration now in this checkout.
The [manifest](../source-manifest.tsv) covers the first 669 modules; the
last four are the registered endpoint, paper statement, Challenge and
Solution. The Challenge is kept under `research/BBFM7/audit/Swarm/` to
preserve its original module name without introducing an axiom into Swarm.

## Release assets

Download `SHA256SUMS`, `checkpoint-673.tar.gz` and `fast-export-results.tar`
from the [v1.0.1-bbfm7-proof release](https://github.com/porarrirr/bbfm7-research/releases/tag/v1.0.1-bbfm7-proof).
The same [asset hashes](SHA256SUMS) are tracked in this source tree. From the download directory:

```sh
sha256sum -c SHA256SUMS
tar -xf fast-export-results.tar
(cd fast-export-results && sha256sum -c exports.sha256)
```

`fast-export-results.tar` contains both complete compressed NDJSON exports,
timings, hashes and the exact export tools. Challenge is from stock
`leanexport`; Solution is from the optimized exporter derived from the
[Apache-2.0-licensed Lean writer](../../../LICENSES/Lean-Apache-2.0.txt).
On an Apple M2 the
restored Solution took 132 seconds to export and compress, or 135.07 seconds
including gzip integrity testing. This does not include building the proof.
The two writers agreed byte for byte on the entire Challenge, the State2016
test and the first 128 MiB of Solution; no full stock byte comparison or
`lake comparator --paranoid` pass is claimed.

## Re-export without rebuilding the proof

With the verified assets, `fast-export-results` extracted, the release source
checked out and its pinned Lake dependencies installed, run from the repository
root (bash; set `assets` to the download directory). Use new output directories.

```sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lake exe cache get
assets=/absolute/path/to/downloads
mkdir "$assets/restore-673"
tar -xzf "$assets/checkpoint-673.tar.gz" -C "$assets/restore-673"
export LEAN_PATH="$assets/restore-673:$(lake env printenv LEAN_PATH)"
python3 research/BBFM7/audit/build-fast-export.py "$assets/export-tool"
bash research/BBFM7/audit/solution-only.sh "$assets/export-tool/leanexport-fast" "$assets/solution-out"
```

To rebuild all 673 modules on a High-RAM machine instead, run
`BBFM7_MEMORY_MB=47500 bash scripts/reproduce_bbfm7.sh`. To check the
already-exported files using the separate Linux comparator and bubblewrap,
run `bash research/BBFM7/audit/verify-exports-linux.sh "$assets/fast-export-results"`.
