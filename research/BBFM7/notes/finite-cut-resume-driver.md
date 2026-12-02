# Generate and verify finite-cutoff checkpoints

The driver uses Python 3 and `gmpy2` 2.3.2 to write ordinary Lean files. It can
be run from any checkout containing `BBFM7LazyCarryCutResume.lean` and the
pinned Lean/Mathlib 4.36.0 toolchain. Generate outside `Swarm/Contributions` so
that unrelated Lake builds do not include the generated modules.

```sh
cd /path/to/bbfm7-research
notes=research/BBFM7/notes/finite-cut-resume-driver.md
work="$(mktemp -d)"
awk '/^```python$/{on=1;next} on && /^```$/{exit} on' "$notes" > "$work/generate.py"
awk '/^```bash$/{on=1;next} on && /^```$/{exit} on' "$notes" > "$work/verify.sh"
python3 -m venv "$work/python"
"$work/python/bin/pip" install gmpy2==2.3.2
lake exe cache get
lake build +Swarm.Contributions.BBFM7LazyCarryCutResume
"$work/python/bin/python" "$work/generate.py" "$work/m1152" 1152 1152 4607 4167 144
bash "$work/verify.sh" "$work/m1152" 12000
"$work/python/bin/python" "$work/generate.py" "$work/m2047" 2047 2047 8174 9014 96
bash "$work/verify.sh" "$work/m2047" 47500
```

The last six generator arguments are the output directory, first checked row,
last checked row, radix exponent, digit capacity, and maximum checkpoint
stride. The 2047 command uses 96-row blocks after two
192-row blocks reached the Colab memory cap. Use a fresh output directory when changing these parameters. The
driver checks every adjacent checkpoint equality, including the initial
transition from `start`, and builds, replays and prints the axioms of the
source theorem and rejects any axiom outside the standard allowlist. The
generator can emit a contiguous row interval by
setting the first and last checked rows to distinct values.

The digit capacity must be at least `finiteCut m + 1` for each checked
positive cutoff. The radix exponent must make the mass strictly smaller than
`2^p`. The Lean row check enforces both constraints. The cap supplied to the
runner is in MiB. The verifier normalizes peak RSS to KiB on macOS and Linux.

## Generator

```python
"""Emit untrusted exact checkpoint candidates and ordinary Lean checks."""
import argparse
from pathlib import Path

from gmpy2 import mpz


class Packed:
    def __init__(self, p, digits, last):
        self.p = p
        self.width = p * digits
        self.mask = (mpz(1) << self.width) - 1
        self.factors = [self.factor(r) for r in range(last.bit_length())]
        self.cache = [mpz(1)] * len(self.factors)
        self.root = mpz(1)
        self.row = 0

    def factor(self, depth):
        value = mpz(1)
        for r in range(depth + 1):
            shift = self.p << r
            if shift < self.width:
                term = 1 + (mpz(1) << shift)
                value = (value * term ** (1 << (depth + 1 - r))) & self.mask
        return value

    def jump(self, value, q, stride):
        for i in range((q & -q).bit_length()):
            shift = stride << i
            if shift < self.width:
                value = (value + (value << shift)) & self.mask
        return value

    def advance_to(self, last):
        for row in range(self.row + 1, last + 1):
            for r in reversed(range((row & -row).bit_length())):
                q = row >> r
                value = (self.cache[r] * self.factors[r]) & self.mask
                if q % 2 == 0:
                    value = (self.jump(value, q // 2, self.p << (r + 2))
                             + self.cache[r + 1]) & self.mask
                self.cache[r] = value
            self.root = (self.jump(self.root, row, 2 * self.p) + self.cache[0]) & self.mask
        self.row = last


def word(x):
    chunk_bits = 8192
    count = (x.bit_length() + chunk_bits - 1) // chunk_bits
    if count <= 1:
        return f"0x{x:x}"
    split = (count // 2) * chunk_bits
    hi = x >> split
    lo = x - (hi << split)
    return f"(joinWords {split}\n    {word(lo)}\n    {word(hi)})"


def exponent_bits(q):
    return "[" + ", ".join(
        "true" if q & (1 << i) else "false" for i in range(q.bit_length())
    ) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("p", type=int)
    parser.add_argument("digits", type=int)
    parser.add_argument("stride", type=int)
    args = parser.parse_args()
    out, first, last, p, digits, stride = (
        args.out, args.first, args.last, args.p, args.digits, args.stride
    )
    if not (1 < first <= last and min(p, digits, stride) > 0):
        parser.error("require 1 < first ≤ last and positive p, digits and stride")

    out.mkdir(parents=True, exist_ok=True)
    prefix = f"BBFM7Resume{first}To{last}"
    ofs = f"p{first}To{last}"
    opts = """noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
"""
    close = "end Swarm.BBFM7.LazyCarry.BitReplay.Resume\n"
    d, width = last.bit_length(), p * digits
    checkpoints = sorted(set(range(stride, last, stride)) | {first - 1})
    modules = []
    source_module = "Swarm.Contributions.BBFM7LazyCarryCutResume"
    mass_root, mass_words = mpz(1), [mpz(1)] * d
    mass_factors = [mpz(1) << ((1 << (r + 2)) - 2) for r in range(d)]
    root = Packed(p, digits, last)
    children = []
    for r in range(d):
        scale = 1 << (r + 1)
        child_digits = (digits + scale - 1) // scale
        child = Packed(4 * (last // scale) + 1, child_digits, last // scale)
        children.append((scale, child_digits, child))

    prev = 0
    intervals = []
    for row in checkpoints:
        for current in range(prev + 1, row + 1):
            for r in reversed(range((current & -current).bit_length())):
                q = current >> r
                mass_words[r] *= mass_factors[r]
                if q % 2 == 0:
                    half = q // 2
                    mass_words[r] = (mass_words[r] << (half & -half).bit_length()) + mass_words[r+1]
            mass_root = (mass_root << (current & -current).bit_length()) + mass_words[0]
        root.advance_to(row)
        cache_entries = []
        for r, (scale, child_digits, child) in enumerate(children):
            q = row >> r
            child.advance_to(row // scale)
            factor = f"(factorBits {width} {p} {r})"
            power = f"(powerClip {width} {factor} {exponent_bits(q)})"
            child_word = f"(spreadWord {child.p} {p * scale} {(child_digits - 1).bit_length()} {word(child.root)})"
            cache_entries.append(f"    ⟨clip {width} ({power} * {child_word}), {factor}⟩")
        name = f"{prefix}M{row}"
        prev_state = f"{ofs}State{prev}" if prev else f"(start {p} {digits} {d})"
        prev_rep = f"{ofs}Rep{prev}" if prev else f"(start_rep {p} {digits} {d})"
        state = f"{ofs}State{row}"
        imports = f"import {source_module}" if not modules else f"import {modules[-1]}"
        body = [
            imports, opts,
            f"def {state} : State :=",
            f"  ⟨⟨{word(mass_root)}, [",
            ",\n".join(f"    ⟨{word(x)}, {word(f)}⟩" for x, f in zip(mass_words, mass_factors)) + "]⟩,",
            f"   ⟨{word(root.root)}, [",
            ",\n".join(cache_entries) + "]⟩⟩",
            f"theorem {ofs}Transition{row} : sameState (next {p} {digits} {row - prev} {prev} {prev_state}) {state} = true := by",
            "  decide +kernel",
            f"theorem {ofs}Rep{row} : {state}.Rep {p} {digits} {row} {d} :=",
            f"  checkpoint_rep {prev_rep} (by decide) {ofs}Transition{row}",
            close,
        ]
        (out / f"{name}.lean").write_text("\n".join(body))
        print(f"checkpoint {row}", flush=True)
        modules.append(name)
        if prev >= first - 1:
            intervals.append((prev, row, f"{prefix}M{prev}"))
        prev = row

    intervals.append((prev, last, f"{prefix}M{prev}"))
    checks = []
    for lo, hi, predecessor in intervals:
        state = f"{ofs}State{lo}"
        name = f"{prefix}Compare{hi}"
        body = f"""import {predecessor}
{opts}
theorem {ofs}Cert{hi} : replayBelow finiteCut {p} {digits} {hi - lo} {lo}
    {state}.mass {state}.value = true := by
  decide +kernel

theorem {ofs}Source{hi} (m k : ℕ) (hlo : {lo} < m) (hhi : m ≤ {hi})
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound {ofs}Rep{lo} (by decide) {ofs}Cert{hi} m k hlo hhi hk hcut
{close}"""
        (out / f"{name}.lean").write_text(body)
        checks.append(name)

    name = f"{prefix}Result"
    imports = "\n".join(f"import {module}" for module in checks)
    split = "".join(
        f"  by_cases h{hi} : m ≤ {hi}\n"
        f"  · exact {ofs}Source{hi} m k (by omega) h{hi} hk hcut\n"
        for _, hi, _ in intervals[:-1]
    )
    source_name = f"source{first}To{last}"
    audit_name = source_name
    specialization = ""
    if first == last:
        audit_name = f"sourceAt{last}"
        specialization = f"""
theorem {audit_name} (k : ℕ) (hk : 1 ≤ k) (hcut : k < finiteCut {last}) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*{last})) k :=
  {source_name} {last} k (by decide) (by decide) hk hcut
"""
    body = f"""{imports}
{opts}
theorem {source_name} (m k : ℕ) (hlo : {first} ≤ m) (hhi : m ≤ {last})
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
{split}  exact {ofs}Source{last} m k (by omega) hhi hk hcut

{specialization}#print axioms {audit_name}
{close}"""
    (out / f"{name}.lean").write_text(body)
    (out / "build-order.txt").write_text("\n".join(modules + checks + [name]) + "\n")


if __name__ == "__main__":
    main()
```

## Verifier

```bash
#!/usr/bin/env bash
set -euo pipefail
out="$1"
cap="${2:-6144}"
project_path="$(lake env printenv LEAN_PATH)"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
cd "$out"
export LEAN_PATH="$PWD:$project_path"
report_time() {
  python3 - "$@" <<'PYTHON'
import resource
import subprocess
import sys
import time

started = time.monotonic()
result = subprocess.run(sys.argv[1:])
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
if sys.platform == "darwin":
    rss //= 1024
print(f"elapsed={time.monotonic() - started:.2f} peak_RSS_KiB={rss} exit={result.returncode}")
raise SystemExit(result.returncode)
PYTHON
}
last_module=
while read -r module; do
  last_module="$module"
  printf 'Build %s\n' "$module"
  report_time lean -j1 -M"$cap" -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.build.log" 2>&1 || {
    cat "$module.build.log"
    exit 1
  }
  head -3 "$module.build.log"
  printf 'Replay %s\n' "$module"
  report_time leanchecker "$module" > "$module.replay.log" 2>&1 || {
    cat "$module.replay.log"
    exit 1
  }
  head -2 "$module.replay.log"
done < build-order.txt

python3 - "$last_module.build.log" <<'PYTHON'
import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
audits = re.findall(r"depends on axioms: \[([^\]]*)\]", report)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(audits) != 1 or set(map(str.strip, audits[0].split(","))) - allowed:
    raise SystemExit(f"Missing or unexpected axiom audit: {audits}")
PYTHON
```
