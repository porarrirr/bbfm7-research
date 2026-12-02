# Reuse a verified pilot for adjacent coefficient windows

Run the [pilot driver](finite-cut-resume-driver.md) and keep the compiled
modules. This script emits only the comparison modules for a new interval.
It reuses the nearest preceding checkpoint and proves the representation
of any short prefix advanced from it with `next_rep`. The windows can be
compiled separately. The result module proves that they cover the entire
requested interval.

For the macOS row-1152 pilot with stride 144, the commands below reproduce
the new lower gap and the interval before the isolated row.
Here `work` and the verifier are from the pilot driver.

```sh
notes=research/BBFM7/notes/finite-cut-resume-reuse.md
awk '/^```python$/{on=1;next} on && /^```$/{exit} on' "$notes" > "$work/fill.py"
for request in '948 1023 32' '1024 1024 1' '1025 1151 48'; do
  read -r first last window <<< "$request"
  out="$work/fill-$first-$last"
  python3 "$work/fill.py" "$work/m1152" "$out" "$first" "$last" 4607 4167 "$window"
  for artifact in "$work/m1152/"*.olean; do
    ln -s "$artifact" "$out/"
  done
  bash "$work/verify.sh" "$out" 14500
done
```

For the new block through row 1280, first build the checkpoint-only part of
the 96-row pilot. Then check four 32-row windows from those states.
`generate.py` and `verify.sh` are from the pilot driver.

```sh
pilot="$work/m1280"
out="$work/fill-1153-1280"
"$work/python/bin/python" "$work/generate.py" "$pilot" 1153 1280 5119 4817 96
awk '/M[0-9]+$/' "$pilot/build-order.txt" > "$pilot/checkpoints.txt"
mv "$pilot/checkpoints.txt" "$pilot/build-order.txt"
bash "$work/verify.sh" "$pilot" 12000
python3 "$work/fill.py" "$pilot" "$out" 1153 1280 5119 4817 32
for artifact in "$pilot/"*.olean; do
  ln -s "$artifact" "$out/"
done
bash "$work/verify.sh" "$out" 12000
```

Join the result with the compiled `FiniteThrough1152CutoffAudit` module.
Set `LEAN_PATH` to include the two pilot directories, the lower proof
directory, its imported dependencies and `$(lake env printenv LEAN_PATH)`.
Build this module with `lean -j1 -M6144 -DwarningAsError=true -o
FiniteThrough1280.olean FiniteThrough1280.lean` and replay it with
`leanchecker FiniteThrough1280`.

```lean
import FiniteThrough1152CutoffAudit
import BBFM7ResumeFill1153To1280Result

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

theorem sourceFiniteThrough1280 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1280)
    (hk : 1 ≤ k) (hregion : m < 512 ∨ k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hlo : m ≤ 1152
  · exact sourceFiniteThrough1152 m k hm hlo hk hregion
  exact p1153To1280FillSource m k (by omega) hhi hk (hregion.resolve_left (by omega))

theorem finiteInteriorThrough1280 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1280)
    (hk : 2 ≤ k) (_hinterior : k + 1 < BinaryResearch.center (2*m))
    (hregion : m < 512 ∨ k < Swarm.BBFM7.TerminalCutAudit.finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  sourceFiniteThrough1280 m k hm hhi (by omega) (by rwa [assemblyCutoff_eq])

#print axioms finiteInteriorThrough1280
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
```

```python
"""Check a new row interval using checkpoints from a completed pilot."""
from pathlib import Path
import argparse

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("pilot", type=Path)
parser.add_argument("out", type=Path)
parser.add_argument("first", type=int)
parser.add_argument("last", type=int)
parser.add_argument("p", type=int)
parser.add_argument("digits", type=int)
parser.add_argument("window", type=int)
args = parser.parse_args()
if not (1 < args.first <= args.last and min(args.p, args.digits, args.window) > 0):
    parser.error("require 1 < first ≤ last and positive p, digits and window")
pilot_modules = args.pilot.joinpath("build-order.txt").read_text().splitlines()
first_state = pilot_modules[0]
pilot_name = first_state.rsplit("M", 1)[0]
pilot_interval = pilot_name.removeprefix("BBFM7Resume")
pilot_last = int(pilot_interval.split("To", 1)[1])
depth, pilot_stem = pilot_last.bit_length(), f"p{pilot_interval}"
checkpoint_rows = [
    int(name.rsplit("M", 1)[1]) for name in pilot_modules if name.startswith(pilot_name + "M")
]
if not checkpoint_rows or min(checkpoint_rows) >= args.first or args.last > pilot_last:
    parser.error("the pilot must supply a checkpoint before the first row and cover the last row")
out = args.out
out.mkdir(parents=True, exist_ok=True)
stem = f"p{args.first}To{args.last}Fill"
prefix = f"BBFM7ResumeFill{args.first}To{args.last}"
section = """noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
"""
close = "end Swarm.BBFM7.LazyCarry.BitReplay.Resume\n"
modules = []
ends = []
lo = args.first - 1
while lo < args.last:
    base = max(row for row in checkpoint_rows if row <= lo)
    hi = min([args.last, lo + args.window]
             + [row for row in checkpoint_rows if row > lo])
    module = f"{prefix}M{hi}"
    state, rep = f"{pilot_stem}State{base}", f"{pilot_stem}Rep{base}"
    start = ""
    p, n = args.p, args.digits
    if base != lo:
        start = f"""def {stem}State{lo} : State := next {p} {n} {lo-base} {base} {state}
theorem {stem}Rep{lo} : {stem}State{lo}.Rep {p} {n} {lo} {depth} :=
  next_rep {rep} (by decide)
"""
        state, rep = f"{stem}State{lo}", f"{stem}Rep{lo}"
    source = f"""import {pilot_name}M{base}
{section}
{start}
theorem {stem}Cert{hi} : replayBelow finiteCut {p} {n} {hi-lo} {lo}
      {state}.mass {state}.value = true := by
  decide +kernel
theorem {stem}Source{hi} (m k : ℕ) (hlo : {lo} < m) (hhi : m ≤ {hi})
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound {rep} (by decide) {stem}Cert{hi} m k hlo hhi hk hcut
#print axioms {stem}Source{hi}
{close}"""
    out.joinpath(f"{module}.lean").write_text(source)
    modules.append(module)
    ends.append(hi)
    lo = hi

module = f"{prefix}Result"
imports = "\n".join(f"import {m}" for m in modules)
branches = "".join(
    f"  by_cases h{hi} : m ≤ {hi}\n"
    f"  · exact {stem}Source{hi} m k (by omega) h{hi} hk hcut\n"
    for hi in ends[:-1]
)
source = f"""{imports}
{section}
theorem {stem}Source (m k : ℕ) (hlo : {args.first} ≤ m) (hhi : m ≤ {args.last})
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
{branches}  exact {stem}Source{args.last} m k (by omega) hhi hk hcut
#print axioms {stem}Source
{close}"""
out.joinpath(f"{module}.lean").write_text(source)
out.joinpath("build-order.txt").write_text("\n".join(modules + [module]) + "\n")
```
