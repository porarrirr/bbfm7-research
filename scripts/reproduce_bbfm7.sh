#!/usr/bin/env bash
# Run from the integrated repository root with the pinned Lake packages available.
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo"
manifest="$repo/research/BBFM7/source-manifest.tsv"
run="$(mktemp -d "${TMPDIR:-/tmp}/bbfm7-final.XXXXXXXX")"
mkdir -p "$run/src" "$run/lib" "$run/logs"
printf 'Verification directory %s\n' "$run"

python3 - "$repo" "$run/src" "$manifest" <<'PY'
from hashlib import sha1, sha256
from pathlib import Path
from shutil import copyfile
import sys

repo, src, manifest = map(Path, sys.argv[1:])
for line in manifest.read_text().splitlines():
    module, origin, expected = line.split('\t')
    rel = Path(module.replace('.', '/') + '.lean')
    if origin == 'generated':
        source = repo / 'research/BBFM7/certificates' / rel
        actual = sha256(source.read_bytes()).hexdigest()
    else:
        source = repo / rel
        data = source.read_bytes()
        actual = sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
    (src / rel).parent.mkdir(parents=True, exist_ok=True)
    copyfile(source, src / rel)
    if actual != expected:
        raise SystemExit(f'Unexpected source hash for {module}: {actual}')
PY

prefix=Swarm.Contributions.Results.BBFM7
challenge="${prefix}AuditChallenge"
endpoints=("$prefix" "${prefix}AuditPaperStatement" "$challenge" "${prefix}AuditSolution")
for module in "${endpoints[@]}"; do
  rel="${module//.//}.lean"
  src_root="$repo"
  # Challenge declares the reference axiom; it must stay out of the proof library.
  [[ "$module" != "$challenge" ]] || src_root="$repo/research/BBFM7/audit"
  mkdir -p "$run/src/$(dirname "$rel")"
  cp "$src_root/$rel" "$run/src/$rel"
done
if [[ "${1:-}" == --stage-only ]]; then
  exit 0
fi

unset LEAN_PATH LEAN_SRC_PATH
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS=1
[[ "$ELAN_TOOLCHAIN" == leanprover/lean4:v4.36.0 ]]
[[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
lean --version
export LEAN_PATH="$run/lib:$(lake env printenv LEAN_PATH)"
memory="${BBFM7_MEMORY_MB:-47500}"

build_and_replay() {
  local module="$1" module_file="${1//.//}"
  local output="$run/lib/$module_file.olean"
  local -a flags=(-j1 "-M$memory")
  [[ "$module" == BBFM.* ]] || flags+=(-DwarningAsError=true)
  if [[ "$module" =~ ^Swarm\.Contributions\.BBFM7CentralSharedTilt[0-9]+$ || "$module" =~ ^BBFM7Resume2047To2047Edge(1056|1152|1824|1920|2016|2046)$ ]]; then
    flags+=(-DElab.async=false)
  fi
  mkdir -p "$(dirname "$output")"
  printf '%s\n' "$module"
  (set -x; time lean "${flags[@]}" -o "$output" "$module_file.lean") \
    >"$run/logs/$module.build.log" 2>&1 || {
      cat "$run/logs/$module.build.log"
      return 1
    }
  [[ "$module" != "$challenge" ]] || return 0
  (set -x; time leanchecker --verbose "$module") \
    >"$run/logs/$module.replay.log" 2>&1 || {
      cat "$run/logs/$module.replay.log"
      return 1
    }
}

cd "$run/src"
while IFS=$'\t' read -r module origin digest; do
  build_and_replay "$module"
done < "$manifest"
for module in "${endpoints[@]}"; do
  build_and_replay "$module"
done

cat > BBFM7IntegratedAudit.lean <<'LEAN'
import Swarm.Contributions.Results.BBFM7AuditSolution

#check Swarm.Results.BBFM7.proof
#print axioms Swarm.Results.BBFM7.proof
#check (BBFM7PaperAudit.paperConjecture7_proved : BBFM7PaperAudit.PaperConjecture7)
#print axioms BBFM7PaperAudit.paperConjecture7_proved
LEAN
lean -j1 "-M$memory" -DwarningAsError=true BBFM7IntegratedAudit.lean | tee "$run/logs/axiom-audit.log"
rg -Fx "'Swarm.Results.BBFM7.proof' depends on axioms: [propext, Classical.choice, Quot.sound]" "$run/logs/axiom-audit.log"
rg -Fx "'BBFM7PaperAudit.paperConjecture7_proved' depends on axioms: [propext, Classical.choice, Quot.sound]" "$run/logs/axiom-audit.log"
