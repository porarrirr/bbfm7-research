#!/usr/bin/env bash
set -Eeuo pipefail
export LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0

if [[ "$(uname -s)" != Linux || "$#" != 1 ]]; then
  printf 'Usage on Linux: bash %s PATH_TO_COLAB_RESULTS\n' "$0" >&2
  exit 2
fi
results="$(cd "$1" && pwd)"
cd "$results"
test "$(cat job-exit.txt)" = 0
cmp build-order.txt completed.txt
test "$(cat source-commit.txt)" = 33934df738fbc5ac2d580f8aec299f827d765ecf
sha256sum -c exports.sha256
bwrap_path="$(command -v bwrap)"
"$bwrap_path" --ro-bind / / --dev /dev --proc /proc --unshare-all --die-with-parent -- /usr/bin/true
export COMPARATOR_BWRAP="$bwrap_path"
lean --version
work="$(mktemp -d "$results/comparator.XXXXXXXX")"
challenge=Swarm.Contributions.Results.BBFM7AuditChallenge
solution=Swarm.Contributions.Results.BBFM7AuditSolution
for module in "$challenge" "$solution"; do
  gzip -dc "exports/$module.ndjson.gz" > "$work/$module.ndjson"
done
(cd "$work" && sha256sum ./*.ndjson) > "$work/inputs.sha256"
cd "$work"
/usr/bin/time -v -o comparator.time.tsv lake comparator --paranoid --config="$results/comparator.json" \
  --challenge-from-export="$work/$challenge.ndjson" \
  --solution-from-export="$work/$solution.ndjson" 2>&1 | tee comparator.log
grep -Fq 'Your solution is okay!' comparator.log
printf 'Comparator passed. Log: %s/comparator.log\n' "$work"
