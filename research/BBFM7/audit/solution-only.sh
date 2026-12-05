#!/usr/bin/env bash
# Run in the verified post-restore environment (checkpoint lib first in LEAN_PATH).
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "Usage: bash solution-only.sh PATH_TO_FAST_EXPORT NEW_OUTPUT_DIR" >&2
  exit 2
fi
export LEAN_NUM_THREADS=1
exporter=$1
out=$2
module=Swarm.Contributions.Results.BBFM7AuditSolution
checkpoint_lib=${LEAN_PATH%%:*}
test -x "$exporter"
test -f "$checkpoint_lib/Swarm/Contributions/Results/BBFM7AuditSolution.olean"
mkdir "$out"
trap 'printf "%s\n" "$?" > "$out/export-exit.txt"' EXIT
roots=(Quot Quot.mk Quot.lift Quot.ind BBFM7PaperAudit.paperConjecture7_proved
       propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
       Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
       Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
       String.mk Char optParam autoParam semiOutParam outParam)
archive="$out/$module.ndjson.gz"
date -u +%FT%TZ > "$out/export-start.utc"
"$exporter" "$module" -- "${roots[@]}" 2>"$out/export.stderr" | gzip -1 > "$archive.partial"
date -u +%FT%TZ > "$out/export-compressed.utc"
gzip -t "$archive.partial"
mv "$archive.partial" "$archive"
