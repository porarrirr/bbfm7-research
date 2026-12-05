"""Build a private copy of Lean 4.36's exporter, not any proof modules."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected toolchain source: {path}")
    return data.decode()


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"Expected exactly one {old!r}")
    return text.replace(old, new)


if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 build-fast-export.py NEW_BUILD_DIR")
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=False)
prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
version = subprocess.check_output([prefix / "bin/lean", "--version"], text=True)
if "version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit(f"Unexpected Lean binary: {version}")
src = prefix / "src/lean"
writer = pinned(src / "LeanExport/Basic.lean",
                "2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa")
main = pinned(src / "LeanExport.lean",
              "ec95c53d108c5b014e7a53d6b88a4dbe41dc75c2e55102b2f8211268fcb94cf5")

# Split near the middle. Only machine-sized leaves use Nat.repr.
decimal = """private partial def decimal (n : Nat) : String := Id.run do
  if n < 1000000000000000000 then return toString n
  let k := n.log2 / 7
  let base := 10 ^ k
  let hi := decimal (n / base)
  let lo := decimal (n % base)
  return (hi.pushn '0' (k - lo.length)) ++ lo
"""
# Native Expr.eqv compares two applications by their function and argument.
# Use interned child IDs for that case, not a recursive equality traversal
# on each cache lookup. All other nodes retain the stock equality function.
cache_hash = """public structure CacheKey where
  expr : Expr

public instance : Hashable CacheKey where
  hash k := match k.expr with
    | .lit (.natVal n) => mixHash n.toUInt64 ((n % 1000000007).toUInt64)
    | e => e.hash
public instance : BEq CacheKey := { beq := fun a b => a.expr == b.expr }
"""
intern = """private def cacheId (e : Expr) : M Nat := do
  if let some id := (<- get).byPtr[Lean.Meta.Sym.ExprPtr.mk e]? then return id
  let id <- match e with
    | .app f a => do
      let key := (<- cacheId f, <- cacheId a)
      if let some id := (<- get).appIds[key]? then pure id else
        let id := 2 * (<- get).appIds.size
        modify fun s => {s with appIds := s.appIds.insert key id}
        pure id
    | _ => do
      let key := CacheKey.mk e
      if let some id := (<- get).otherIds[key]? then pure id else
        let id := 2 * (<- get).otherIds.size + 1
        modify fun s => {s with otherIds := s.otherIds.insert key id}
        pure id
  modify fun s => {s with byPtr := s.byPtr.insert {expr := e} id}
  return id
"""
writer = replace_once(writer, "namespace LeanExport\n",
                      "namespace LeanExport\n\n" + decimal + "\n" + cache_hash)
for old, new in [
    ("HashMap Expr Nat", "HashMap Nat Nat"),
    ("HashMap Expr Expr", "HashMap Nat Expr"),
    ("public structure State where", """public structure State where
  byPtr : HashMap Lean.Meta.Sym.ExprPtr Nat := {}
  appIds : HashMap (Prod Nat Nat) Nat := {}
  otherIds : HashMap CacheKey Nat := {}"""),
    ("def removeMData (e", intern + "\ndef removeMData (e"),
    ("  if let some x := (← get).noMDataExprs[e]?",
     "  let key <- cacheId e\n  if let some x := (← get).noMDataExprs[key]?"),
    ("noMDataExprs.insert e e'", "noMDataExprs.insert key e'"),
    ('getIdx e "ie"', 'getIdx (<- cacheId e) "ie"'),
    ("    let aux (e : Expr)", "    modify fun s => {s with byPtr := {}}\n    let aux (e : Expr)"),
]:
    writer = replace_once(writer, old, new)
writer = replace_once(writer, '("natVal", s!"{i}")', '("natVal", decimal i)')
main = replace_once(main, "import LeanExport.Basic\nimport LeanExport.Parse\n", "")
main = replace_once(main, "def main (args", "public def main (args")
(out / "FastExport.lean").write_text(writer + "\n" + main)
env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
subprocess.run([prefix / "bin/lean", "-c", "FastExport.c", "FastExport.lean"],
               cwd=out, env=env, check=True)
subprocess.run([prefix / "bin/leanc", "-O3", "-leanshared", "-o", "leanexport-fast",
                "FastExport.c", "-lleanshared", f"-Wl,-rpath,{prefix}/lib/lean"],
               cwd=out, env=env, check=True)
print(out / "leanexport-fast")
