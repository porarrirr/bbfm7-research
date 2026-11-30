#!/usr/bin/env python3
"""Verify research contributions and report registered theorem endpoints."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONTRIBUTIONS = Path("Swarm/Contributions")
IDENTIFIER = r"[A-Za-z][A-Za-z0-9_]*"
DOTTED = rf"{IDENTIFIER}(\.{IDENTIFIER})*"
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|run_cmd|run_elab|run_tac|unsafe"
    r"|elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize"
    r"|by_elab|command_elab|term_elab|tactic_extension|implemented_by|extern|debug\.skipKernelTC)\b"
    r"|#(?:eval!?|reduce)\b|@\[\s*(?:init|tactic)\b"
    r"|\+native\b"
)


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def check_scope(base):
    merge_base = subprocess.check_output(
        ["git", "merge-base", base, "HEAD"], cwd=ROOT, text=True,
    ).strip()
    paths = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-status", "-z", merge_base, "HEAD"],
        cwd=ROOT,
    ).decode().split("\0")
    entries = iter(paths[:-1])
    for status, path in zip(entries, entries):
        if re.fullmatch(r"Swarm/Contributions/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean", path):
            if status != "A":
                raise SystemExit(f"Research PRs only add Lean modules: {path}")
        elif re.fullmatch(r"research/[A-Za-z0-9_]+/notes/[A-Za-z0-9_.-]+\.md", path):
            pass
        else:
            raise SystemExit(f"Protected path in research PR: {path}")
        if (ROOT / path).is_symlink():
            raise SystemExit(f"Symlinks are forbidden: {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="Enforce the research PR scope against this base commit")
    parser.add_argument("--source-only", action="store_true")
    args = parser.parse_args()
    if args.base:
        check_scope(args.base)
    problems = json.loads((ROOT / "research/problems.json").read_text())
    imports = {"Lean", "Lean.Util.CollectAxioms"}
    endpoints = []
    contributions = []
    for key, problem in sorted(problems.items()):
        module, target = problem["module"], problem["target"]
        if not re.fullmatch(IDENTIFIER, key) or not all(
            re.fullmatch(DOTTED, name) for name in (module, target)
        ):
            raise SystemExit(f"Invalid registration: {key}")
        imports.add(module)
        endpoints.append(f'  auditEndpoint env `{key} ``{target}')
    for path in sorted((ROOT / CONTRIBUTIONS).rglob("*.lean")):
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if path.is_symlink() or not re.fullmatch(DOTTED, module):
            raise SystemExit(f"Invalid module: {path}")
        match = FORBIDDEN.search(path.read_text())
        if match:
            raise SystemExit(f"Forbidden token {match[0]!r}: {path.relative_to(ROOT)}")
        imports.add(module)
        contributions.append(module)
    if args.source_only:
        print("Research source checks passed.")
        return
    audit = (ROOT / "Swarm/Audit.lean.in").read_text()
    run("lake", "build", "Swarm", *("+" + module for module in sorted(
        {problem["module"] for problem in problems.values()}
    )))
    if contributions:
        run("lake", "env", "leanchecker", *contributions)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Audit.lean"
        path.write_text(
            "".join(f"import {module}\n" for module in sorted(imports))
            + "\n" + audit + "\n" + "\n".join(endpoints) + "\n"
        )
        run("lake", "env", "lean", str(path))


if __name__ == "__main__":
    main()
