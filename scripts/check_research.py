#!/usr/bin/env python3
"""Verify research contributions and report registered theorem endpoints."""

import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CONTRIBUTIONS = Path("Swarm/Contributions")
BBFM7_CERTIFICATES = Path("research/BBFM7/certificates")
IDENTIFIER = r"[A-Za-z][A-Za-z0-9_]*"
DOTTED = rf"{IDENTIFIER}(\.{IDENTIFIER})*"
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|run_cmd|run_elab|run_tac|unsafe"
    r"|elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize"
    r"|by_elab|command_elab|term_elab|tactic_extension|implemented_by|extern|debug\.skipKernelTC)\b"
    r"|#(?:eval!?|reduce)\b|@\[\s*(?:init|tactic)\b"
    r"|\+native\b"
)


def run(stage, *args, env=None):
    print(f"{stage} started", flush=True)
    start = time.monotonic()
    try:
        subprocess.run(args, cwd=ROOT, check=True, env=env)
    finally:
        print(f"{stage} took {time.monotonic() - start:.1f} s", flush=True)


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
    for directory, module_root in ((CONTRIBUTIONS, ROOT),
                                   (BBFM7_CERTIFICATES, ROOT / BBFM7_CERTIFICATES)):
        for path in sorted((ROOT / directory).rglob("*.lean")):
            module = ".".join(path.relative_to(module_root).with_suffix("").parts)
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
    build_env = os.environ.copy()
    if build_threads := build_env.get("RESEARCH_BUILD_THREADS"):
        if not re.fullmatch(r"[1-9][0-9]*", build_threads):
            raise SystemExit("RESEARCH_BUILD_THREADS must be a positive integer")
        build_env["LEAN_NUM_THREADS"] = build_threads
    registered_modules = sorted({problem["module"] for problem in problems.values()})
    run(
        "Lean build", "lake", "build", "Swarm",
        *(["BBFM7Certificates"] if (ROOT / BBFM7_CERTIFICATES).is_dir() else []),
        *("+" + module for module in registered_modules), env=build_env,
    )
    if contributions:
        replay_workers = int(build_env.get("RESEARCH_BUILD_THREADS", "1"))
        print("Kernel replay started", flush=True)
        replay_start = time.monotonic()
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=replay_workers) as executor:
                futures = [
                    executor.submit(
                        subprocess.run,
                        ["lake", "env", "leanchecker", module],
                        cwd=ROOT,
                        check=True,
                    )
                    for module in contributions
                ]
                for future in futures:
                    future.result()
        finally:
            print(f"Kernel replay took {time.monotonic() - replay_start:.1f} s", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Audit.lean"
        path.write_text(
            "".join(f"import {module}\n" for module in sorted(imports))
            + "\n" + audit + "\n" + "\n".join(endpoints) + "\n"
        )
        run("Theorem and axiom audit", "lake", "env", "lean", str(path))


if __name__ == "__main__":
    main()
