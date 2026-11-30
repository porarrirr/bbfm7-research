#!/usr/bin/env python3
"""List unresolved tasks, record parallel attempts, and post research evidence."""

import argparse
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import re
import subprocess

CLAIM = re.compile(r"<!-- swarm-claim expires=(\S+) -->\Z")
RELEASE = re.compile(r"<!-- swarm-release claim=(\d+) -->\Z")


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def api(repo, path, *args):
    return gh("api", f"repos/{repo}/{path}", *args)


def pages(repo, path):
    return [
        item
        for page in json.loads(api(repo, path, "--paginate", "--slurp"))
        for item in page
    ]


def leases(repo, issue, now):
    active = {}
    for comment in pages(repo, f"issues/{issue}/comments?per_page=100"):
        body = comment["body"].rstrip()
        author = comment["user"]["login"]
        claim = CLAIM.search(body)
        if claim:
            try:
                expires = datetime.fromisoformat(claim[1])
            except ValueError:
                continue
            if not expires.tzinfo:
                continue
            posted = datetime.fromisoformat(comment["created_at"].replace("Z", "+00:00"))
            expires = min(expires, posted + timedelta(minutes=90))
            if expires <= now:
                continue
            active[str(comment["id"])] = (author, expires, comment["html_url"])
        release = RELEASE.search(body)
        if release and release[1] in active and active[release[1]][0] == author:
            del active[release[1]]
    return active


def problem_prefix(title):
    match = re.match(r"^(\[[A-Za-z][A-Za-z0-9_]*\])", title)
    return match[1] if match else None


def resolved_problem(repo, prefix):
    if not prefix:
        return False
    registry = Path(__file__).resolve().parents[1] / "research/problems.json"
    problem_id = prefix[1:-1]
    problem = json.loads(registry.read_text()).get(problem_id)
    if not problem:
        return False
    root = json.loads(api(repo, f"issues/{problem['issue']}"))
    if root["state"] != "closed" or root.get("state_reason") != "completed":
        return False
    parent = "Swarm/Contributions"
    entries = json.loads(api(repo, f"contents/{parent}?ref=main"))
    if not any(entry["name"] == "Results" and entry["type"] == "dir" for entry in entries):
        return False
    results = json.loads(api(repo, f"contents/{parent}/Results?ref=main"))
    return any(entry["name"] == f"{problem_id}.lean" and entry["type"] == "file"
               for entry in results)


def post(repo, issue, body):
    data = json.loads(api(repo, f"issues/{issue}/comments", "--method", "POST", "--raw-field", f"body={body}"))
    return str(data["id"]), data["html_url"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, help="GitHub OWNER/REPO")
    commands = parser.add_subparsers(dest="command", required=True)

    queue = commands.add_parser("queue", help="Show open tasks and live claims")
    queue.add_argument("problem", help="Problem ID, such as BBFM7")

    claim = commands.add_parser("claim", help="Record a parallel attempt on an unresolved issue")
    claim.add_argument("issue", type=int)
    claim.add_argument("--scope", required=True)
    claim.add_argument("--branch", required=True)

    report = commands.add_parser("report", help="Post a structured research update")
    report.add_argument("issue", type=int)
    report.add_argument("--status", required=True, choices=[
        "hypothesis", "computation", "CI passed", "blocked", "released"
    ])
    report.add_argument("--delta", required=True)
    report.add_argument("--evidence", required=True)
    report.add_argument("--next", required=True)
    report.add_argument("--release", type=int, help="ID printed by claim")

    args = parser.parse_args()
    now = datetime.now(timezone.utc)
    if args.command == "queue":
        prefix = f"[{args.problem}]"
        if resolved_problem(args.repo, prefix):
            print(f"{args.problem}: resolved")
            return
        issues = pages(args.repo, "issues?state=open&labels=research&per_page=100")
        for issue in sorted(issues, key=lambda item: item["number"]):
            if "pull_request" in issue or problem_prefix(issue["title"]) != prefix:
                continue
            number = issue["number"]
            active = leases(args.repo, number, now)
            attempts = ", ".join(
                f"{author} until {expires:%Y-%m-%d %H:%M} UTC ({url})"
                for author, expires, url in active.values()
            )
            label = "problem" if any(label["name"] == "problem" for label in issue["labels"]) else "task"
            print(f"#{number}  {label}, {len(active)} active  {issue['title']}  {issue['html_url']}")
            if attempts:
                print(f"  {attempts}")
        return

    issue = json.loads(api(args.repo, f"issues/{args.issue}"))
    labels = {label["name"] for label in issue["labels"]}
    if "pull_request" in issue or "research" not in labels or issue["state"] != "open":
        parser.error("select an open research issue")

    if args.command == "claim":
        if resolved_problem(args.repo, problem_prefix(issue["title"])):
            parser.error("the parent problem is resolved")
        expires = (now + timedelta(minutes=90)).replace(microsecond=0)
        claim_id, url = post(args.repo, args.issue, (
            f"**Claim** — {args.scope}\n\n**Branch** — `{args.branch}`\n\n"
            f"**Expires** — {expires:%Y-%m-%d %H:%M:%S} UTC\n\n"
            f"<!-- swarm-claim expires={expires.isoformat()} -->"
        ))
        print(f"Claim {claim_id}: {url}")
        return

    body = (
        f"- **Status** — {args.status}\n"
        f"- **Delta** — {args.delta}\n"
        f"- **Evidence** — {args.evidence}\n"
        f"- **Next** — {args.next}"
    )
    if args.release is not None:
        claim_id = str(args.release)
        active = leases(args.repo, args.issue, now)
        login = json.loads(gh("api", "user"))["login"]
        if claim_id not in active or active[claim_id][0] != login:
            parser.error("--release must reference your live claim on this issue")
        body += f"\n\n<!-- swarm-release claim={claim_id} -->"
    _, url = post(args.repo, args.issue, body)
    print(url)


if __name__ == "__main__":
    main()
