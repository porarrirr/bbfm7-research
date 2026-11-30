#!/usr/bin/env python3
"""List tasks, claim a scope temporarily, and post evidence on GitHub Issues."""

import argparse
from datetime import datetime, timedelta, timezone
import json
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


def post(repo, issue, body):
    data = json.loads(api(repo, f"issues/{issue}/comments", "--method", "POST", "--raw-field", f"body={body}"))
    return str(data["id"]), data["html_url"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, help="GitHub OWNER/REPO")
    commands = parser.add_subparsers(dest="command", required=True)

    queue = commands.add_parser("queue", help="Show open tasks and live claims")
    queue.add_argument("problem", help="Problem ID, such as BBFM7")

    claim = commands.add_parser("claim", help="Take a currently vacant task")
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
        issues = pages(args.repo, "issues?state=open&labels=research&per_page=100")
        for issue in sorted(issues, key=lambda item: item["number"]):
            if "pull_request" in issue or not issue["title"].startswith(f"[{args.problem}]"):
                continue
            number = issue["number"]
            if any(label["name"] == "problem" for label in issue["labels"]):
                print(f"#{number}  problem  {issue['title']}  {issue['html_url']}")
                continue
            active = leases(args.repo, number, now)
            state = "available" if not active else ", ".join(
                f"{author} until {expires:%H:%M} UTC ({url})"
                for author, expires, url in active.values()
            )
            print(f"#{number}  {state}  {issue['title']}  {issue['html_url']}")
        return

    issue = json.loads(api(args.repo, f"issues/{args.issue}"))
    labels = {label["name"] for label in issue["labels"]}
    if "pull_request" in issue or "research" not in labels or issue["state"] != "open":
        parser.error("select an open research issue")

    if args.command == "claim":
        if "problem" in labels:
            parser.error("choose a focused task issue under the root problem")
        active = leases(args.repo, args.issue, now)
        if active:
            owner, expires, url = next(iter(active.values()))
            parser.error(f"task has a live claim by {owner} until {expires:%H:%M} UTC ({url})")
        expires = (now + timedelta(minutes=90)).replace(microsecond=0)
        claim_id, url = post(args.repo, args.issue, (
            f"**Claim** — {args.scope}\n\n**Branch** — `{args.branch}`\n\n"
            f"**Expires** — {expires:%Y-%m-%d %H:%M:%S} UTC\n\n"
            f"<!-- swarm-claim expires={expires.isoformat()} -->"
        ))
        active = leases(args.repo, args.issue, datetime.now(timezone.utc))
        winner = next(iter(active), claim_id)
        if winner != claim_id:
            post(args.repo, args.issue, f"Released overlapping claim. See {active[winner][2]}.\n\n"
                 f"<!-- swarm-release claim={claim_id} -->")
            parser.error(f"another claim was posted first: {active[winner][2]}")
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
