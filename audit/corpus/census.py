"""Recount a public progress snapshot or summarize unfiltered certify JSON reports."""

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from html import unescape
import json
from pathlib import Path
import re
import sys


# The classes of a row, the best first. A row is in the last one that fits its claim: `assumed` has an assumption
# registered by @[certilean_assumption], `initializers` takes runs of initializers as a hypothesis (`RUNS`), `premise` has
# other premises or is not classified by certify, and `left` has no certificate.
STATUSES = ("done", "assumed", "initializers", "premise", "left")
# What a claim with the field `initializersRun` asks. Certify lists it in that field, not among the premises.
RUNS = "the initializers of its once cells terminate"


@dataclass(frozen=True)
class Row:
    module: str
    name: str
    status: str
    reason: str = ""
    level3: bool = False
    labels: tuple = ()
    callees: tuple = ()
    fragment: str = ""
    source_reason: str = ""
    static_readback: str = ""


def site_rows(directory):
    """Read the generated HTML. Fail on missing groups, mixed releases or inconsistent counts."""
    index = (directory / "progress.html").read_text(encoding="utf-8")
    release = re.search(r'/CertiLean/commit/([0-9a-f]{40})', index)
    pages = sorted(set(re.findall(r'href="(progress-[\w.\-]+\.html)"', index)))
    if not release or not pages:
        raise ValueError("Missing progress index or release")
    print("Published release", release[1], "groups", len(pages))
    rows = []
    for page in pages:
        text = (directory / page).read_text(encoding="utf-8")
        if release[0] not in text:
            raise ValueError(f"Different release in {page}")
        group = []
        for module, size, body in re.findall(
                r'<details(?: open)?><summary><code>(.*?)</code>.*?% of ([\d,]+)</span></summary>'
                r'<ul class="fns">(.*?)</ul></details>', text, re.S):
            items = re.findall(r'<li class="(done|premise|left)"><code>(.*?)</code>(.*?)</li>', body, re.S)
            if len(items) != int(size.replace(",", "")):
                raise ValueError(f"Bad module count in {module}")
            for status, name, detail in items:
                reason = unescape(re.sub('<[^>]*>', '', detail)).strip()
                labels = ()
                if status == "premise" and reason != "unclassified":
                    labels = tuple(reason.split(", "))
                elif status == "left" and re.fullmatch(r'\w+(?: \+ \w+)*', reason):
                    labels = tuple(reason.split(" + "))
                group.append(Row(unescape(module), unescape(name), status, reason,
                                 status == "done" and reason.startswith("level 3"), labels))
        check_totals(text, group, page)
        rows.extend(group)
    check_totals(index, rows, "progress.html")
    return rows


def check_totals(text, rows, page):
    summary = re.search(r'<p class="overall-n">(.*?)</p>', text, re.S)
    counts = Counter(row.status for row in rows)
    actual = [counts["done"], counts["premise"], counts["left"]]
    if page == "progress.html":
        actual[1:1] = [len(rows), sum(row.level3 for row in rows)]
    if summary:
        numbers = re.findall(r"(?<=[( ])(\d[\d,]*)(?= of |, |\))", summary[1].replace("level 3", "total"))
        if rows and actual == [int(n.replace(",", "")) for n in numbers]:
            return
    raise ValueError(f"{page} summary disagrees with rows {actual}")


def stated_assumptions(entry):
    """The stated assumptions of every theorem of a certified function: of the claim that gives the verdict, of the
    other claims that the report lists, and of the theorems that it only names. In a report made before each claim had
    its own, the first of these fields has them all."""
    others = entry.get("listedClaims", []) + entry.get("otherAssumptions", [])
    return frozenset(name for claim in [entry] + others for name in claim.get("assumptions", []))


def conditions(claim):
    """What the claim `claim` of a report asks besides its assumptions, sorted: its premises, then `RUNS` when it has
    runs of initializers as a hypothesis. None when certify does not classify it."""
    if claim.get("claim") == "unclassified":
        return None
    return tuple(sorted(set(claim.get("premises", [])))) + ((RUNS,) if claim.get("initializersRun") else ())


def report_row(module, entry):
    """The row of a function. Its labels are all that the claim of its verdict asks, whatever its class."""
    name = entry["name"]
    if entry["status"] == "certified":
        asked = conditions(entry)
        assumptions = tuple(sorted(set(entry.get("assumptions", []))))
        labels = () if asked is None else asked + assumptions
        status = ("premise" if asked is None or set(asked) - {RUNS} else "initializers" if asked else
                  "assumed" if assumptions else "done")
        return Row(module, name, status, "unclassified" if asked is None else ", ".join(labels),
                   bool(entry.get("total")), labels, fragment=entry.get("fragment") or "",
                   source_reason=entry.get("totalReason") or "",
                   static_readback=entry.get("staticReadback") or "")
    if entry["status"] != "not certified":
        raise ValueError(f"Unexpected status for {module} {name}")
    nodes = entry["blockers"] or []
    labels = tuple(sorted({node["class"] for node in nodes}))
    targets = set()
    for node in nodes:
        if node["class"] in ("otherModuleCall", "externCall"):
            # Diagnostics.codeText renders a full application as "let x := name args".
            match = re.fullmatch(r'let .+? := ((?:«[^»]*»|[^«\s])+?) .+', node["node"])
            if not match:
                raise ValueError(f"Unrecognized call {node['node']}")
            targets.add((node["class"], match[1]))
    return Row(module, name, "left", entry["phase"] + ": " + entry["reason"],
               labels=labels, callees=tuple(sorted(targets)))


def module_entries(paths, *, require_counts=True):
    """Read each module once. Older census snapshots can omit both verdict counts."""
    seen = set()
    for path in sorted(paths):
        report = json.loads(path.read_bytes())
        module, entries = report["module"], report["functions"]
        if module in seen:
            raise ValueError(f"Duplicate report for {module}")
        seen.add(module)
        if require_counts or "certified" in report or "notCertified" in report:
            counts = Counter(entry["status"] for entry in entries)
            if (report.get("certified") != counts["certified"] or
                    report.get("notCertified") != counts["not certified"] or
                    counts["certified"] + counts["not certified"] != len(entries)):
                raise ValueError(f"incomplete report for {module}")
        yield module, entries
    if not seen:
        raise ValueError("No JSON reports found")


def report_rows(directory):
    rows = []
    scopes = Counter()
    reports = module_entries(directory.rglob("*.json"), require_counts=False)
    for count, (module, entries) in enumerate(reports, 1):
        for entry in entries:
            rows.append(report_row(module, entry))
            for field in ("phase", "level1Scope", "level3Scope"):
                if entry.get(field):
                    scopes[field, json.dumps(entry[field], sort_keys=True, ensure_ascii=False)] += 1
    print("Unfiltered reports", count)
    for (field, scope), n in scopes.most_common():
        print(field, n, scope)
    return rows


def summarize(rows, output):
    if len({(row.module, row.name) for row in rows}) != len(rows):
        raise ValueError("Duplicate function in a module")
    print("Functions", len(rows), dict(Counter(row.status for row in rows)))
    print("Lean source → C", sum(row.level3 for row in rows))
    print("Lean source → static C data", sum(bool(r.static_readback) for r in rows))
    gaps = Counter((r.fragment, r.source_reason) for r in rows
                   if r.status != "left" and not r.level3 and not r.static_readback)
    for (fragment, reason), n in gaps.most_common(10):
        print("Missing source proof", n, fragment or "unknown fragment", reason or "no diagnostic")
    for status in STATUSES:
        subset = [r for r in rows if r.status == status]
        print(status, "by number of distinct labels", sorted(Counter(len(r.labels) for r in subset).items()))
        counts = Counter(key for r in subset for key in r.labels)
        only = Counter(r.labels[0] for r in subset if len(r.labels) == 1)
        for key, n in counts.most_common():
            print(status, key, "listed", n, "sole label", only[key])
        for reason, n in Counter(r.reason for r in subset if r.reason).most_common(10):
            print(status, n, reason)
    calls = Counter(target for r in rows for target in r.callees)
    single = Counter(r.callees[0] for r in rows if len(r.labels) == len(r.callees) == 1)
    for target in sorted(calls, key=lambda k: (-single[k], -calls[k], k)):
        print(*target, "callers", calls[target], "sole listed target and class", single[target])
    if output:
        with output.open("x", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, dialect="excel-tab")
            writer.writerow(["module", "function", "status", "level3", "labels", "reason", "call targets",
                             "fragment", "totalReason", "staticReadback"])
            for r in sorted(rows, key=lambda r: (r.module, r.name)):
                writer.writerow([r.module, r.name, r.status, int(r.level3), " + ".join(r.labels),
                                 r.reason, ", ".join(name for _, name in r.callees),
                                 r.fragment, r.source_reason, r.static_readback])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--site", type=Path, help="gh-pages checkout")
    source.add_argument("--reports", type=Path, help="directory of --json --blockers reports")
    parser.add_argument("--tsv", type=Path, help="write every function to a new file")
    args = parser.parse_args()
    summarize(site_rows(args.site) if args.site else report_rows(args.reports), args.tsv)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        sys.exit(f"census: {error}")
