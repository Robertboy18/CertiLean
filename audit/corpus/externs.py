"""Rank modules by callers of selected externs, or compare two sets of certify reports claim by claim."""

import argparse
import csv
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from census import STATUSES, Row, conditions, report_row, stated_assumptions


@dataclass(frozen=True)
class Report:
    """What a certify report says of one function: its census row, the premises of each claim by
    theorem name, with the runs of initializers that it assumes (`census.conditions`, None when certify
    does not classify the claim), the roles of each claim by theorem name, the claim that the row reads,
    the assumptions of all its claims, and the texts of its scopes and domains, with those of its nested
    claims and what each claim assumes about the runs of closures."""
    row: Row
    claims: dict
    roles: dict
    reported: str
    assumptions: frozenset
    texts: dict


def asked(claim):
    """The conditions of a claim of a report as a set (`census.conditions`), None when it is not classified."""
    found = conditions(claim)
    return None if found is None else frozenset(found)


def report(module, entry):
    row = report_row(module, entry)
    if entry["status"] != "certified":
        return Report(row, {}, {}, "", frozenset(), {})
    theorems = entry["theorems"]
    named = [(role, entry[role]) for role in ("total", "returnsValue", "warmTotal") if entry.get(role)]
    claims = {name: frozenset() for name in theorems + [name for _, name in named]}
    roles = {name: set() for name in claims}
    for role, name in [(entry.get("certificate", "refines"), theorems[0])] + named:
        roles[name].add(role)
    texts = {field: entry.get(field) for field in ("level1Scope", "level3Scope", "reachedScope", "domains")}
    nested = [(field, entry[field + "Claim"]) for field in ("cold", "initial", "reachedInitial")
              if field + "Claim" in entry]
    for role, claim in nested + [(claim["role"], claim) for claim in entry.get("listedClaims", [])]:
        name = claim["theorem"]
        claims[name] = asked(claim)
        roles.setdefault(name, set()).add(role)
        texts.update({f"{role} {name} {field}": text for field, text in claim.items()
                      if field.lower().endswith("scope") or field == "domains"})
    # What each claim assumes about the runs of the functions of closures is for a reader to judge.
    texts.update({f"closures run of {claim['theorem']}": (claim["arguments"], claim["built"])
                  for claim in entry.get("closuresRun", [])})
    # A report made before it named the claim of its verdict has the premises of the claim at the reached memories or
    # under a stated assumption when there is one, which it lists after the principal claim it comes from.
    reported = entry.get("reported") or next(
        (name for name in theorems[1:2] if name.startswith(theorems[0] + "_")
         and name.endswith(("_reached", "_assumed"))), theorems[0])
    claims[reported] = asked(entry)
    return Report(row, claims, roles, reported, stated_assumptions(entry), texts)


def reports(directory, names):
    """Use the census classification, counting a declaration only once per extern."""
    modules = {}
    for path in sorted(directory.glob("*.json")):
        doc = json.loads(path.read_bytes())
        module = doc["module"]
        if module in modules:
            raise ValueError(f"duplicate report for {module}")
        rows = modules[module] = {}
        if len(doc["functions"]) != doc["certified"] + doc["notCertified"]:
            raise ValueError(f"incomplete report for {module}")
        for entry in doc["functions"]:
            name = entry["name"]
            if names is not None and (module, name) not in names:
                continue
            if name in rows:
                raise ValueError(f"duplicate function {module} {name}")
            rows[name] = report(module, entry)
    if not modules:
        raise ValueError(f"no reports in {directory}")
    return modules


def summary(rows, targets):
    """Return green, conditional, red, affected functions and blocker totals by extern."""
    counts, calls = Counter(), Counter()
    for row in (found.row for found in rows.values()):
        counts[row.status] += 1
        externs = {n for c, n in row.callees if c == "externCall" and (not targets or n in targets)}
        counts["affected"] += bool(externs)
        calls.update(externs)
    conditional = counts["premise"] + counts["initializers"] + counts["assumed"]
    return (counts["done"], conditional, counts["left"], counts["affected"]), calls


ORDER = {status: rank for rank, status in enumerate(reversed(STATUSES))}


def new_assumptions(a, b, allowed):
    """The assumptions of the report `b` of a function that the report `a` does not have, in two
    lists: those that count as regressions, and those that do not. The second list has every one of
    a function that had no claim, and those in `allowed` where the claim that the row reads lost a
    premise and the verdict did not fall: there the assumption takes the place of the premise."""
    added = sorted(b.assumptions - a.assumptions)
    if a.row.status == "left":
        return [], added
    old, new = a.claims[a.reported], b.claims.get(b.reported)
    replaces = old is not None and new is not None and old - new and ORDER[a.row.status] <= ORDER[b.row.status]
    accepted = [name for name in added if replaces and name in allowed]
    return [name for name in added if name not in accepted], accepted


def regressions(a, b, allowed=frozenset()):
    """What the report `b` of a function says less than the report `a`: a lower verdict, a claim that
    is gone or lost a role, a claim with a new premise, or a new assumption (`new_assumptions`)."""
    if a.row.status == "left":
        return []
    found = []
    if ORDER[a.row.status] > ORDER[b.row.status]:
        found.append(f"verdict {a.row.status} -> {b.row.status}")
    found += [f"lost claim {name}" for name in sorted(a.claims.keys() - b.claims.keys())]
    common = sorted(a.claims.keys() & b.claims.keys())
    for name in common:
        if a.roles[name] - b.roles[name]:
            found.append(f"changed role of {name}: {', '.join(sorted(a.roles[name]))} -> "
                         f"{', '.join(sorted(b.roles[name])) or 'none'}")
    pairs = [(name, a.claims[name], b.claims[name]) for name in common]
    if a.reported != b.reported and b.reported:
        pairs.append((b.reported, a.claims[a.reported], b.claims[b.reported]))
    for name, old, new in pairs:
        if old is None:
            continue
        if new is None:
            found.append(f"unclassified claim {name}")
        else:
            found += [f"new premise of {name}: {premise}" for premise in sorted(new - old)]
    return found + [f"new assumption {name}" for name in new_assumptions(a, b, allowed)[0]]


def reviews(a, b, allowed=frozenset()):
    """The changes between the reports `a` and `b` of a function that are no regressions by rule but
    that a reader must judge: new assumptions, new roles of a claim, changed scopes and domains, and
    changed hypotheses on the runs of closures."""
    found = [f"new assumption {name}" for name in new_assumptions(a, b, allowed)[1]]
    for name in sorted(a.roles.keys() & b.roles.keys()):
        found += [f"new role of {name}: {role}" for role in sorted(b.roles[name] - a.roles[name])]
    if a.texts and b.texts:
        for field in sorted(a.texts.keys() | b.texts.keys()):
            old, new = a.texts.get(field), b.texts.get(field)
            if old != new:
                found.append(f"{field} {old} -> {new}")
    return found


def compare(before, after, targets, allowed=frozenset()):
    """Reject lost names and every regression of a function (`regressions`), even if totals improve.
    Print each change that a reader must judge (`reviews`)."""
    if before.keys() != after.keys():
        raise ValueError(f"different module lists {before.keys() ^ after.keys()}")
    lost, changed = [], 0
    for module, old in before.items():
        new = after[module]
        if old.keys() != new.keys():
            raise ValueError(f"{module} has different names {old.keys() ^ new.keys()}")
        for name, a in old.items():
            lost += [(module, name, found) for found in regressions(a, new[name], allowed)]
            for found in reviews(a, new[name], allowed):
                changed += 1
                print("review", module, name, found)
        left, calls = summary(old, targets)
        right, remaining = summary(new, targets)
        print(module, *left, "->", *right, dict(sorted((calls - remaining).items())))
    if lost:
        raise ValueError(f"{len(lost)} regressions\n" + "\n".join(map(" ".join, lost)))
    print("Compared", sum(map(len, before.values())), "functions, 0 regressions,", changed, "changes to review")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path, nargs="?")
    parser.add_argument("--names", type=Path, help="restrict to a census.py TSV")
    parser.add_argument("--extern", nargs="+", help="Lean names, default all externs")
    parser.add_argument("--allow-assumption", action="append", default=[], metavar="NAME",
                        help="accept this new assumption where it takes the place of a premise")
    args = parser.parse_args()
    names = None
    if args.names:
        with args.names.open(encoding="utf-8", newline="") as data:
            names = {(row["module"], row["function"]) for row in csv.DictReader(data, dialect="excel-tab")}
    targets = set(args.extern or [])
    before = reports(args.before, names)
    if args.after:
        compare(before, reports(args.after, names), targets, frozenset(args.allow_assumption))
    else:
        ranks = {m: summary(rows, targets)[0][-1] for m, rows in before.items()}
        for module in sorted(ranks, key=lambda m: (-ranks[m], m)):
            if ranks[module]:
                print(module, ranks[module])


if __name__ == "__main__":
    main()
