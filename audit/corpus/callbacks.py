"""Which functions have a claim that asks of their callbacks only that they are certified?

    python3 audit/corpus/callbacks.py census
    python3 audit/corpus/callbacks.py census --next lists
    python3 audit/corpus/callbacks.py census needed/* --tsv callbacks.tsv

reads the reports of `certify --json --blockers` in the directories, one DIR/<Module>.json for each module as
scripts/run_census.py writes them, and counts the certified functions whose reported claim has a premise on the runs
of the closures of the caller. For each of them the field `worlds` can have a claim without that premise,
`callbacksClaim`, over every closed set of certified functions of the program (docs/TRUST.md). This claim can ask that
the set has some functions, `callbacksNeeds`. There is such a set when each of them has a certificate with a claim of
this form and a theorem `member`, and so has each function that these need, to the end. They may need each other. This
is the theorem `World.exists_closed` (CertiLean/EndToEnd/Closing/Closure/EveryWorld.lean), for every program that has
an initial memory and contains the C files of all these certificates.

The kinds of a function, by what its claim still asks beside certificates:

* `certified`: the membership requirements close. All listed premises and domains still apply. The program must
  contain the certified C files, closed terms must already be stored, and applications must be complete with at most
  16 arguments including captures. Each callback must satisfy its own memory conditions;
* `program`: a closed term, of it or of a function that it needs, has the contents that the program computes. After
  code without a certificate the objects that such terms reach have to be the same as before;
* `domain`: such a closed term reaches only closures of functions of the set, which certify does not show;
* `needs`: a function that it needs, directly or not, has no such certificate;
* `none`: it has no claim over every closed set.

A needed function is often one that the compiler makes, as `f._boxed` or `f._lam_0`. The report of its module has
only its name, in `auxiliaries`. And certify does not look for the claim of a function that applies no closures, unless
it runs with `--members`. `--next DIR` writes the needed functions that no report decides, for one of these two
reasons, to DIR/<Module>.txt. Then

    lake exe certify --json --blockers --members --functions DIR/<Module>.txt <Module> > needed/1/<Module>.json

certifies them, in a new directory for each round, since a module can have several of these reports. They can need
further functions, so repeat this with all directories until there is no list. Until then a function that needs one
of them is counted under `needs`.
"""

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys

KINDS = ("certified", "program", "domain", "needs", "none")
OWN = {"none": "certified", "program": "program", "domain": "domain"}
"""What the field `closedTerms` says of a claim that needs no other function."""
STEP = "claim over all worlds"
"""The step in `notAdded` when certify could not add the claims over sets of certified functions."""
NOT_TRIED = "certify looks for its claim over sets of certified functions only with --members"


@dataclass(frozen=True)
class Row:
    module: str
    name: str
    relies: bool  # the reported claim has a premise on the runs of the closures of the caller
    member: bool  # it can be in a set of certified functions
    kind: str  # without the functions that it needs
    needs: tuple = ()
    why: str = ""


def relies(entry):
    if any(str(p).startswith("ArgumentClosuresRun ") for p in entry.get("premises") or []):
        return True
    if "closuresRun" in entry:
        return any(r.get("arguments") and r.get("reported") for r in entry["closuresRun"] or [])
    return "CalleesRun" in json.dumps(entry.get("totalReason") or "")


def report_row(module, entry):
    """The row of an entry of a report. Its kind is `none` for a function without a certificate too."""
    if entry["status"] != "certified":
        return Row(module, entry["name"], False, False, "none", why="not certified")
    worlds = entry.get("worlds")
    if worlds is None:
        failed = [f"{STEP}: {x['reason']}" for x in entry.get("notAdded") or [] if x["step"] == STEP]
        return Row(module, entry["name"], relies(entry), False, "none", why=(failed or [NOT_TRIED])[0])
    member = worlds["member"] is not None
    if worlds["callbacksClaim"] is None:
        return Row(module, entry["name"], relies(entry), member, "none", why=worlds["callbacks"])
    kind = OWN[worlds["closedTerms"]]
    return Row(module, entry["name"], relies(entry), member, kind, tuple(worlds["callbacksNeeds"]),
               worlds["closedTermsText"] if kind == "domain" else "")


def components(parts):
    """Retain the distinction between a string component and a numeric one."""
    if not isinstance(parts, list) or not parts or any(
            type(part) not in (int, str) or (type(part) is int and part < 0) for part in parts):
        raise ValueError("missing or invalid name components")
    return tuple(parts)


def build_key(report):
    """Only combine reports whose producer and recognized world conditions agree."""
    commit, version = report.get("commit"), report.get("leanVersion")
    if not isinstance(commit, str) or not re.fullmatch("[0-9a-f]{40}", commit) or not isinstance(version, str) or not version:
        raise ValueError("missing revision or Lean version")
    policy = []
    for field in ("worldPremises", "worldDomains"):
        values = report.get(field)
        if not isinstance(values, list) or not values or not all(isinstance(v, str) for v in values):
            raise ValueError(f"missing {field}")
        policy.append(tuple(values))
    return commit, version, *policy


def check_world(report, entry, identify):
    """Check the companion theorem separately from the primary claim's hypotheses."""
    world = entry.get("worlds")
    if not world or (world.get("callbacksClaim") is None and world.get("member") is None):
        return
    for key, field in (("premises", "worldPremises"), ("domains", "worldDomains")):
        values = world.get(key)
        if not isinstance(values, list) or not values:
            raise ValueError(f"{entry['name']}: missing world {key}")
        for value in values:
            if value not in report[field] or "noOtherThread" in value:
                raise ValueError(f"{entry['name']}: unsupported world condition {value}")
    if world.get("callbacksClaim") is None:
        return
    for name, parts in zip(world["callbacksNeeds"], world["callbacksNeedsComponents"], strict=True):
        identify(name, parts)


class Reports:
    """The rows of all reports by name, and the modules whose reports name a function, also as an auxiliary. The row
    of a run with `--members` replaces one of a run that did not look for the claim."""

    def __init__(self, directories, *, independent=False):
        # Standalone executables can each define a fresh declaration called main.
        # A callback edge only has a name, so it may use a row only if unambiguous.
        self.entries, self.modules = {}, defaultdict(set)
        paths = [path for directory in directories for path in sorted(Path(directory).glob("*.json"))]
        if not paths:
            raise ValueError("no JSON reports found")
        build, names, identities, printed = None, {}, {}, {}

        def identify(name, parts):
            key = components(parts)
            if names.setdefault(name, key) != key or printed.setdefault(key, name) != name:
                raise ValueError(f"ambiguous printed name {name}")
            return key

        for path in paths:
            report = json.loads(path.read_text(encoding="utf-8"))
            current = build_key(report)
            if build is not None and build != current:
                raise ValueError("different builds or world conditions")
            build = current
            for entry in report.get("auxiliaries", []):
                identify(entry["name"], entry.get("nameComponents"))
            for entry in report["functions"]:
                name = entry["name"]
                key = identify(name, entry.get("nameComponents"))
                code = components(entry.get("implementationNameComponents", list(key)))
                digest = entry.get("cDigest")
                if entry["status"] == "certified" and (not isinstance(digest, str) or not digest.isdecimal()):
                    # A header contract has a symbol but no emitted translation unit.
                    # It can never supply a callback member without a recording.
                    header = entry.get("headerRow")
                    symbol = header.get("symbol") if isinstance(header, dict) else None
                    if (entry.get("fragment") != "header" or digest is not None or
                            not isinstance(symbol, str) or not symbol or entry.get("worlds") is not None):
                        raise ValueError(f"{name}: missing C digest")
                    digest = ("header", symbol)
                identity = report["module"], code, digest
                entry_id = (report["module"], name)
                if identities.setdefault(entry_id if independent else name, identity) != identity:
                    raise ValueError(f"{name}: conflicting module, implementation or C digest")
                check_world(report, entry, identify)
                row = report_row(report["module"], entry)
                other = self.entries.get(entry_id)
                if other is not None and (row.why == NOT_TRIED) == (other.why == NOT_TRIED):
                    raise ValueError(f"{path}: a second row for {row.name}")
                if other is None or other.why == NOT_TRIED:
                    self.entries[entry_id] = row
            for entry in report["functions"] + report.get("auxiliaries", []):
                self.modules[entry["name"]].add(report["module"])

        self.rows = {name: row for (_, name), row in self.entries.items()
                     if not independent or len(self.modules[name]) == 1}

    def needed(self, name):
        """The functions that the function needs, directly or not. It is one of them when one of these needs it."""
        return self._needed(self.rows[name])

    def _needed(self, row):
        found, pending = {}, list(row.needs)
        while pending:
            other = pending.pop(0)
            if other not in found:
                found[other] = self.rows.get(other)
                pending.extend(found[other].needs if found[other] else ())
        return found

    def kind(self, name):
        """The kind of the function, and the function and the reason that decide it."""
        return self.kind_of(self.rows[name])

    def kind_of(self, own):
        """Start from a specific module's row. Follow only resolved edges."""
        if own.kind == "none":
            return "none", own.name, own.why
        needed = self._needed(own)
        for other, row in needed.items():
            why = "no report" if row is None else row.why if row.kind == "none" else \
                "" if row.member else "lean_apply_n may not call it"
            if why:
                return "needs", other, why
        worst = max([own, *needed.values()], key=lambda row: KINDS.index(row.kind))
        return worst.kind, worst.name, worst.why

    def undecided(self):
        """The needed functions that no report decides, by module, or by `None` when no single module has it."""
        decided = {name for name, row in self.rows.items() if row.why != NOT_TRIED}
        lists = defaultdict(list)
        for name in sorted({name for row in self.rows.values() for name in row.needs} - decided):
            modules = self.modules.get(name, ())
            lists[next(iter(modules)) if len(modules) == 1 else None].append(name)
        return dict(lists)


def main(arguments=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0],
                                     epilog="The start of the script has the kinds and an example.")
    parser.add_argument("directories", nargs="+", type=Path, help="directories with reports of certify")
    parser.add_argument("--next", type=Path, metavar="DIR",
                        help="write the needed functions that no report decides there")
    parser.add_argument("--tsv", type=Path, metavar="FILE", help="write a line for each certified function there")
    args = parser.parse_args(arguments)
    reports = Reports(args.directories)
    kinds = {row.name: reports.kind(row.name) for row in reports.rows.values() if row.why != "not certified"}
    listed = [name for name in kinds if reports.rows[name].relies]
    counts = Counter(kinds[name][0] for name in listed)
    print(f"{len(listed)} certified functions rely on the runs of closures of the caller. What the claims over sets of "
          "certified functions ask of them:")
    for kind in KINDS:
        print(f"{counts[kind]:7}  {kind}")
    causes = Counter(kinds[name] for name in listed if kinds[name][0] in ("domain", "needs", "none"))
    for (kind, name, why), number in causes.most_common(20):
        print(f"{number:7}  {kind} {name}: {' '.join(why.split())[:200]}")
    if args.tsv:
        with args.tsv.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(["module", "name", "relies", "kind", "decided_by", "reason"])
            for name, (kind, other, why) in kinds.items():
                row = reports.rows[name]
                writer.writerow([row.module, name, int(row.relies), kind, "" if other == name else other,
                                 " ".join(why.split())])
    lists = reports.undecided()
    if lists:
        print(f"{sum(map(len, lists.values()))} needed functions are not decided, in {len(lists)} modules")
    for name in lists.pop(None, []):
        print(f"no single module has {name}", file=sys.stderr)
    if args.next:
        args.next.mkdir(parents=True, exist_ok=True)
        for module, names in lists.items():
            (args.next / f"{module}.txt").write_text("".join(f"{name}\n" for name in names), encoding="utf-8")


if __name__ == "__main__":
    main()
