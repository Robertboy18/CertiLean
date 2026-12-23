"""The census as the site shows it: rows of census-match output, categories, groups and counts.

Every number on the site is a value of `Census.facts`, a key such as `green` or `g:Init.Core:red`.
`check.py` recounts each key from the same input on its own.
"""

from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
import json
from pathlib import Path
import re


# The categories of census-match.py, in the order the site shows them, with their labels.
CATEGORIES = ("green", "initializers", "assumed", "conditional", "red", "missing", "unreported", "nocode", "gone", "libm")
# The names that can never be proved: they are listed once, on their own page, and are in no other count.
NEVER = ("nocode", "gone", "libm")
SHORT = {
    "green": "green",
    "initializers": "initializers",
    "assumed": "green under stated assumptions",
    "conditional": "conditional",
    "red": "red",
    "nocode": "can never be proved: no code of its own",
    "gone": "can never be proved: not in Lean {lean}",
    "libm": "can never be proved: a function of the C mathematics library",
    "missing": "not in its module's report",
    "unreported": "not measured",
}
LONG = {
    "green": "certified with no remaining premise except that any closures passed in and called run correctly",
    "initializers": "certified if the initializers of its once cells terminate",
    "assumed": "certified under one or more registered assumptions",
    "conditional": "certified under premises that are left, or with an unclassified claim",
    "red": "not certified yet",
    "nocode": "the module's compiled code has no declaration of its own for it, so there is no C of its own to "
              "check; where it is inlined, its code is part of its callers' C",
    "gone": "the name does not exist in Lean {lean}, so there is nothing to check",
    "libm": "the function is opaque in Lean, and its code is in the C mathematics library of the system (sin, exp, "
            "floor and the like), so there is neither a Lean definition nor C from Lean to compare",
    "missing": "certify completed the module's report, and the name is not in it",
    "unreported": "the module's report is missing or went over the time limit",
}
# Columns of the tables: one per category that can be proved, with the two unmeasured ones together.
COLUMNS = (("green", ("green",)), ("initializers", ("initializers",)),
           ("assumed", ("assumed",)), ("conditional", ("conditional",)),
           ("red", ("red",)), ("unmeasured", ("missing", "unreported")))
COLUMN_TITLES = {"green": "Green", "initializers": "Initializers", "assumed": "Green under assumptions",
                 "conditional": "Conditional", "red": "Red",
                 "unmeasured": "Not measured"}
# The December 19 categories (census-match.py maps done, premise and left to green, conditional and red).
DEC19 = ("green", "conditional", "red", "noSource", "missing", "unreported")
DEC19_LABELS = {"green": "green", "conditional": "conditional", "red": "red", "noSource": "no source module",
                "missing": "not in its module's report", "unreported": "not measured",
                "assumed": "green under assumptions"}
NO_LEVEL3 = {"partial": "a partial definition", "opaque": "an opaque definition", "unsafe": "an unsafe definition"}
FIELDS = ("module", "name", "dec19", "now", "level3", "nolevel3", "memory", "assumptions", "premises",
          "blockers", "calls", "reason")


@dataclass(frozen=True)
class Row:
    module: str
    name: str
    dec19: str
    now: str
    level3: bool
    nolevel3: str
    memory: bool
    assumptions: tuple
    premises: tuple
    blockers: tuple
    calls: tuple
    reason: str
    given: str = ""


def read_rows(path):
    """The rows of a census-match.py TSV with its detail columns."""
    with open(path, encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        header = next(reader)
        if tuple(header) not in (FIELDS, FIELDS + ("given",)):
            raise ValueError(f"{path}: expected the columns {' '.join(FIELDS)} (census-match.py --tsv)")
        rows = []
        for fields in reader:
            if len(fields) != len(header):
                raise ValueError(f"{path}: bad row {fields[:2]}")
            f = dict(zip(header, fields))
            given = f.get("given", "")
            if given not in ("", "0", "1"):
                raise ValueError(f"{path}: invalid given flag for {f['name']}")
            if f["now"] not in CATEGORIES:
                raise ValueError(f"{path}: unknown category {f['now']} of {f['name']}")
            lists = {k: tuple(json.loads(f[k])) if f[k] else () for k in ("assumptions", "premises", "blockers",
                                                                           "calls")}
            rows.append(Row(f["module"], f["name"], f["dec19"], f["now"], f["level3"] == "1", f["nolevel3"],
                            f["memory"] == "1", reason=f["reason"], given=given, **lists))
    return rows


def group_keys(modules):
    """The group of each module: its first three components (two for a short name), or the module itself when
    other modules are grouped under its name."""
    def key(module):
        parts = module.split(".")
        return ".".join(parts[:max(2, min(len(parts) - 1, 3))])
    keys = {key(m) for m in modules}
    return {m: m if m in keys else key(m) for m in modules}


def area(module):
    return ".".join(module.split(".")[:2])


def premise_name(premise):
    """The premise's definition, without the place it is stated at ("OnceStatics.Warm caller"); a premise stated
    as a sentence or a formula is its whole text."""
    first = premise.split()[0] if premise.split() else premise
    if re.fullmatch(r"[A-Za-z_][\w']*(\.[\w']+)*", first) and re.search(r"[A-Z.]", first):
        return first
    return premise


def column_counts(rows):
    counts = Counter(r.now for r in rows)
    return {c: sum(counts[k] for k in ks) for c, ks in COLUMNS}


class Census:
    """The rows of one census, with every count the pages show in `facts`. `rows` are the names that can be proved:
    every count and percentage is of these. `never` are the others, counted per reason only."""

    def __init__(self, rows):
        self.all = rows
        self.never = [r for r in rows if r.now in NEVER]
        self.rows = rows = [r for r in rows if r.now not in NEVER]
        self.listed = sorted({r.module for r in rows})
        self.group_of = group_keys(self.listed)
        self.by_module = defaultdict(list)
        for r in rows:
            self.by_module[r.module].append(r)
        self.groups = defaultdict(list)
        for m in self.listed:
            self.groups[self.group_of[m]].append(m)
        self.areas = defaultdict(list)
        for g in sorted(self.groups):
            self.areas[area(g)].append(g)
        self.area_modules = defaultdict(list)
        for m in sorted(self.by_module):
            self.area_modules[area(m)].append(m)
        self.facts = {}
        self._count()

    def _put(self, key, value):
        if key in self.facts and self.facts[key] != value:
            raise ValueError(f"two values for {key}")
        self.facts[key] = value

    def _count(self):
        rows = self.rows
        counts = Counter(r.now for r in rows)
        for c in CATEGORIES:
            if c not in NEVER:
                self._put(c, counts[c])
        for c in NEVER:
            self._put(c, sum(r.now == c for r in self.never))
        self._put("never", len(self.never))
        for c, n in column_counts(rows).items():
            self._put(c, n)
        self._put("names", len(rows))
        self._put("modules", len({r.module for r in rows}))
        self._put("groups", len(self.groups))
        flags = [r.given for r in rows if r.now == "green"]
        self._put("given", flags.count("1") if "" not in flags else "unknown")
        self._put("greenall", counts["green"] + counts["assumed"])
        self._put("level3", sum(r.level3 for r in rows))
        self._put("nolevel3", sum(bool(r.nolevel3) for r in rows))
        for k in NO_LEVEL3:
            self._put(f"nolevel3:{k}", sum(r.nolevel3 == k for r in rows))
        self._put("memory", sum(r.memory for r in rows))
        assumed, stated = Counter(), Counter()
        for r in rows:
            for a in set(r.assumptions):
                (assumed if r.now == "assumed" else stated)[a] += 1
        self.assumptions = sorted(set(assumed) | set(stated), key=lambda a: (-assumed[a], -stated[a], a))
        for a in self.assumptions:
            self._put(f"assumption:{a}", assumed[a])
            self._put(f"assumption:{a}:other", stated[a])
        self._put("assumptions", len(self.assumptions))
        before = Counter(r.dec19 for r in rows)
        for c in DEC19:
            self._put(f"dec19:{c}", before[c])
        self.regressions = [r for r in rows if r.dec19 == "green" and r.now != "green"]
        self._put("regressions", len(self.regressions))
        self.transitions = Counter((r.dec19, r.now) for r in rows if r.dec19 != r.now)
        for (old, now), n in self.transitions.items():
            self._put(f"t:{old}:{now}", n)
        self._put("changed", sum(self.transitions.values()))
        self._put("gained", sum(n for (old, now), n in self.transitions.items() if now == "green"))
        self._put("gained:assumed", sum(n for (old, now), n in self.transitions.items()
                                        if now == "assumed" and old != "green"))
        for scope, members in (("m", {m: [m] for m in self.by_module}), ("g", self.groups),
                               ("a", self.area_modules)):
            for key, modules in members.items():
                part = [r for m in modules for r in self.by_module[m]]
                self._put(f"{scope}:{key}:names", len(part))
                self._put(f"{scope}:{key}:modules", len(modules))
                for c, n in column_counts(part).items():
                    self._put(f"{scope}:{key}:{c}", n)
                here = Counter(r.now for r in part)
                for c in ("missing", "unreported"):
                    self._put(f"{scope}:{key}:{c}", here[c])
                self._put(f"{scope}:{key}:level3", sum(r.level3 for r in part))
        red = [r for r in rows if r.now == "red"]
        only, listed = Counter(), Counter()
        for r in red:
            for b in r.blockers:
                listed[b] += 1
            if len(r.blockers) == 1:
                only[r.blockers[0]] += 1
        self.classes = sorted(listed, key=lambda b: (-only[b], -listed[b], b))
        for b in self.classes:
            self._put(f"class:{b}:only", only[b])
            self._put(f"class:{b}:listed", listed[b])
        self._put("red:oneclass", sum(len(r.blockers) == 1 for r in red))
        self._put("red:noclass", sum(not r.blockers for r in red))
        premises = Counter()
        for r in rows:
            if r.now == "conditional":
                for p in {premise_name(p) for p in r.premises}:
                    premises[p] += 1
        self.premises = sorted(premises, key=lambda p: (-premises[p], p))
        for p in self.premises:
            self._put(f"premise:{p}", premises[p])
        self._put("unclassified", sum(r.now == "conditional" and not r.premises for r in rows))
        self._put("premised", sum(r.now == "conditional" and bool(r.premises) for r in rows))


def fmt(value):
    """How a value is printed: integers with thousands separators, percentages with two decimals."""
    if isinstance(value, int):
        return f"{value:,}"
    return value


def percent(part, whole):
    return f"{100 * part / whole:.2f}%" if whole else "0.00%"


def lean_version(repo):
    """The Lean release of the repository's toolchain, from `lean-toolchain` ("leanprover/lean4:v4.37.0")."""
    text = (Path(repo) / "lean-toolchain").read_text().strip()
    match = re.search(r"v?(\d+\.\d+\.\d+)$", text)
    if not match:
        raise ValueError(f"lean-toolchain: no version in {text!r}")
    return match[1]


def decide_facts(repo):
    """The certified_decide counts: from audit/decide/results.json and corpus.json when they exist, otherwise
    from the table of docs/COVERAGE.md whose header has a "Proved" column."""
    repo = Path(repo)
    results, corpus = repo / "audit/decide/results.json", repo / "audit/decide/corpus.json"
    goals = json.loads(corpus.read_text())["goals"] if corpus.exists() else []
    outcome = {r["id"]: r for r in json.loads(results.read_text())["results"]} if results.exists() else {}
    # A run with --resume writes its results as it goes: use them only when every goal has one.
    if goals and all(g["id"] in outcome for g in goals):
        proved = [g for g in goals if outcome.get(g["id"], {}).get("outcome") == "proved"]
        # A goal that can never be proved is in no count but its own.
        never = [g for g in goals if g.get("expected") == "impossible"]
        goals = [g for g in goals if g not in never]
        proved = [g for g in proved if g in goals]
        files = Counter(g["file"] for g in goals)
        open_files = Counter(g["file"] for g in goals if g not in proved)
        return {"source": "audit/decide/results.json", "decide:goals": len(goals), "decide:proved": len(proved),
                "decide:open": len(goals) - len(proved), "decide:never": len(never),
                "decide:files": len(files),
                "decide:decision": sum(outcome[g["id"]].get("route") == "decide" for g in proved),
                "decide:run": sum(outcome[g["id"]].get("route") == "run" for g in proved),
                "decide:kernel": sum(outcome[g["id"]].get("route") == "kernel" for g in proved),
                "open_files": sorted(open_files), "reasons": sorted({g.get("reason", "") for g in never})}
    text = (repo / "docs/COVERAGE.md").read_text()
    for table in re.findall(r"((?:^\|.*\|[ \t]*\n)+)", text, re.M):
        lines = [[c.strip() for c in line.strip().strip("|").split("|")] for line in table.strip().splitlines()]
        header = lines[0]
        if "Proved" not in header or not ({"Total", "Goals"} & set(header)):
            continue
        goal_col = header.index("Goals") if "Goals" in header else header.index("Total")
        body = [l for l in lines[2:] if len(l) == len(header)]
        total = [l for l in body if "Total" in l[0]]
        if not total:
            continue
        number = lambda cell: int(re.sub(r"[*,]", "", cell))
        files = [l for l in body if "Total" not in l[0]]
        proved, goals = number(total[0][header.index("Proved")]), number(total[0][goal_col])
        open_files = [l[0] for l in files if number(l[header.index("Proved")]) < number(l[goal_col])]
        return {"source": "docs/COVERAGE.md", "decide:goals": goals, "decide:proved": proved,
                "decide:open": goals - proved, "decide:files": sum(len(re.findall(r"`[^`]+`", l[0])) or 1
                                                                for l in files),
                "open_files": [re.sub(r"`", "", f) for f in open_files], "reasons": []}
    raise ValueError("docs/COVERAGE.md: no certified_decide table with a Proved column")


def source_facts(repo, spec):
    """Numbers quoted from the repository's documents: each key of `spec` names a file and a regular expression
    whose first group is the number, matched with the file's whitespace collapsed."""
    facts = {}
    for key, (file, pattern) in spec.items():
        text = " ".join((Path(repo) / file).read_text(encoding="utf-8").split())
        match = re.search(pattern, text)
        if not match:
            raise ValueError(f"{file}: no match for {key} ({pattern})")
        facts[f"src:{key}"] = int(match[1].replace(",", ""))
    return facts
