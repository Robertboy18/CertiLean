"""Coverage of the installed toolchain, grouped by library, module and proof.

Every number on the site is a value of `Census.facts`, a key such as `green` or `g:Init.Core:red`.
`check.py` recounts each key from the same input on its own.
"""

from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
from functools import lru_cache


# The categories of reports.py, in the order the site shows them, with their labels.
CATEGORIES = ("green", "initializers", "assumed", "conditional", "red", "missing", "unreported", "never")
# Names that can never be proved have their own page and are in no other count. The reason of such a row starts with
# its class, one of these, and a colon.
NEVER = ("never",)
WHY = {
    "no code of its own": "A certificate is about the C that Lean generates for a function, and Lean {lean} generates "
                          "none for these names",
    "not in Lean 4.37": "Lean {lean} has no declaration with any of these names. They were renamed or removed",
}
SHORT = {
    "green": "green",
    "initializers": "initializers",
    "assumed": "green under stated assumptions",
    "conditional": "conditional",
    "red": "red",
    "never": "excluded from coverage",
    "missing": "not in its module's report",
    "unreported": "not measured",
}
LONG = {
    "green": "certified for the stated runtime and memory conditions. Some claims also require callbacks supplied by the caller to run correctly",
    "initializers": "certified if the initializers of its once cells terminate",
    "assumed": "certified under one or more registered assumptions",
    "conditional": "a proof has outstanding premises or the checker could not classify the claim",
    "red": "not certified yet",
    "missing": "certify completed the module's report, and the name is not in it",
    "unreported": "the module's report is missing or went over the time limit",
}
# Columns of the tables: one per eligible category, with the two unmeasured ones together.
COLUMNS = (("green", ("green",)), ("initializers", ("initializers",)),
           ("assumed", ("assumed",)), ("conditional", ("conditional",)),
           ("red", ("red",)), ("unmeasured", ("missing", "unreported")))
COLUMN_TITLES = {"green": "Green", "initializers": "Initializers", "assumed": "Green under assumptions",
                 "conditional": "Conditional", "red": "Red",
                 "unmeasured": "Not measured"}
EQUATIONS = {"partial": "a partial definition", "opaque": "an opaque definition", "unsafe": "an unsafe definition"}
FIELDS = ("module", "name", "proof", "now", "source", "equation", "memory", "assumptions", "premises",
          "blockers", "calls", "reason")
WORLDS = ("worlds", "member", "needs", "stored")
# What a claim for closures of certified functions still asks, the kinds of audit/corpus/callbacks.py.
DETAILS = ("runtime", "inputs", "output", "domains", "fragment", "theorem", "sourceTheorem",
           "totalReason", "retry", "header", "externSymbol", "bodyRefinement", "bodyScope",
           "bodyPremises", "bodyDomains", "boundary", "providerModule", "provider", "providerError")
BOUNDARIES = {
    "export": ("Lean exports", "The C symbol names a Lean definition with matching types and ownership. "
               "Open the implementation to see its own certificate. The declaration still needs a link proof."),
    "forwarder": ("Runtime forwarders", "A runtime wrapper calls the Lean definition after restoring erased "
                  "arguments. Its proof would also have to cover the wrapper."),
    "mismatch": ("Incompatible declarations", "The symbol has a Lean export, but the linker rejected the match. "
                 "The reason for each rejection is shown below."),
    "math": ("Math library", "The compiler calls the platform’s math library. A proof needs a specification "
             "of its floating-point behavior and a proof about the linked implementation."),
    "foreign": ("Other linked implementations", "The compiler leaves the operation to another library or the Lean "
                "runtime. Check the implementation separately. A contract used by callers does not verify its body."),
}
LIBRARIES = ("Init", "Std", "Lean", "Lake", "Tools")
CALLBACKS = ("certified", "program", "domain", "needs", "none")


@dataclass(frozen=True)
class Row:
    module: str
    name: str
    proof: str
    now: str
    source: bool
    equation: str
    memory: bool
    assumptions: tuple
    premises: tuple
    blockers: tuple
    calls: tuple
    reason: str
    given: str = ""
    worlds: str = ""
    callbacks: str = ""
    runtime: str = ""
    inputs: tuple = ()
    output: str = ""
    domains: tuple = ()
    fragment: str = ""
    theorem: str = ""
    sourceTheorem: str = ""
    totalReason: str = ""
    retry: str = ""
    header: str = ""
    externSymbol: str = ""
    bodyRefinement: str = ""
    bodyScope: str = ""
    bodyPremises: tuple = ()
    bodyDomains: tuple = ()
    boundary: str = ""
    providerModule: str = ""
    provider: str = ""
    providerError: str = ""

    @property
    def level1(self):
        """A refinement can sit beside a selected source computation."""
        return self.proof == "refines" or bool(self.bodyRefinement)

    @property
    def why(self):
        """The class of a name that can never be proved."""
        return self.reason.split(": ", 1)[0]


def library(module):
    """The four library roots, plus the toolchain's standalone drivers and exporters."""
    root = module.split(".")[0]
    return root if root in LIBRARIES else "Tools"


def inventory(path, rows):
    """Count modules even when a report contains no function rows."""
    manifest = Path(path).with_name("inventory.json")
    if not manifest.exists():
        return None
    data = json.loads(manifest.read_bytes())
    counts = Counter(r.module for r in rows)
    modules = data["modules"]
    if (hashlib.sha256(Path(path).read_bytes()).hexdigest() != data["sha256"]
            or counts.keys() - modules.keys() or any(counts[m] != f["names"] for m, f in modules.items())):
        raise ValueError(f"{path}: table does not match its module inventory")
    return data


def read_rows(path):
    """The rows of a reports.py TSV with its detail columns."""
    with open(path, encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        header = next(reader)
        optional = ("given", *WORLDS, "callbacks", *DETAILS)
        if tuple(header) not in [FIELDS + optional[:n] for n in (0, 1, 1 + len(WORLDS), 2 + len(WORLDS), len(optional))]:
            raise ValueError(f"{path}: expected the columns {' '.join(FIELDS)} (reports.py --tsv)")
        rows = []
        for fields in reader:
            if len(fields) != len(header):
                raise ValueError(f"{path}: bad row {fields[:2]}")
            f = dict(zip(header, fields))
            given = f.get("given", "")
            if given not in ("", "0", "1"):
                raise ValueError(f"{path}: invalid given flag for {f['name']}")
            worlds = f.get("worlds", "")
            if worlds not in ("", "0", "1"):
                raise ValueError(f"{path}: invalid worlds flag for {f['name']}")
            callbacks = f.get("callbacks", "")
            if callbacks not in ("", *CALLBACKS) or (worlds == "0" and callbacks not in ("", "none")):
                raise ValueError(f"{path}: invalid callbacks kind for {f['name']}")
            if f["now"] not in CATEGORIES:
                raise ValueError(f"{path}: unknown category {f['now']} of {f['name']}")
            lists = {k: tuple(json.loads(f[k])) if f.get(k) else () for k in
                     ("assumptions", "premises", "blockers", "calls", "inputs", "domains", "bodyPremises", "bodyDomains")}
            info = {k: f.get(k, "") for k in DETAILS if k not in lists}
            if f["proof"] not in ("", "refines", "computes", "total") or f["source"] not in ("", "1"):
                raise ValueError(f"{path}: invalid proof level for {f['name']}")
            if info["bodyRefinement"] and f["proof"] != "computes":
                raise ValueError(f"{path}: unexpected body refinement for {f['name']}")
            kind = info["boundary"]
            if kind and (kind not in BOUNDARIES or f["proof"] or not info["externSymbol"]):
                raise ValueError(f"{path}: invalid external boundary for {f['name']}")
            linked = kind in ("export", "forwarder")
            if (bool(info["provider"]) != linked or bool(info["providerModule"]) != linked
                    or bool(info["providerError"]) != (kind == "mismatch")):
                raise ValueError(f"{path}: inconsistent external implementation for {f['name']}")
            rows.append(Row(f["module"], f["name"], f["proof"], f["now"], f["source"] == "1", f["equation"],
                            f["memory"] == "1", reason=f["reason"], given=given,
                            worlds=worlds, callbacks=callbacks, **lists, **info))
            if rows[-1].now in NEVER and rows[-1].why not in WHY:
                raise ValueError(f"{path}: unknown class of reasons why {f['name']} can never be proved")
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
    """The rows of one census, with every count the pages show in `facts`. `rows` are the eligible names.
    every count and percentage is of these. `never` are the others, counted per reason only."""

    def __init__(self, rows, inventory=None, *, targets=frozenset()):
        self.inventory = inventory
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
        bodies = ((r.module, r.name) for r in rows if not r.externSymbol)
        self.assembly = assembly_rows(bodies, targets, complete=bool(inventory and targets))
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
        for w in WHY:
            self._put(f"never:{w}", sum(r.why == w for r in self.never))
        self._put("never", len(self.never))
        for c, n in column_counts(rows).items():
            self._put(c, n)
        self._put("names", len(rows))
        self._put("modules", len({r.module for r in rows}))
        self._put("groups", len(self.groups))
        flags = [r.given for r in rows if r.now == "green"]
        self._put("given", flags.count("1") if "" not in flags else "unknown")
        relying = [r for r in rows if r.now == "green" and r.given == "1"]
        for key, column, value in (("worlds", "worlds", "1"), ("certified", "callbacks", "certified"),
                                   ("program", "callbacks", "program")):
            flags = [getattr(r, column) for r in relying]
            known = self.facts["given"] != "unknown" and "" not in flags
            self._put(f"given:{key}", flags.count(value) if known else "unknown")
        self._put("greenall", counts["green"] + counts["assumed"])
        self._put("source", sum(r.source for r in rows))
        self._put("green_source", sum(r.source and r.now == "green" for r in rows))
        self._put("equation", sum(bool(r.equation) for r in rows))
        for k in EQUATIONS:
            self._put(f"equation:{k}", sum(r.equation == k for r in rows))
        green = [r for r in rows if r.now == "green"]
        self._put("memory", sum(r.memory for r in green))
        self._put("both", sum(r.memory and r.given == "1" for r in green))
        self._put("neither", sum(not r.memory and r.given == "0" for r in green))
        self._put("refines", sum(r.level1 for r in rows))
        boundaries = Counter(r.boundary for r in rows if r.boundary)
        self._put("unprovedexterns", sum(boundaries.values()))
        for kind in BOUNDARIES:
            self._put("boundary:" + kind, boundaries[kind])
        self._put("companions", sum(bool(r.bodyRefinement) for r in rows))
        self._put("direct", sum(r.source and not r.level1 for r in rows))
        self._put("every", sum(r.source and r.runtime == "every runtime interface" for r in rows))
        self._put("certificates", sum(bool(r.proof) for r in rows))
        modules = self.inventory["modules"] if self.inventory else {r.module for r in self.all}
        for root in (*LIBRARIES, "All"):
            selected = [r for r in rows if root == "All" or library(r.module) == root]
            prefix = f"lib:{root}:"
            self._put(prefix + "modules", sum(root == "All" or library(m) == root for m in modules))
            self._put(prefix + "names", len(selected))
            self._put(prefix + "certificates", sum(bool(r.proof) for r in selected))
            self._put(prefix + "refines", sum(r.level1 for r in selected))
            bodies = [r for r in selected if not r.externSymbol]
            external = [r for r in selected if r.externSymbol]
            self._put(prefix + "bodies", len(bodies))
            self._put(prefix + "optimized", sum(r.level1 for r in bodies))
            self._put(prefix + "sourceBodies", sum(r.source for r in bodies))
            self._put(prefix + "assembly", sum((r.module, r.name) in self.assembly for r in bodies))
            self._put(prefix + "imports", sum(r.fragment == "imports" for r in bodies))
            self._put(prefix + "externals", len(external))
            self._put(prefix + "implemented", sum(bool(r.proof) for r in external))
            self._put(prefix + "source", sum(r.source for r in selected))
            for category in CATEGORIES:
                self._put(prefix + category, sum(r.now == category for r in selected))
        assumed, stated = Counter(), Counter()
        for r in rows:
            for a in set(r.assumptions):
                (assumed if r.now == "assumed" else stated)[a] += 1
        self.assumptions = sorted(set(assumed) | set(stated), key=lambda a: (-assumed[a], -stated[a], a))
        for a in self.assumptions:
            self._put(f"assumption:{a}", assumed[a])
            self._put(f"assumption:{a}:other", stated[a])
        self._put("assumptions", len(self.assumptions))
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
                self._put(f"{scope}:{key}:source", sum(r.source for r in part))
                self._put(f"{scope}:{key}:green_source", sum(r.source and r.now == "green" for r in part))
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


@lru_cache(maxsize=32)
def document(repo, commit, path):
    """Read the text at the revision linked from the page, even in a dirty checkout."""
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("expected a full revision")
    return subprocess.check_output(["git", "-C", str(repo), "show", f"{commit}:{path}"], encoding="utf-8")


def level_percentage(part, whole):
    """Keep small shares visible and reserve the endpoints for exact results."""
    if part in (0, whole):
        return "0" if part == 0 else "100"
    digits = 2
    while 100 * min(part, whole - part) * 10 ** digits < whole:
        digits += 1
    return f"{100 * part / whole:.{digits}f}"


def witness_calls(text):
    """Read the heads of successful toolchain calls, omitting guarded rejection tests."""
    calls = list(re.finditer(r"^(#guard_msgs[^\n]* in\n)?computes_witness\s+\S+\s*\(call := (.+)\)$", text, re.M))
    if len(calls) != len(re.findall(r"^computes_witness\b", text, re.M)):
        raise ValueError("unexpected computes_witness format")
    for match in calls:
        if not match[1]:
            yield match[2].split()[0].lstrip("(")


@lru_cache(maxsize=2)
def witness_targets(repo, commit):
    """Count a function once across all inputs in the assembly build at this revision."""
    root = "packages/Asm/CertiLeanAsm/Witness"
    paths = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-r", "--name-only", commit, "--", root],
                                    encoding="utf-8")
    return frozenset(name for path in paths.splitlines()
                     if re.fullmatch(root + r"/(?:Core[^/]*|Corpus/(?!Random)[^/]+)\.lean", path)
                     for name in witness_calls(document(repo, commit, path)))


def assembly_rows(rows, targets, *, complete=False):
    """Resolve Lean's file-private names. Never credit two declarations for the same call."""
    found = {}
    for module, name in rows:
        target = name
        if name.startswith("_private."):
            target = re.sub(r"^_private\." + re.escape(module) + r"\.\d+\.", "", name)
        if target in targets:
            if target in found:
                raise ValueError(f"ambiguous assembly target {target}")
            found[target] = (module, name)
    if complete and targets - found.keys():
        raise ValueError(f"missing assembly targets {sorted(targets - found.keys())}")
    return frozenset(found.values())


def lean_version(repo, commit):
    """The Lean release of the repository's toolchain, from `lean-toolchain` ("leanprover/lean4:v4.37.0")."""
    text = document(repo, commit, "lean-toolchain").strip()
    match = re.search(r"v?(\d+\.\d+\.\d+)$", text)
    if not match:
        raise ValueError(f"lean-toolchain: no version in {text!r}")
    return match[1]


def source_facts(repo, spec, commit):
    """Numbers quoted from the repository's documents: each key of `spec` names a file and a regular expression
    with a single count or named groups for several values in the same table row."""
    facts = {}
    for key, (file, pattern) in spec.items():
        text = " ".join(document(repo, commit, file).split())
        match = re.search(pattern, text)
        if not match:
            raise ValueError(f"{file}: no match for {key} ({pattern})")
        for name, raw in (match.groupdict() or {key: match[1]}).items():
            # Keep the reported precision of timings, including trailing zeros.
            value = raw.replace(",", "")
            facts[f"src:{name}"] = value if re.fullmatch(r"\d+\.\d+", value) else int(value)
    return facts
