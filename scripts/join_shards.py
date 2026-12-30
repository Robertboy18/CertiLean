#!/usr/bin/env python3
"""Join DIR/<Module>.shard-*.json from certify --json --shard I/N into DIR/<Module>.json.

Use one revision and the same options throughout. The reports carry no source hash. They have the number and a
digest of the names of all functions of the module, so shards of builds with different functions do not join.
A shard I/N can stand for itself or for the shards I/KN, (I+N)/KN, ... that divide it.
Joining restores row order, but cannot undo the separate publication budgets.
For timed auxiliaries, workByShard keeps each measurement under its shard label.
"""

import argparse
from fractions import Fraction
from itertools import chain, combinations
import json
from math import gcd
from pathlib import Path
import re
import tempfile


def union(rows, key, exclude=()):
    """First occurrences in report order, as in CertiLeanCertify.union."""
    skip = set(exclude)
    return list(dict.fromkeys(value for row in rows for value in row.get(key, []) if value not in skip))


def trusted(parts, rows):
    """Recompute the call lists from rows. An extern in another shard can hide a table binding."""
    externs = union(rows, "externs")
    initial = union(rows, "initializerExterns", externs)
    tables = union((r for r in rows if r["status"] == "certified"), "tableBodies", externs)
    rejected = union((r for r in rows if r["status"] != "certified"), "tableBodies", externs + tables)
    base = {
        # Certified rows come first, followed by module-only axioms in module order.
        "axioms": union(chain(rows, (part["trusted"] for part in parts)), "axioms"),
        "csimp": parts[0]["trusted"]["csimp"],
        "externs": externs,
        "initializerExterns": initial,
        "tableBodies": tables,
        "otherModuleCalls": union(rows, "otherModuleCalls"),
    }
    if rejected:
        base["rejectedBindings"] = rejected
    # Match the scope of CertiLeanCertify.run even when only one shard
    # contains a separate proof for the closure world.
    if any("localWorld" in r or "closureWorld" in r for r in rows):
        base["callScope"] = ("Trusted call lists cover ordinary entries only. "
                             "Additional closure world calls are excluded.")
    for key in ("natCompareBodies", "ofNatBodies", "onceBodies"):
        values = union(rows, key, () if key == "onceBodies" else externs)
        if values:
            base[key] = values
    if "onceBodies" in base:
        calls = set(externs + initial)
        base["coldPathExterns"] = [x for x in union(rows, "coldPathExterns") if x in calls]
    return base


def shard(label):
    """The numbers I and N of a label `I/N`."""
    match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", label)
    if not match or int(match[1]) > int(match[2]):
        raise ValueError(f"invalid shard {label!r}")
    return int(match[1]), int(match[2])


def partition(labels):
    """Require that every row belongs to exactly one of the shards `labels`, whatever the number of rows."""
    shards = [shard(label) for label in labels]
    for (i, n), (j, m) in combinations(shards, 2):
        if (i - j) % gcd(n, m) == 0:
            raise ValueError(f"the shards {i}/{n} and {j}/{m} overlap")
    if sum(Fraction(1, n) for _, n in shards) != 1:
        raise ValueError(f"missing shards (found {', '.join(labels) or 'none'})")


def digest(names):
    """The digest of `CertiLeanCertify.Selection.roster` for names given by their components: 64 bits FNV-1a."""
    def text(name):
        return "".join(f"n{part};" if isinstance(part, int) else f"{len(part.encode())}:{part}" for part in name)
    value = 0xcbf29ce484222325
    for byte in "".join(text(name) + "\n" for name in names).encode():
        value = (value ^ byte) * 0x100000001b3 % 2 ** 64
    return str(value)


def join(module, reports, missing=()):
    """Require a complete partition and identical module-wide checks. `missing` has the shards without a
    report. Their rows are absent, and at least one report is needed."""
    varying = {"functions", "shard", "allFunctions", "trusted", "certified", "notCertified"}

    def checks(part):
        # Compare all auxiliary evidence and the presence of timing data, but
        # never let a difference in measured work change a verdict.
        header = {k: v for k, v in part.items() if k not in varying}
        if "auxiliaries" in header:
            header["auxiliaries"] = [dict(row, work=None) if "work" in row else row
                                     for row in part["auxiliaries"]]
        return header

    parts = {}
    for part in reports:
        label = part.get("shard", "")
        if part["module"] != module:
            raise ValueError(f"shard {label} is of the module {part['module']}")
        shard(label)
        rows = part["functions"]
        if (part["certified"] != sum(r["status"] == "certified" for r in rows)
                or part["notCertified"] != sum(r["status"] == "not certified" for r in rows)
                or part["certified"] + part["notCertified"] != len(rows)):
            raise ValueError(f"wrong counts in shard {label}")
        if part["trusted"] != trusted([part], rows):
            raise ValueError(f"trust summary disagrees with rows in shard {label}")
        if not isinstance(part["trustPolicy"], dict):
            raise ValueError(f"missing trust policy in shard {label}")
        if label in parts:
            raise ValueError(f"duplicate shard {label}")
        # Auxiliary declarations can dwarf the functions of a shard. Compare
        # them as each report arrives and retain only their per-shard timings.
        if not parts:
            header = checks(part)
            roster = part["allFunctions"]
            csimp = part["trusted"]["csimp"]
        else:
            if checks(part) != header or part["trusted"]["csimp"] != csimp:
                raise ValueError(f"module checks differ in shard {label}")
            if part["allFunctions"] != roster:
                raise ValueError(f"the module has other functions in shard {label}")
        parts[label] = dict(functions=rows, certified=part["certified"],
                            trusted=dict(axioms=part["trusted"]["axioms"], csimp=csimp),
                            work=[row.get("work") for row in part.get("auxiliaries", [])])
    partition([*parts, *missing])
    if not parts:
        raise ValueError("no report")
    parts = dict(sorted(parts.items(), key=lambda item: shard(item[0])))
    placed = {}
    for label, part in parts.items():
        index, count = shard(label)
        placed.update((index - 1 + count * k, row) for k, row in enumerate(part["functions"]))
    for i, aux in enumerate(header.get("auxiliaries", [])):
        if "work" in aux:
            del aux["work"]
            aux["workByShard"] = {label: part["work"][i] for label, part in parts.items()}
    absent = [shard(label) for label in missing]
    number = roster["number"]
    expected = {place for place in range(number) if not any(place % n == i - 1 for i, n in absent)}
    if placed.keys() != expected:
        raise ValueError(f"wrong number of functions: {len(placed)} rows for {len(expected)} of {number} functions")
    rows = []
    seen = set()
    for _, row in sorted(placed.items()):
        # Two distinct Lean names can have the same printed spelling.
        identity = tuple(row["nameComponents"])
        if identity in seen:
            raise ValueError(f"duplicate function {row['name']!r}")
        if rows and row["name"] < rows[-1]["name"]:
            raise ValueError(f"function out of order: {row['name']!r}")
        seen.add(identity)
        rows.append(row)
    if len(rows) == number and digest(row["nameComponents"] for row in rows) != roster["digest"]:
        raise ValueError("the rows are not the functions of the module")
    certified = sum(part["certified"] for part in parts.values())
    return dict(header, functions=rows, trusted=trusted(list(parts.values()), rows),
                certified=certified, notCertified=len(rows) - certified)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("module")
    args = parser.parse_args()
    directory, module = args.directory, args.module
    if Path(module).name != module or not module:
        parser.error("expected a module name")
    try:
        paths = (p for p in directory.iterdir() if p.name.startswith(module + ".shard-") and p.suffix == ".json")
        report = join(module, (json.loads(p.read_bytes()) for p in paths))
        with tempfile.NamedTemporaryFile(dir=directory, delete=False) as out:
            out.write(json.dumps(report, ensure_ascii=False, separators=(",", ":")).encode() + b"\n")
        Path(out.name).replace(directory / (module + ".json"))
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
