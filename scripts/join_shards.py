#!/usr/bin/env python3
"""Join DIR/<Module>.shard-*.json from certify --json --shard I/N into DIR/<Module>.json.

Use one revision and the same options throughout. The reports carry no source hash.
Joining restores row order, but cannot undo the separate publication budgets.
"""

import argparse
from itertools import chain, zip_longest
import json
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


def join(module, reports):
    """Require a complete partition and identical module-wide checks."""
    shards = {}
    count = None
    for part in reports:
        label = part.get("shard", "")
        match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", label)
        if not match or part["module"] != module:
            raise ValueError(f"wrong module or invalid shard {label!r}")
        index, size = map(int, match.groups())
        if index > size or (count is not None and size != count) or index in shards:
            raise ValueError(f"inconsistent or duplicate shard {label}")
        count = size
        rows = part["functions"]
        if (part["certified"] != sum(r["status"] == "certified" for r in rows)
                or part["notCertified"] != sum(r["status"] == "not certified" for r in rows)
                or part["certified"] + part["notCertified"] != len(rows)):
            raise ValueError(f"wrong counts in shard {label}")
        if part["trusted"] != trusted([part], rows):
            raise ValueError(f"trust summary disagrees with rows in shard {label}")
        if not isinstance(part["trustPolicy"], dict):
            raise ValueError(f"missing trust policy in shard {label}")
        shards[index] = part
    if len(shards) != count:
        raise ValueError(f"missing shards (found {len(shards)} of {count or 'unknown'})")
    parts = [shards[i] for i in range(1, count + 1)]
    first = parts[0]
    varying = {"functions", "shard", "trusted", "certified", "notCertified"}
    header = {k: v for k, v in first.items() if k not in varying}
    total = sum(len(p["functions"]) for p in parts)
    rounds, last = divmod(total, count)
    for i, part in enumerate(parts):
        if len(part["functions"]) != rounds + (i < last):
            raise ValueError(f"wrong number of functions in shard {part['shard']}")
        if ({k: v for k, v in part.items() if k not in varying} != header
                or part["trusted"]["csimp"] != first["trusted"]["csimp"]):
            raise ValueError(f"module checks differ in shard {part['shard']}")
    rows = []
    seen = set()
    for group in zip_longest(*(p["functions"] for p in parts)):
        for row in group:
            if row is None:
                continue
            # Two distinct Lean names can have the same printed spelling.
            identity = tuple(row["nameComponents"])
            if identity in seen:
                raise ValueError(f"duplicate function {row['name']!r}")
            if rows and row["name"] < rows[-1]["name"]:
                raise ValueError(f"function out of order: {row['name']!r}")
            seen.add(identity)
            rows.append(row)
    certified = sum(part["certified"] for part in parts)
    return dict(header, functions=rows, trusted=trusted(parts, rows),
                certified=certified, notCertified=total - certified)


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
