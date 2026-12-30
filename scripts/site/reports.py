#!/usr/bin/env python3
"""Make the coverage table and downloadable reports from one complete toolchain run.

    lake env python3 scripts/site/reports.py reports --out coverage --workers 6

The installed modules determine which reports to require. A module can have
no reportable functions. Keep it in the inventory in that case too. A retry
of selected functions can supply a missing certificate, but can never add a
name or replace a successful claim. Both reports remain available for review.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys

from model import FIELDS, WORLDS, DETAILS

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "audit/corpus"))
from callbacks import Reports, relies  # noqa: E402
from run_census import module_path, toolchain_modules  # noqa: E402

NO_BODY = "no impure LCNF declaration in this module"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COLUMNS = (*FIELDS, "given", *WORLDS, "callbacks", *DETAILS)


def classify(row):
    """Grade the reported theorem. Memory, domains and caller obligations stay visible."""
    if row["status"] == "not certified":
        return "never" if row["reason"].startswith(NO_BODY) else "red"
    if row["status"] != "certified":
        raise ValueError(f"Unknown result for {row['name']}")
    if row.get("claim") == "unclassified" or any(
            not p.startswith("ArgumentClosuresRun ") for p in (row.get("premises") or [])):
        return "conditional"
    # An obligation on a closure created inside this module is not an input condition.
    if ("ClosureApplicationRuntimeLayer" in (row.get("level1Scope") or "")
            and any(x.startswith("lean_alloc_closure") for x in (row.get("externs") or []))
            and any(b["class"] == "pap" for b in (row.get("blockers") or []))
            and "CalleesRun" in str((row.get("totalReason"), row.get("theoremTexts")))):
        return "conditional"
    if row.get("initializersRun"):
        return "initializers"
    return "assumed" if row.get("assumptions") else "green"


def pack(items):
    """A single TSV field, including for expressions with tabs and line breaks."""
    return json.dumps(items, ensure_ascii=False, separators=(",", ":")) if items else ""


def sentence(text):
    """A short explanation for the index. Reports keep the full text."""
    text = " ".join((text or "").split())
    return text if len(text) <= 320 else text[:319] + "…"


def companion(function):
    """Keep the independent body theorem and its own obligations, never a name heuristic."""
    name = function.get("bodyRefinement")
    if not name:
        return {}
    if function.get("status") != "certified" or function.get("certificate") != "computes":
        raise ValueError(f"{name}: unexpected companion proof")
    claims = [c for c in function.get("listedClaims", []) if c["theorem"] == name]
    if len(claims) != 1:
        raise ValueError(f"{name}: missing or ambiguous companion statement")
    return claims[0]


# Standard math functions in the C backend. Look up exact symbol names.
MATH = {base + suffix for suffix in ("", "f") for base in (
    "acos", "acosh", "asin", "asinh", "atan", "atan2", "atanh", "cbrt", "ceil", "cos", "cosh", "exp",
    "exp2", "fabs", "floor", "fma", "log", "log10", "log2", "pow", "round", "sin", "sinh", "sqrt", "tan", "tanh")}


def providers():
    """Use the certificate linker's actual type and ownership checks in this toolchain."""
    script = Path(__file__).with_name("Providers.lean")
    rows = json.loads(subprocess.check_output(["lean", str(script)], cwd=ROOT))
    index = {(r["module"], r["name"], r["symbol"]): r for r in rows}
    if len(rows) != len(index):
        raise ValueError("Ambiguous export inventory")
    return index


def boundary(symbol, match):
    """Describe where to look for a body. Never transfer a proof from another declaration."""
    if match is None:
        return {"boundary": "math" if symbol in MATH else "foreign"}
    if "rejected" in match:
        return {"boundary": "mismatch", "providerError": " ".join(match["rejected"].split())}
    return {"boundary": "forwarder" if match["forwarded"] else "export",
            "provider": match["provider"], "providerModule": match["providerModule"]}


def describe(module, function, where, callbacks, retry, exports=None):
    """Include the selected statement, proof levels and input restrictions independently."""
    name = function["name"]
    grade = classify(function)
    body = companion(function)
    header = function.get("headerRow") or {}
    certified = function["status"] == "certified"
    source = function.get("total") or ""
    scope = function.get("level3Scope") or {}
    proof = function.get("certificate", "refines") if certified else ""
    if proof not in ("", "refines", "computes", "total"):
        raise ValueError(f"{name}: unknown certificate {proof}")
    if bool(scope) != bool(source) or (source and not certified):
        raise ValueError(f"{name}: inconsistent total statement and scope")
    if certified and set(function["axioms"]) - AXIOMS:
        raise ValueError(f"{name}: unexpected axiom")
    reason = sentence(function.get("reason"))
    if grade == "never":
        reason = "no code of its own: " + reason
    world = function.get("worlds") or {}
    callback = callbacks.kind_of(callbacks.entries[module, name])[0] if not retry else ""
    calls = sorted({where[c] for c in (function.get("otherModuleCalls") or []) if where.get(c, module) != module})
    symbol = function.get("externSymbol") or header.get("symbol", "")
    target = boundary(symbol, (exports or {}).get((module, name, symbol))) if symbol and grade == "red" else {}
    return {
        **target, "module": module, "name": name, "proof": proof, "now": grade, "source": "1" if source else "",
        "equation": "", "memory": "1" if function.get("otherMemoryPremises") else "",
        "assumptions": pack(function.get("assumptions")), "premises": pack(function.get("premises")),
        "blockers": pack(sorted({b["class"] for b in (function.get("blockers") or [])})),
        "calls": pack(calls), "reason": reason, "given": int(certified and relies(function)),
        "worlds": int(bool(world.get("callbacksClaim"))), "member": world.get("member") or "",
        "needs": pack(world.get("callbacksNeeds")), "stored": world.get("closedTerms", ""),
        "callbacks": callback, "runtime": scope.get("runtime", ""), "inputs": pack(scope.get("inputs")),
        "output": scope.get("output", ""), "domains": pack(function.get("domains")),
        "fragment": function.get("fragment", ""), "theorem": function.get("reported", ""),
        "sourceTheorem": source, "totalReason": sentence(function.get("totalReason")),
        "retry": "1" if retry else "", "header": "1" if header else "",
        "externSymbol": symbol,
        "bodyRefinement": body.get("theorem", ""), "bodyScope": body.get("scope", ""),
        "bodyPremises": pack(body.get("premises", []) + body.get("assumptions", [])
                             + body.get("initializersRun", []) + ([body["claim"]] if body.get("claim") else [])),
        "bodyDomains": pack(body.get("domains")),
    }


def checked(path, module, commit, version, selection=None):
    """Check reporting scope separately from the axioms of the generated theorems."""
    data = path.read_bytes()
    obj = json.loads(data)
    rows = obj["functions"]
    if (obj["module"], obj["commit"], obj["leanVersion"]) != (module, commit, version):
        raise ValueError(f"{path}: wrong module, revision or toolchain")
    extra = (set(obj["trusted"]["axioms"]) - AXIOMS) | set(obj["trusted"]["csimp"])
    policy = obj["trustPolicy"]
    if ("shard" in obj or obj.get("missing") or obj.get("selection") != selection
            or set(policy["extra"]) != extra or policy["standardOnly"] != (not extra)):
        raise ValueError(f"{path}: partial report or inconsistent trust policy")
    statuses = Counter(r["status"] for r in rows)
    if (len({r["name"] for r in rows}) != len(rows) or len(rows) != obj["certified"] + obj["notCertified"]
            or (statuses["certified"], statuses["not certified"]) != (obj["certified"], obj["notCertified"])):
        raise ValueError(f"{path}: duplicate names or inconsistent totals")
    return rows, data, sorted(extra)


def archive(directory, module, data):
    """Compress each report independently for direct links on the function pages."""
    path = directory / (module_path(module) + ".json.xz")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(lzma.compress(data, preset=2))
    return hashlib.sha256(data).hexdigest()


def export(directory, out, installed, version, workers=1, retries=None, members=(), exports=None):
    """Fail closed if any installed module is missing. Publish a manifest last."""
    modules = sorted(set(installed))
    files = {p.stem: p for p in directory.glob("*.json")}
    if not modules or set(modules) != set(files):
        missing = sorted(set(modules) - set(files))
        extra = sorted(set(files) - set(modules))
        raise ValueError(f"Module inventory mismatch. Missing {missing}, extra {extra}")
    supplements = {p.stem: p for p in retries.glob("*.json")} if retries else {}
    if supplements.keys() - files.keys():
        raise ValueError("A retry has no corresponding full report")
    commit = json.loads(files[modules[0]].read_bytes())["commit"]
    if not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("Expected a full revision")
    if out.exists() and any(out.iterdir()):
        raise ValueError("Choose an empty output directory")
    out.mkdir(parents=True, exist_ok=True)
    # Reuse the transitive callback check and its validation of Lean name components.
    callbacks = Reports([directory, *members], independent=True)
    where = {name: row.module for name, row in callbacks.rows.items()}

    def collect(module):
        rows, data, trust = checked(files[module], module, commit, version)
        meta = {"names": len(rows), "compilerTrust": trust, "sha256": archive(out / "reports", module, data)}
        upgrades = {}
        if module in supplements:
            extra, raw, retry_trust = checked(supplements[module], module, commit, version, "functions")
            if retry_trust != trust:
                raise ValueError(f"{module}: a retry changed the compiler trust policy")
            base = {r["name"]: r for r in rows}
            for row in extra:
                name = row["name"]
                if (name not in base or row["nameComponents"] != base[name]["nameComponents"]
                        or row.get("implementationNameComponents") != base[name].get("implementationNameComponents")):
                    raise ValueError(f"{name}: a retry changed the declaration")
                if row["status"] == "certified" and base[name]["status"] != "certified":
                    upgrades[name] = row
            meta["retry"] = archive(out / "retries", module, raw)
        entries = [describe(module, upgrades.get(r["name"], r), where, callbacks, r["name"] in upgrades, exports)
                   for r in rows]
        return module, meta, entries

    table = out / "census.tsv"
    inventory = {}
    # Shared runtime constraints recur verbatim across thousands of functions.
    domains = {}
    with table.open("w", encoding="utf-8", newline="") as stream, ThreadPoolExecutor(workers) as pool:
        writer = csv.DictWriter(stream, COLUMNS, delimiter="\t", quoting=csv.QUOTE_NONE,
                                quotechar=None, lineterminator="\n")
        writer.writeheader()
        for module, meta, entries in pool.map(collect, modules):
            inventory[module] = meta
            for row in entries:
                for field in ("domains", "bodyDomains"):
                    if row[field]:
                        constraints = json.loads(row[field])
                        row[field] = pack([domains.setdefault(v, f"d{len(domains)}") for v in constraints])
                writer.writerow(row)
    manifest = {"commit": commit, "lean": version, "modules": inventory, "domains": {v: k for k, v in domains.items()},
                "sha256": hashlib.sha256(table.read_bytes()).hexdigest()}
    (out / "inventory.json").write_text(json.dumps(manifest, indent=1) + "\n")
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--retries", type=Path, help="selected --functions reruns")
    parser.add_argument("--members", type=Path, action="append", default=[], help="additional callback reports")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    manifest = export(args.reports, args.out, toolchain_modules(os.environ, None), version,
                      args.workers, args.retries, args.members, providers())
    print(f"{len(manifest['modules'])} modules, {sum(f['names'] for f in manifest['modules'].values())} names")


if __name__ == "__main__":
    main()
