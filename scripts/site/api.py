"""Extract a revision-bound Lean API index from the package builds.

Run from a clean source checkout after building the libraries. The export goes
outside the site. Only rendered reference pages and a compact search index ship.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
CORE = {"CertiLean": "", "CertiLeanExamples": "", "CertiLeanCertify": ""}
PACKAGES = {
    **CORE,
    "CertiLeanAsm": "packages/Asm",
    "CertiLeanFloat": "packages/Float",
    "CertiLeanHardware": "packages/Float/Hardware",
    "CertiLeanFloatAsm": "packages/Float/Assembly",
    "CertiLeanMeta": "packages/MetaAsm",
}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True)


def sources(repo, revision, roots):
    """Return the source and Git object ID of every selected Lean module."""
    if not roots or not set(roots) <= PACKAGES.keys():
        raise ValueError("unknown or empty API package selection")
    prefixes = {str(Path(PACKAGES[root]) / root): root for root in roots}
    result = {}
    lines = git(repo, "-c", "core.quotePath=false", "ls-tree", "-r", revision)
    for line in lines.splitlines():
        if not line.endswith(".lean"):
            continue
        meta, path = line.split("\t", 1)
        stem = path.removesuffix(".lean")
        for prefix, root in prefixes.items():
            if stem == prefix or stem.startswith(prefix + "/"):
                name = root + stem[len(prefix):].replace("/", ".")
                if name in result:
                    raise ValueError(f"duplicate module {name}")
                result[name] = (path, meta.split()[-1])
                break
    missing = set(roots) - {m.split(".")[0] for m in result}
    if missing:
        raise ValueError(f"no Lean sources for {sorted(missing)}")
    return result


def fingerprint(records):
    data = json.dumps(records, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(data.encode()).hexdigest()


def read_export(directory, repo, revision):
    """Reject mixed snapshots, missing modules and duplicate module records."""
    directory = Path(directory)
    manifest = json.loads((directory / "api.json").read_text())
    roots = manifest["roots"]
    if not CORE.keys() <= set(roots):
        raise ValueError("the reference must include library, examples and CLI")
    records = sources(repo, revision, roots)
    if fingerprint(records) != manifest["sources"]:
        raise ValueError("API source revision differs from the documented source")
    modules = {}
    for root in roots:
        path = directory / f"{root}.jsonl"
        with path.open("rb") as stream:
            digest = hashlib.sha256()
            for line in stream:
                digest.update(line)
                data = json.loads(line)
                name = data["module"]
                if name not in records or name.split(".")[0] != root or name in modules:
                    raise ValueError(f"unexpected or repeated API module {name}")
                data["path"] = records[name][0]
                modules[name] = data
        if digest.hexdigest() != manifest["hashes"][root]:
            raise ValueError(f"changed API data for {root}")
    if records.keys() != modules.keys():
        raise ValueError(f"missing API modules {sorted(records.keys() - modules.keys())[:8]}")
    return modules


def capture(directory, roots, *, rebuild):
    revision = git(REPO, "rev-parse", "HEAD").strip()
    records = sources(REPO, revision, roots)
    directory.mkdir(parents=True, exist_ok=True)
    hashes = {}
    for root in roots:
        cwd = REPO / PACKAGES[root]
        names = sorted(m for m in records if m.split(".")[0] == root)
        if rebuild:
            subprocess.run(["lake", "build", root], cwd=cwd, check=True)
        # Import all local modules explicitly. A library root need not import every leaf.
        header = "".join(f"import {name}\n" for name in names)
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Extract.lean"
            file.write_text(header + (HERE / "Api.lean").read_text())
            data = directory / f"{root}.jsonl"
            env = dict(os.environ, API_ROOT=root, API_OUT=str(data.resolve()))
            subprocess.run(["lake", "env", "lean", str(file)], cwd=cwd, check=True, env=env)
        with data.open("rb") as stream:
            hasher = hashlib.sha256()
            for line in stream:
                hasher.update(line)
            hashes[root] = hasher.hexdigest()
        print(f"{root} · {len(names)} modules", flush=True)
    if git(REPO, "rev-parse", "HEAD").strip() != revision:
        raise ValueError("the revision changed during extraction")
    paths = [s for root in roots for s in (str(Path(PACKAGES[root]) / root),
                                         str(Path(PACKAGES[root]) / (root + ".lean")))]
    if git(REPO, "status", "--porcelain", "--", *paths).strip():
        raise ValueError("uncommitted library edits during API export")
    manifest = {"roots": roots, "sources": fingerprint(records), "hashes": hashes}
    (directory / "api.json").write_text(json.dumps(manifest, indent=2) + "\n")
    read_export(directory, REPO, revision)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--packages", action="store_true", help="include all optional library packages")
    parser.add_argument("--built", action="store_true", help="use libraries already built at this revision")
    args = parser.parse_args()
    capture(args.out.resolve(), list(PACKAGES if args.packages else CORE), rebuild=not args.built)
