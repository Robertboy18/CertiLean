#!/usr/bin/env python3
"""Choose the GitHub projects of the corpus: a seeded random order of the repositories in the
first 1000 results of GitHub code search for `native_decide language:Lean`, each cloned shallow,
blobless and sparse (Lean files and Lake metadata only).

    python3 sample.py SEARCH.json COUNT        # take repositories in order until COUNT are taken
    python3 sample.py --named FILES REPO...    # named projects, at most FILES files each

A repository is taken when at least one of its files with a `native_decide` use has only imports
that resolve on Lean 4.37.0 here (Lean, Std, Mathlib and its dependencies at v4.37.0, or modules
of the repository itself). Of each taken repository, at most FILES files with uses are chosen at
random (seeded); every use of a chosen file is in the corpus. sample.json records each repository
of the order that was looked at and why it was taken or skipped. sources.json gets the projects.
Local modules are found under the source directories of the project and of the git dependencies
of its lake manifest (outside the Mathlib family), and under the ancestors of the importing file
(nested Lake projects); a file whose imports need more than MAX_LOCAL local modules is not taken.
"""

import json
import pathlib
import random
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from lex import occurrences  # noqa: E402
from run import CORPUS_DIR, SOURCES, load, save, split_header, module_exists, module_path  # noqa: E402

SEED = 20261221
FILES = 3
MAX_LOCAL = 150  # a file whose imports need more local modules than this is not taken (build time)
EXCLUDE = {"leanprover/lean4", "leanprover-community/mathlib4"}  # taken whole elsewhere
# Lake packages that Mathlib v4.37.0 brings (its own build); other git dependencies are cloned.
LIBRARY_PACKAGES = {"mathlib", "batteries", "aesop", "qq", "plausible", "proofwidgets", "importgraph",
                    "leansearchclient", "cli"}


def git(*args, cwd=None):
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, timeout=900)


def clone(repo):
    d = CORPUS_DIR / "gh" / repo.replace("/", "__")
    if not (d / ".git").exists():
        d.parent.mkdir(parents=True, exist_ok=True)
        r = git("clone", "-q", "--depth", "1", "--filter=blob:none", "--no-checkout",
                f"https://github.com/{repo}", str(d))
        if r.returncode:
            return None, f"clone failed: {r.stderr.strip()[:200]}"
        git("sparse-checkout", "set", "--no-cone", "*.lean", "lakefile*", "lake-manifest.json",
            "lean-toolchain", cwd=d)
        r = git("checkout", "-q", cwd=d)
        if r.returncode:
            return None, f"checkout failed: {r.stderr.strip()[:200]}"
    return d, None


def submodule(d, package):
    """The git package of the submodule of `d` that contains the directory of the path package
    `package` (with its subDir inside the submodule), or None."""
    modules = git("show", "HEAD:.gitmodules", cwd=d).stdout
    for path, url in re.findall(r"path\s*=\s*(\S+)\s*\n\s*url\s*=\s*(\S+)", modules):
        sub = package["dir"]
        if sub == path or sub.startswith(path + "/"):
            tree = git("ls-tree", "HEAD", path, cwd=d).stdout.split()
            if len(tree) >= 3 and tree[1] == "commit":
                return {"name": package["name"], "type": "git", "url": url, "rev": tree[2],
                        "subDir": sub[len(path):].strip("/")}
    return None


def dependencies(d):
    """The git dependencies of the lake manifest of `d` outside LIBRARY_PACKAGES, each cloned
    (shallow, blobless, sparse) at its manifest revision: a list of {name, url, rev, dir}, or the
    reason one is not available."""
    manifest = d / "lake-manifest.json"
    if not manifest.exists():
        return [], None
    try:
        packages = json.loads(manifest.read_text())["packages"]
    except (ValueError, KeyError):
        return [], None
    deps = []
    for p in packages:
        name = p.get("name", "").strip("«»")
        if p.get("type") == "path" and not (d / p.get("dir", "")).exists():
            # A path dependency in a git submodule: the submodule's repository at its recorded commit.
            p = submodule(d, p)
            if p is None:
                continue
        if name.lower() in LIBRARY_PACKAGES or p.get("type") != "git" or not p.get("rev"):
            continue
        dep = CORPUS_DIR / "deps" / f"{name}@{p['rev'][:12]}"
        if not (dep / ".git").exists():
            dep.mkdir(parents=True, exist_ok=True)
            steps = [("init", "-q"), ("remote", "add", "origin", p["url"]),
                     ("sparse-checkout", "set", "--no-cone", "*.lean", "lakefile*", "lean-toolchain"),
                     ("fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", p["rev"]),
                     ("checkout", "-q", "FETCH_HEAD")]
            for step in steps:
                r = git(*step, cwd=dep)
                if r.returncode:
                    subprocess.run(["rm", "-rf", str(dep)])
                    return deps, f"dependency {name} not available: {r.stderr.strip()[:160]}"
        root = dep / p.get("subDir", "") if p.get("subDir") else dep
        deps.append({"name": name, "url": p["url"], "rev": p["rev"],
                     "dir": str(root.relative_to(CORPUS_DIR))})
    return deps, None


def src_roots(d):
    """The source directories of the Lake project in `d`: itself and each `srcDir` of its lakefile."""
    roots = [d]
    for lf in list(d.glob("lakefile.lean")) + list(d.glob("lakefile.toml")):
        for m in re.finditer(r'srcDir\s*:?=\s*"([^"]+)"', lf.read_text(errors="replace")):
            if d / m.group(1) not in roots:
                roots.append(d / m.group(1))
    return roots


def locate(d, roots, importer, m):
    """The file of local module `m` imported by `importer`: under a source root (of the project or
    of a dependency), else under the directory of the importer or one of its ancestors in `d` (a
    nested Lake project)."""
    rel = module_path(m, ".lean")
    bases = list(roots)
    parent = importer.parent
    while parent != d and d in parent.parents:
        bases.append(parent)
        parent = parent.parent
    return next((b / rel for b in bases if (b / rel).exists()), None)


def resolve(d, roots, importer, cache):
    """(None or the reason why not, the local modules: name -> path) for the imports of `importer`,
    recursively through local modules. `cache` memoizes per file."""
    if importer in cache:
        return cache[importer]
    cache[importer] = (None, {})  # an import cycle adds nothing
    imports, _, _ = split_header(importer.read_text(errors="replace"))
    why, modules = None, {}
    for m in imports:
        local = locate(d, roots, importer, m)
        if local is not None:
            modules[m] = str(local.relative_to(CORPUS_DIR))
            if split_header(local.read_text(errors="replace"))[2]:
                why = f"local module {m} is a prelude file"
                break
            why, sub = resolve(d, roots, local, cache)
            if why:
                break
            for n, q in sub.items():
                if modules.setdefault(n, q) != q:
                    why = f"module {n} resolves to two files"
            if why:
                break
        elif module_exists(m):
            continue
        elif m.split(".")[0] in ("Mathlib", "Batteries", "Aesop", "Plausible", "Qq"):
            continue  # adapted to the library root
        elif m.startswith("Std.") and module_exists("Batteries." + m[4:]):
            continue
        else:
            why = f"import {m} is not available"
            break
    cache[importer] = (why, modules)
    return why, modules


def look(repo, files_per_repo, sources):
    """The sample entry of `repo`; a taken repository is added to `sources`."""
    entry = {"repo": repo, "taken": False}
    d, why = clone(repo)
    if d is None:
        entry["reason"] = why
        return entry
    entry["commit"] = git("rev-parse", "HEAD", cwd=d).stdout.strip()
    tc = d / "lean-toolchain"
    entry["toolchain"] = tc.read_text().strip() if tc.exists() else None
    deps, missing = dependencies(d)
    entry["dependencies"] = deps
    roots = src_roots(d) + [r for dep in deps for r in src_roots(CORPUS_DIR / dep["dir"])]
    files = []
    for p in sorted(d.rglob("*.lean")):
        if ".lake" in p.parts or p.name.startswith("lakefile"):
            continue
        src = p.read_text(errors="replace")
        if "native" in src and occurrences(src):
            files.append(str(p.relative_to(d)))
    entry["files_with_uses"] = len(files)
    ok, reasons, closures, cache = [], {}, {}, {}
    for f in files:
        if split_header((d / f).read_text(errors="replace"))[2]:
            why = "a prelude file"
        else:
            why, closures[f] = resolve(d, roots, d / f, cache)
            if not why and len(closures[f]) > MAX_LOCAL:
                why = f"its imports need more than {MAX_LOCAL} local modules"
        if why:
            reasons[f] = why
        else:
            ok.append(f)
    entry["resolvable"] = len(ok)
    if not files:
        entry["reason"] = "no native_decide use in code (only in comments or strings)"
    elif not ok and missing:
        entry["reason"] = missing
    elif not ok:
        entry["reason"] = "no file with uses has resolvable imports: " + \
            "; ".join(sorted(set(reasons.values()))[:3])
    else:
        chosen = sorted(random.Random(f"{SEED}/{repo}").sample(ok, min(files_per_repo, len(ok))))
        modules, dropped = {}, []
        for f in list(chosen):
            if any(modules.get(m, p) != p for m, p in closures[f].items()):
                chosen.remove(f)  # imports a module name that another chosen file resolves elsewhere
                dropped.append(f)
                continue
            modules.update(closures[f])
        entry.update(taken=True, chosen=chosen)
        selection = f"{len(chosen)} of the {len(ok)} files with uses and resolvable imports, at " \
                    f"random (seed {SEED}/{repo})"
        if dropped:
            entry["dropped"] = dropped
            selection += f"; {len(dropped)} more dropped: a module name of another chosen file"
        name = repo.replace("/", "__")
        sources["projects"] = [p for p in sources["projects"] if p["name"] != name]
        sources["projects"].append({
            "name": name, "repo": f"https://github.com/{repo}", "dir": str(d.relative_to(CORPUS_DIR)),
            "commit": entry["commit"], "toolchain": entry["toolchain"], "selection": selection,
            "files": chosen, "dependencies": deps, "modules": modules})
        save(SOURCES, sources)
    return entry


def show(entry):
    print(f"{entry['repo']}: " + (f"taken {entry['chosen']}" if entry["taken"] else entry.get("reason")),
          flush=True)


def main():
    if sys.argv[1] == "--named":
        # Named projects: python3 sample.py --named FILES REPO... (recorded under "named").
        files_per_repo, repos = int(sys.argv[2]), sys.argv[3:]
        sample = load(HERE / "sample.json", {})
        sources = load(SOURCES, {"projects": []})
        named = sample.setdefault("named", [])
        for repo in repos:
            if any(x["repo"] == repo for x in named):
                continue
            entry = dict(look(repo, files_per_repo, sources), files_per_repo=files_per_repo)
            named.append(entry)
            save(HERE / "sample.json", sample)
            show(entry)
        return
    search, count = sys.argv[1], int(sys.argv[2])
    hits = json.loads(pathlib.Path(search).read_text())
    repos = sorted({h["repo"] for h in hits} - EXCLUDE)
    rng = random.Random(SEED)
    rng.shuffle(repos)
    sample = load(HERE / "sample.json", {"seed": SEED, "files_per_repo": FILES, "search": search,
                                         "order": repos, "looked": []})
    looked = {x["repo"] for x in sample["looked"]}
    sources = load(SOURCES, {"projects": []})
    taken = sum(x["taken"] for x in sample["looked"])
    for repo in repos:
        if taken >= count:
            break
        if repo in looked:
            continue
        entry = look(repo, FILES, sources)
        taken += entry["taken"]
        sample["looked"].append(entry)
        save(HERE / "sample.json", sample)
        show(entry)


if __name__ == "__main__":
    main()
