#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The evidence of one Lean invocation (README.md here, "The release record").

    python3 audit/bridge/certify/evidence.py run --name <name> --log <log> --source <file.lean>
        --olean <file.olean> --root <label>=<dir>... --theorem <constant>... -- <lean command>...

`run` is the one command that compiles <source> to <olean> and checks the axioms of its theorems.
It runs the Lean command once (its stdout and stderr to <log>, as `> <log> 2>&1`).  The source
ends with `#print axioms <constant>` for each --theorem and an #eval that prints `lean import
<module> <path>` for every module of its import closure, the path of its .olean as Lean's own
resolution finds it (Lean.findOLean over the search path of the invocation: the files that it
loaded), and `lean search <entry>` for each entry of that search path (Lean.searchPathRef, the
LEAN_PATH entries and the toolchain's lib/lean); each name and path
in olean.py's reversible text form (`encode`, `encode_path`), and `lean import-unsupported` for a
name with a numeric component.  When the command exits 0, `run` checks, in the same process:

  - every logged import and every logged search path entry lies under one of the --root
    directories (lit, certify, lake, toolchain: the LEAN_PATH entries) and the import's .olean
    exists;
  - the logged file of each import is its resolution over the logged
    search path by Lean's own rule (olean.py's `resolve`, Lean.findOLean: the first entry with
    the module's root package), and <olean> is the resolution of one module name over it (the
    name an exporter loads it by, `evidence module`);
  - the logged imports are exactly the transitive import closure of
    <olean>: the import lists of the .olean headers (olean.py), read recursively from the
    import list of the .olean that this command wrote, each module resolved over the logged
    search path; a module that Lean's importModules loads and the #eval did not print (or one
    printed that it does not load) is a problem, so completeness does not rest on the #eval;
  - every logged name decodes (olean.py) and is supported (`check_name`:
    no component `.`, `..`, or with `/` or NUL; no numeric component): any other name fails closed;
  - neither the source nor any file of an import's artifact manifest (
    olean.py's `manifest`, every file that Lean 4.35's importModules reads for the module: the
    .olean, its .olean.server and .olean.private when the module is a `module` file, and its
    .ir.sig and .ir when the .ir.sig exists) changed since the start of the command (its ctime
    before the start, so the bytes hashed below are the bytes that Lean read; a file created and
    removed again while Lean ran is not seen);
  - every existing file of the artifact manifest of <olean> changed after the start (ctime, which
    no `touch` can move back): this invocation wrote it (an .ir.sig left beside it by an older
    build, which an exporter would load with it, is refused);
  - each --theorem has its #print axioms line, with no axiom but propext, Classical.choice and
    Quot.sound;

and appends to <log> one evidence block (the log is never stamped twice: the command writes it):

  evidence begin v3
  evidence started <ns>                  the time before the command started
  evidence root <label> <dir>            each --root
  evidence search <label> <path>         each logged search path entry, in order, relative to its
                                         root (`.` the root itself)
  evidence module <name>                 the module that <olean> is the resolution of
  evidence source <sha256>               of <source>
  evidence olean <sha256>                of the artifact manifest of <olean> (olean.py's `digest`:
                                         the sha256 of the lines `<part> <sha256>`, or `<part>
                                         absent`, of the manifest)
  evidence import <module> <label> <path relative to the root> <sha256>
                                         per logged import, in Lean's order: the sha256 of its
                                         artifact manifest, the same way
  evidence axioms <constant> <axioms, `, `-separated, or none>
  evidence end <n> imports <k> theorems output <sha256 of the log before the block>

(each <name>, <module> and <path> in olean.py's text form, `encode` and `encode_path`).

It prints `lean <name>: ok, <the last line of Lean's output>`, one line `lean <name>: <constant>
axioms: <axioms>` per theorem and `lean <name>: evidence: ...`, and exits 0; or prints `lean
<name>: FAILED: <reason>` (with the log when Lean failed or an axiom is unexpected) and exits 1,
the block not written.

    python3 audit/bridge/certify/evidence.py bind --name <name> --log <log> --pairs <pairs>
        --step <step.ndjson> --dir <dir> --run <the log of evidence.py run> --lean-path <LEAN_PATH>
        --sysroot <dir> --root <label>=<dir>... --olean <module>=<file.olean>... -- <export command>...

`bind` is the one command that binds each Lean theorem of
<pairs> (lines `THEOREM STATEMENT MODULE`, certify's rocq/bind.txt) to the statement that Rocq
imports from <step.ndjson>.  For each pair it runs `<export command> MODULE -- THEOREM` once (the
export of THEOREM alone, stdout to <dir>/proof-THEOREM.ndjson, stderr to <log>), then
audit/bridge/scripts/bind_statement.py --list <pairs> <dir> <step.ndjson> (the checker:
THEOREM's type is the constant STATEMENT, STATEMENT's closure is the same, declaration for
declaration, in the proof export and in <step.ndjson>, the proof declares no axiom but Lean's
three; its output to <log>).  The export command runs with the environment variables LEAN_PATH =
<LEAN_PATH> and LEAN_SYSROOT = <dir>, which `bind` sets itself (a command that sets either is
refused), so the exporter's search path is the recorded one: lean4export's main is
`initSearchPath (<- findSysroot)` (lean4export's Main.lean), the LEAN_PATH
entries then <dir>/lib/lean (Lean/Util/Path.lean).  Before the export it checks
 that every entry of that search path lies under a --root, that each
MODULE resolves over it (Lean's rule, olean.py) to its --olean file (a same-named .olean earlier
in the search path, a shadowed module, is a problem), and that the transitive import closure of
each MODULE over it (the .olean headers, olean.py) is, module for module, the file that the Lean
run of --run loaded (its evidence block: same path, same digest of the artifact manifest as
hashed there).  The export command gets each MODULE as a Lean name literal (olean.py's `lit`).
When every command exits 0 it checks, in the same process, that <step.ndjson> and every file of
the artifact manifest of every module of those closures did not change since the start (ctime)
and that the checker's digests name every pair, appends to <log>

  evidence begin bind v3
  evidence started <ns>
  evidence root <label> <dir>            each --root
  evidence search <label> <path>         each entry of the exporter's search path, in order
  evidence step <sha256>                 of <step.ndjson>
  evidence olean <module> <sha256>       of the artifact manifest of each --olean
  evidence loaded <module> <n>           each MODULE: the number of modules of its closure
  evidence pair <theorem> <statement> <module> <sha256 of the proof export> <its lines>
  evidence end bind <n> pairs output <sha256 of the log before the block>

removes the proof exports (their sha256 stay in the block), prints `bind <name>: ok, ...` and
exits 0; or prints `bind <name>: FAILED: <reason>` (with the log) and exits 1, the block not
written (a refusal before the export leaves <log> with its reason and no block).
`verify_bind(log, step, oleans, roots, run)` reads the block back: (problems, record), the step
and the artifact manifest of each .olean recomputed now (`oleans`: {module: path}), and over the recorded search path
(each root label in `roots`, else at its recorded directory) each MODULE's resolution now is its
file in `oleans` and every module of its transitive closure now resolves to the file of the Lean
run's record `run` (verify's record of the Lean run's log as it is now: `files`), with the bytes
that that log hashed; record pairs
({theorem: (statement, module)}), closures ({statement: (constants, digest)}, from the
checker's lines in the log) and loaded ({module: the number of modules of its closure}).

`verify(log, source, olean, roots)` (release.py) reads the block back and recomputes every hash
from the files as they are now, each root label mapped to the directory that the reader reads
(`roots`; a label not in it at its recorded directory, as the toolchain): it returns (problems,
record).  A log without exactly one v3 block at its end (a log of the producer),
an output that is not the hashed one, logged imports other than the block's, a direct import of
the source missing from the closure, a source whose hash differs, an .olean or import whose
artifact manifest differs (a file of it changed, removed or added), an unsupported name, an import
whose hashed file is not its resolution now over the recorded search path (a module shadowed
since), or block imports other than the transitive closure of <olean> now (its .olean headers),
is a problem: the evidence is stale and is not counted.  The record gives the axioms of each theorem as
the Lean output prints them; the reader judges them (release.py: an axiom but Lean's three is an
inconsistency).  The hashes bind the files to the invocation; they are not a signature (whoever
can write the log can write a block).
"""
import hashlib
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import olean as ol  # noqa: E402
from olean import OleanError, closure, imports as olean_imports, resolve, search_path  # noqa: E402

LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^lean import (\S+) (\S+)$", re.M)
SEARCH = re.compile(r"^lean search (\S*)$", re.M)
UNSUPPORTED = re.compile(r"^lean import-unsupported (.*)$", re.M)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def digest_of(olean):
    """The sha256 of the artifact manifest of the module whose .olean is `olean` (olean.py's
    `manifest`: every file that Lean's importModules reads for it), or None without a readable .olean."""
    return ol.digest(olean)


def resolved(search, module):
    """resolve, None for a name that olean.py refuses (each caller reports the name itself)."""
    try:
        return resolve(search, module)
    except OleanError:
        return None


def decoded(pairs, problems):
    """The (name, path) lines of the log with each path decoded (olean.py); a line whose name or
    path is not in olean.py's form is a problem."""
    out = []
    for m, p in pairs:
        try:
            ol.decode(m)
            out.append((m, ol.decode_path(p)))
        except OleanError as e:
            problems.append(f"the logged import line of {m}: {e}")
    return out


def squash(text):
    return " ".join(text.split())


def axioms_of(output, constant):
    """The axioms that `#print axioms <constant>` printed in `output`, or None without its line."""
    t = squash(output)
    q = re.escape(f"'{constant}'")
    m = re.search(q + r" depends on axioms: \[([^]]*)\]", t)
    if m:
        return [a.strip() for a in m.group(1).split(",") if a.strip()]
    if re.search(q + r" does not depend on any axioms", t):
        return []
    return None


def label_of(path, roots, root_itself=False):
    """(label, relative path) of `path` under one of `roots` ((label, dir) pairs), or None; the
    root directory itself (relative path `.`) only when `root_itself`."""
    real = os.path.realpath(path)
    for label, d in roots:
        rel = os.path.relpath(real, os.path.realpath(d))
        if rel != ".." and not rel.startswith(".." + os.sep) and (rel != "." or root_itself):
            return label, rel
    return None


def same(a, b):
    """Whether the paths `a` and `b` (None: no path) are the same file."""
    return a is not None and b is not None and os.path.realpath(a) == os.path.realpath(b)


def module_of(olean, search):
    """The module name whose resolution over `search` (Lean's rule, olean.py) is the file `olean`,
    or None."""
    real = os.path.realpath(olean)
    for p in search:
        rel = os.path.relpath(real, os.path.realpath(p))
        if rel == ".." or rel.startswith(".." + os.sep) or not rel.endswith(".olean"):
            continue
        name = ol.name_of_path(rel)
        if name is not None and same(resolved(search, name), olean):
            return name
    return None


def closure_problems(search, olean, files, what, cache=None):
    """The problems of `files` ({module: path}) as the transitive import closure of the module
    whose .olean is `olean`, over `search`: the import lists of the .olean headers (olean.py),
    read recursively from `olean`'s own; `what` says where `files` come from ("logged")."""
    try:
        manifest = closure(search, olean_imports(olean), cache)
    except OleanError as e:
        return [f"the import closure of {olean} (its .olean headers): {e}"]
    want = {m: p for m, p in manifest}
    lost = [m for m in want if m not in files]
    extra = [m for m in files if m not in want]
    moved = [f"{m} ({files[m]}; the closure: {want[m]})" for m in want if m in files and not same(files[m], want[m])]
    problems = []
    if lost:
        problems.append(f"{len(lost)} of the {len(want)} modules of the transitive import closure of {olean} (the import "
                        f"lists of its .olean headers, read recursively) are not {what}: {' '.join(lost[:3])}"
                        + (" ..." if len(lost) > 3 else ""))
    if extra:
        problems.append(f"the {what} imports {' '.join(extra[:3])}" + (" ..." if len(extra) > 3 else "") +
                        f" are not in the transitive import closure of {olean} (its .olean headers)")
    if moved:
        problems.append(f"{len(moved)} {what} imports are not the files of the closure: {'; '.join(moved[:3])}")
    return problems


def imports_of(source_text):
    """The direct imports of a Lean source (its `import` lines), each in olean.py's text form; a
    line is split into names by olean.py's `split_imports` (whitespace inside «» is part of the
    component). Used by both the run (`collect`) and the record (`verify`)."""
    return [ol.encode(ol.parse_ident(mod)) for m in re.finditer(r"^import\s+(.+)$", source_text, re.M)
            for mod in ol.split_imports(m.group(1))]


def collect(output, started, source, olean, roots, theorems):
    """The problems of one finished invocation, and its evidence block (a list of lines)."""
    problems = []
    logged = decoded(IMPORT.findall(output), problems)
    if not IMPORT.findall(output):
        problems.append("the log prints no `lean import` line (the source has no closure #eval)")
    problems += [f"the import {m} has a name that olean.py does not support (a numeric component)"
                 for m in UNSUPPORTED.findall(output)]
    searched = []
    for p in SEARCH.findall(output):
        try:
            searched.append(ol.decode_path(p))
        except OleanError as e:
            problems.append(f"the logged search path entry: {e}")
    if not searched:
        problems.append("the log prints no `lean search` line (the source's #eval prints no search path)")
    if os.stat(source).st_ctime_ns >= started:
        problems.append(f"{source} changed after the start of the command")
    if not os.path.exists(olean):
        return problems + [f"no {olean}"], []
    root_digest = digest_of(olean)
    if root_digest is None:
        return problems + [f"{olean} is not a readable .olean"], []
    # Every file of the root's manifest (an .ir.sig left beside it included) was
    # written by this command.
    for f in ol.present(olean):
        if os.stat(f).st_ctime_ns < started:
            problems.append(f"{f} was not written by this command (changed before its start)")
    block = ["evidence begin v3", f"evidence started {started}"]
    block += [f"evidence root {label} {os.path.realpath(d)}" for label, d in roots]
    for p in searched:
        where = label_of(p, roots, root_itself=True) if p else None
        if where is None:
            problems.append(f"the search path entry {p!r} lies under no root")
            continue
        block.append(f"evidence search {where[0]} {ol.encode_path(where[1])}")
    if len(block) - 2 - len(roots) != len(searched):
        searched = []
    module = module_of(olean, searched) if searched else None
    if searched and module is None:
        problems.append(f"{olean} is not the resolution of any module name over the logged search path (no exporter "
                        "loads it by name)")
    if module is not None:
        block.append(f"evidence module {module}")
    block += [f"evidence source {sha256_file(source)}", f"evidence olean {root_digest}"]
    seen, files = set(), {}
    for m, path in logged:
        where = label_of(path, roots)
        if where is None:
            problems.append(f"the import {m} ({path}) lies under no root")
            continue
        if m in seen:
            problems.append(f"the import {m} is logged twice")
        seen.add(m)
        files[m] = path
        why = ol.check_name(m)
        if why:
            problems.append(why)
            continue
        if searched:
            r = resolved(searched, m)
            if not same(r, path):
                problems.append(f"the logged file {path} of the import {m} is not its resolution over the logged search "
                                f"path ({r})")
        h = digest_of(path)
        if h is None:
            problems.append(f"no readable .olean of the import {m} at {path}")
            continue
        changed = [p for p in ol.present(path) if os.stat(p).st_ctime_ns >= started]
        if changed:
            problems.append(f"{changed[0]} (of the import {m}) changed after the start of the command")
        block.append(f"evidence import {m} {where[0]} {ol.encode_path(where[1])} {h}")
    missing = [m for m in imports_of(open(source, encoding="utf-8", errors="replace").read()) if m not in seen]
    if missing:
        problems.append(f"the direct imports {' '.join(missing)} of {source} are not in the logged closure")
    if logged and searched:
        problems += closure_problems(searched, olean, files, "logged")
    for t in theorems:
        a = axioms_of(output, t)
        if a is None:
            problems.append(f"the log prints no axioms of {t}")
            continue
        extra = [x for x in a if x not in LEAN_AXIOMS]
        if extra:
            problems.append(f"unexpected axioms of {t}: {', '.join(extra)}")
        block.append(f"evidence axioms {t} {', '.join(a) or 'none'}")
    return problems, block


def run(argv):
    if "--" not in argv:
        sys.exit(__doc__)
    i = argv.index("--")
    opts, cmd = argv[:i], argv[i + 1:]
    name, log, source, olean, roots, theorems = None, None, None, None, [], []
    k = 0
    while k < len(opts):
        o, v = opts[k], (opts[k + 1] if k + 1 < len(opts) else None)
        if v is None:
            sys.exit(__doc__)
        if o == "--name":
            name = v
        elif o == "--log":
            log = v
        elif o == "--source":
            source = v
        elif o == "--olean":
            olean = v
        elif o == "--root" and "=" in v:
            roots.append(tuple(v.split("=", 1)))
        elif o == "--theorem":
            theorems.append(v)
        else:
            sys.exit(__doc__)
        k += 2
    if not (name and log and source and olean and roots and theorems and cmd):
        sys.exit(__doc__)
    started = time.time_ns()
    with open(log, "wb") as fh:
        code = subprocess.call(cmd, stdout=fh, stderr=subprocess.STDOUT)
    with open(log, "rb") as fh:
        data = fh.read()
    output = data.decode("utf-8", errors="replace")
    if code != 0:
        print(f"lean {name}: FAILED: exit {code}")
        print(output, end="")
        return 1
    last = output.rstrip("\n").rsplit("\n", 1)[-1]
    print(f"lean {name}: ok, {last}")
    problems, block = collect(output, started, source, olean, roots, theorems)
    if problems:
        print(f"lean {name}: FAILED: {'; '.join(problems)}")
        if any(p.startswith("unexpected axioms") or p.startswith("the log prints no") for p in problems):
            print(output, end="")
        return 1
    n = sum(1 for b in block if b.startswith("evidence import "))
    sep = b"" if data.endswith(b"\n") or not data else b"\n"
    block.append(f"evidence end {n} imports {len(theorems)} theorems output {hashlib.sha256(data + sep).hexdigest()}")
    with open(log, "ab") as fh:
        fh.write(sep + "".join(b + "\n" for b in block).encode())
    for b in block:
        if b.startswith("evidence axioms "):
            _, _, t, a = b.split(" ", 3)
            print(f"lean {name}: {t} axioms: {a}")
    counts = {}
    for b in block:
        if b.startswith("evidence import "):
            counts[b.split()[3]] = counts.get(b.split()[3], 0) + 1
    olean_hash = next(b.split()[2] for b in block if b.startswith("evidence olean "))
    parts = ol.describe(olean)
    module = next(b.split()[2] for b in block if b.startswith("evidence module "))
    k = sum(1 for b in block if b.startswith("evidence search "))
    print(f"lean {name}: evidence: {n} imports ({', '.join(f'{v} {k}' for k, v in counts.items())}), each the "
          f"resolution of its module over the {k} entries of the search path and together the transitive import closure "
          f"of {module} (its .olean headers), each with its artifact manifest; {olean}: artifact manifest ({parts}) "
          f"sha256 {olean_hash[:16]}, appended to {log}")
    return 0


def read_block(log, head, end_words):
    """(problems, lines of the block, the output before it) of the one evidence block at the end
    of `log`, whose first line is `head` and whose last line has `end_words` words."""
    if not os.path.exists(log):
        return [f"no {log}"], None, None
    with open(log, "rb") as fh:
        data = fh.read()
    begins = [m.start() for m in re.finditer(rb"^evidence begin", data, re.M)]
    if not begins:
        return [f"{log} has no evidence block (" + ("a log of an older lean step, or not of an evidence.py run)"
                                                   if "bind" not in head else "not a log of evidence.py bind)")], None, None
    if len(begins) > 1:
        return [f"{log} has {len(begins)} evidence blocks"], None, None
    lines = data[begins[0]:].decode("utf-8", errors="replace").rstrip("\n").split("\n")
    if lines[0] != head or len(lines[-1].split(" ")) != end_words or lines[-1].split(" ")[:2] != ["evidence", "end"]:
        return [f"{log}: its evidence block is not `{head}` ... `evidence end` at the end of the log"
                + (" (a log of the producer's format v1)" if lines[0] in ("evidence begin v1", "evidence begin bind v1")
                   else " (a log of the producer's format v2: no artifact manifest)"
                   if lines[0] in ("evidence begin v2", "evidence begin bind v2") else "")], None, None
    return [], lines, data[:begins[0]]


def parse_run(log):
    """(problems, rec, output): the evidence block of a log of `run`, parsed (no file read but the
    log); rec: started, roots ({label: dir}), search ([(label, path)]), module, source, olean,
    imports ([(module, label, path, digest)]), axioms ({constant: list}), theorems, end (words)."""
    problems, lines, output = read_block(log, "evidence begin v3", 8)
    if problems:
        return problems, None, None
    end = lines[-1].split(" ")
    if not (end[3] == "imports" and end[5] == "theorems" and end[6] == "output"):
        return [f"{log}: its evidence block is not `evidence begin v3` ... `evidence end` at the end of the log"], None, None
    rec = {"roots": {}, "search": [], "imports": [], "axioms": {}, "theorems": [], "end": end}
    for ln in lines[1:-1]:
        w = ln.split(" ")
        try:
            if len(w) == 3 and w[1] == "module":
                ol.decode(w[2])
            if len(w) == 4 and w[1] == "search":
                w[3] = ol.decode_path(w[3])
            if len(w) == 6 and w[1] == "import":
                ol.decode(w[2])
                w[4] = ol.decode_path(w[4])
        except OleanError as e:
            return [f"{log}: a malformed evidence line ({e}): {ln}"], None, None
        if len(w) == 3 and w[1] in ("started", "module"):
            rec[w[1]] = w[2]
        elif len(w) >= 4 and w[1] == "root":
            rec["roots"][w[2]] = " ".join(w[3:])
        elif len(w) == 4 and w[1] == "search":
            rec["search"].append((w[2], w[3]))
        elif len(w) == 3 and w[1] in ("source", "olean"):
            rec[w[1]] = w[2]
        elif len(w) == 6 and w[1] == "import":
            rec["imports"].append((w[2], w[3], w[4], w[5]))
        elif len(w) >= 4 and w[1] == "axioms":
            rec["theorems"].append(w[2])
            rec["axioms"][w[2]] = [] if w[3:] == ["none"] else [x.strip() for x in " ".join(w[3:]).split(",")]
        else:
            return [f"{log}: a malformed evidence line: {ln}"], None, None
    if not all(k in rec for k in ("started", "source", "olean", "module")) or not rec["search"]:
        return [f"{log}: its evidence block has no started, module, search, source or olean line"], None, None
    return [], rec, output


def at_roots(rec, roots):
    """(search, files) of a parsed block: the search path ([path], None at an unknown root) and the
    files of its imports ({module: path}) with each root label at `roots` (a dict), else at its
    recorded directory."""
    def at(label, rel):
        d = roots.get(label, rec["roots"].get(label))
        return None if d is None else os.path.normpath(os.path.join(d, rel))
    return [at(label, rel) for label, rel in rec["search"]], {m: at(label, rel) for m, label, rel, _ in rec.get("imports", [])}


def verify(log, source, olean, roots):
    """(problems, record) of the evidence block of `log` against `source`, `olean` and the imports
    as they are now, each root label in `roots` (a dict) resolved there.  record: imports (their
    number), labels ({label: number}), olean (its sha256), axioms ({constant: list, as the Lean
    output prints them}), theorems (in the block's order), module (the name of `olean`), search
    (the recorded search path now) and files ({module: real path now} of every import and of the
    module itself: what an exporter over the same search path must load)."""
    problems, rec, output = parse_run(log)
    if problems:
        return problems, None
    end = rec["end"]
    out_text = output.decode("utf-8", errors="replace")
    if end[2] != str(len(rec["imports"])) or end[4] != str(len(rec["theorems"])):
        problems.append(f"{log}: its evidence end line counts {end[2]} imports and {end[4]} theorems, the block "
                        f"{len(rec['imports'])} and {len(rec['theorems'])}")
    if hashlib.sha256(output).hexdigest() != end[7]:
        problems.append(f"{log}: the Lean output is not the one that its evidence block hashed (edited after the command)")
    logged = [(m, os.path.realpath(p)) for m, p in decoded(IMPORT.findall(out_text), problems)]
    want = [(m, os.path.realpath(os.path.join(rec["roots"].get(label, "/nonexistent"), rel)))
            for m, label, rel, _ in rec["imports"]]
    if logged != want:
        problems.append(f"{log}: its `lean import` lines are not the imports of its evidence block")
    if not os.path.exists(source):
        problems.append(f"no {source}")
    elif sha256_file(source) != rec["source"]:
        problems.append(f"{source} is not the source that the logged command compiled (sha256)")
    if not os.path.exists(olean):
        problems.append(f"no {olean}")
    elif digest_of(olean) != rec["olean"]:
        problems.append(f"{olean} is not the .olean that the logged command wrote (the sha256 of its artifact manifest: "
                        f"{ol.describe(olean) or 'not a readable .olean'})")
    names = {m for m, _, _, _ in rec["imports"]}
    if os.path.exists(source):
        missing = [m for m in imports_of(open(source, encoding="utf-8", errors="replace").read()) if m not in names]
        if missing:
            problems.append(f"the direct imports {' '.join(missing)} of {source} are not in the logged closure")
    labels, changed = {}, []
    for m, label, rel, h in rec["imports"]:
        labels[label] = labels.get(label, 0) + 1
        d = roots.get(label, rec["roots"].get(label))
        if d is None:
            changed.append(f"the import {m} has an unknown root {label}")
            continue
        path = os.path.join(d, rel)
        why = ol.check_name(m)
        now = None if why else digest_of(path)
        if why:
            changed.append(why)
        elif now != h:
            changed.append(f"{path} (the import {m}) " +
                           ("has no readable .olean" if now is None else
                            "is not the file that the logged command loaded (the sha256 of its artifact manifest: "
                            f"{ol.describe(path)})"))
    if changed:
        problems.append(f"{len(changed)} of the {len(rec['imports'])} imports differ: " + "; ".join(changed[:3])
                        + ("; ..." if len(changed) > 3 else ""))
    search, files = at_roots(rec, roots)
    module = rec["module"]
    if ol.check_name(module):
        problems.append(ol.check_name(module))
    if None in search:
        problems.append(f"{log}: a search path entry at an unknown root")
    else:
        # Each hashed file is the file that Lean's rule resolves its module to now,
        # over the recorded search path (a same-named .olean in an earlier entry is a shadowed module).
        shadowed = [f"{m} resolves to {resolved(search, m)}, not to its hashed file {p}"
                    for m, p in files.items() if p is not None and not same(resolved(search, m), p)]
        if shadowed:
            problems.append(f"{len(shadowed)} of the {len(files)} imports do not resolve to their hashed file over the "
                            f"recorded search path now (a shadowed module): " + "; ".join(shadowed[:3]))
        if not same(resolved(search, module), olean):
            problems.append(f"the module {module} resolves to {resolved(search, module)} over the recorded search path now, "
                            f"not to {olean} (a shadowed module)")
        # The block's imports are the transitive closure of the .olean's own imports.
        if os.path.exists(olean):
            problems += closure_problems(search, olean, {m: p for m, p in files.items() if p is not None},
                                         "in the evidence block")
    axioms = {t: axioms_of(out_text, t) for t in rec["theorems"]}
    for t in rec["theorems"]:
        if axioms[t] != rec["axioms"][t]:
            problems.append(f"{log}: the evidence axioms of {t} are not those of the Lean output")
    loaded = {m: os.path.realpath(p) for m, p in files.items() if p is not None}
    loaded[module] = os.path.realpath(olean)
    record = {"imports": len(rec["imports"]), "labels": labels, "olean": rec["olean"], "parts": ol.describe(olean),
              "axioms": axioms,
              "theorems": rec["theorems"], "module": module, "search": search, "files": loaded,
              "digests": {m: h for m, _, _, h in rec["imports"]}}
    return problems, record


BIND = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts", "bind_statement.py")
BOUND = re.compile(r"^bind: (\S+) : (\S+); the proof export \((\d+) lines, (\d+) declarations\) declares the axioms "
                   r"\[([^]]*)\], no unsafe declaration$", re.M)
CLOSURE = re.compile(r"^bind: the closure of (\S+), (\d+) constants, is identical in both exports \(digest ([0-9a-f]{16})\); "
                     r"0 declarations differ$", re.M)


def read_pairs(path):
    """The (theorem, statement, module) lines of a pairs file (bind_statement.py's format, the module required)."""
    pairs = []
    for k, row in enumerate(open(path, encoding="utf-8"), 1):
        w = row.split()
        if not w or w[0].startswith("#"):
            continue
        if len(w) != 3:
            raise ValueError(f"{path}:{k}: expected THEOREM STATEMENT MODULE")
        pairs.append(tuple(w))
    return pairs


def export_problems(search, modules, oleans, run, cache=None):
    """(problems, loaded, files): each module of `modules` resolved over the exporter's search
    path `search` (Lean's rule) to its file in `oleans`, and every module of its transitive import
    closure there (the .olean headers) to the file of the Lean run's record `run` (verify's:
    `files`, {module: real path}) with the bytes that the run hashed (`digests` per import, `olean`
    of the run's own module), now; loaded {module: the size of its closure}, files {module: path}
    of every closure."""
    run_files = run["files"]
    problems, loaded, files, other = [], {}, {}, []
    for m in modules:
        if ol.check_name(m):
            problems.append(ol.check_name(m))
            continue
        r = resolved(search, m)
        if not same(r, oleans.get(m)):
            problems.append(f"the exporter's search path resolves {m} to {r}, not to {oleans.get(m)} (a shadowed module)")
            continue
        try:
            cl = closure(search, [m], cache)
        except OleanError as e:
            problems.append(f"the import closure of {m} over the exporter's search path: {e}")
            continue
        loaded[m] = len(cl)
        for dm, path in cl:
            files[dm] = path
            if not same(run_files.get(dm), path):
                other.append(f"{dm} from {path} (the Lean run: {run_files.get(dm) or 'not loaded'})")
    other = sorted(set(other))
    if other:
        problems.append(f"the exporter loads {len(other)} modules from files other than the Lean run's: "
                        + "; ".join(other[:3]) + ("; ..." if len(other) > 3 else ""))
    stale = [p for m, p in sorted(files.items()) if same(run_files.get(m), p) and
             digest_of(p) != (run["olean"] if m == run["module"] else run["digests"].get(m))]
    if stale:
        problems.append(f"{len(stale)} files of the export closures are not the bytes that the Lean run hashed (the "
                        "sha256 of their artifact manifests): "
                        + "; ".join(stale[:3]) + ("; ..." if len(stale) > 3 else ""))
    return problems, loaded, files


def bind(argv):
    if "--" not in argv:
        sys.exit(__doc__)
    i = argv.index("--")
    opts, cmd = argv[:i], argv[i + 1:]
    o = {"--name": None, "--log": None, "--pairs": None, "--step": None, "--dir": None, "--run": None,
         "--lean-path": None, "--sysroot": None}
    oleans, roots = {}, []
    for k in range(0, len(opts), 2):
        key, v = opts[k], (opts[k + 1] if k + 1 < len(opts) else None)
        if v is None or (key not in o and not (key in ("--olean", "--root") and "=" in v)):
            sys.exit(__doc__)
        if key == "--olean":
            m, path = v.split("=", 1)
            oleans[m] = path
        elif key == "--root":
            roots.append(tuple(v.split("=", 1)))
        else:
            o[key] = v
    if None in o.values() or not cmd or not roots:
        sys.exit(__doc__)
    name, log, step, out, run_log = o["--name"], o["--log"], o["--step"], o["--dir"], o["--run"]

    def refuse(problems):
        """Refused before the export: the log holds the reason and no block (an older block is gone)."""
        line = f"bind {name}: FAILED: {'; '.join(problems)}"
        with open(log, "w", encoding="utf-8") as fh:
            fh.write(line + "\n")
        print(line)
        return 1
    if any(a.startswith(("LEAN_PATH=", "LEAN_SYSROOT=")) for a in cmd):
        return refuse(["the export command sets LEAN_PATH or LEAN_SYSROOT (bind sets them itself: --lean-path, --sysroot)"])
    try:
        pairs = read_pairs(o["--pairs"])
    except (OSError, ValueError) as e:
        return refuse([str(e)])
    missing = sorted({m for _, _, m in pairs if m not in oleans})
    if not pairs or missing:
        return refuse([f"no --olean of {' '.join(missing)}" if pairs else f"{o['--pairs']} lists no pair"])
    # The exporter's search path, recorded; each module and its closure resolved over
    # it to the files that the Lean run of --run loaded and hashed, the same bytes now.
    search = search_path(o["--lean-path"], o["--sysroot"])
    problems, block_search = [], []
    for p in search:
        where = label_of(p, roots, root_itself=True) if p else None
        if where is None:
            problems.append(f"the exporter's search path entry {p!r} lies under no root")
        else:
            block_search.append(f"evidence search {where[0]} {ol.encode_path(where[1])}")
    rp, rec, _ = parse_run(run_log)
    if rp:
        problems += [f"the Lean run: {x}" for x in rp]
    loaded, files, cache = {}, {}, {}
    if not problems:
        rsearch, rfiles = at_roots(rec, {})
        run = {"files": {m: os.path.realpath(p) for m, p in rfiles.items() if p is not None}, "olean": rec["olean"],
               "module": rec["module"], "digests": {m: h for m, _, _, h in rec["imports"]}}
        r = resolved(rsearch, rec["module"]) if None not in rsearch else None
        if r is not None:
            run["files"][rec["module"]] = os.path.realpath(r)
        problems, loaded, files = export_problems(search, sorted({m for _, _, m in pairs}), oleans, run, cache)
    if problems:
        return refuse(problems)
    digests = os.path.join(out, "bind-digests.txt")
    env = dict(os.environ, LEAN_PATH=o["--lean-path"], LEAN_SYSROOT=o["--sysroot"])
    started = time.time_ns()
    code = 0
    with open(log, "wb") as fh:
        for thm, _, module in pairs:
            with open(os.path.join(out, f"proof-{thm}.ndjson"), "wb") as pf:
                fh.write(f"export proof {thm} from {module}\n".encode())
                fh.flush()
                code = subprocess.call(cmd + [ol.lit(module), "--", thm], stdout=pf, stderr=fh, env=env)
            if code:
                break
        if not code:
            fh.flush()
            code = subprocess.call([sys.executable, BIND, "--list", o["--pairs"], out, step, "--digests", digests],
                                   stdout=fh, stderr=subprocess.STDOUT)
    with open(log, "rb") as fh:
        data = fh.read()
    output = data.decode("utf-8", errors="replace")
    problems = [f"exit {code}"] if code else []
    watched = set()
    for what, path in [("the step", step)] + [(f"the .olean of {m}", p) for m, p in sorted(oleans.items())]:
        watched.add(os.path.realpath(path))
        if not os.path.exists(path):
            problems.append(f"no {path} ({what})")
            continue
        for f in ([path] if path == step else ol.present(path)):
            watched.add(os.path.realpath(f))
            if os.stat(f).st_ctime_ns >= started:
                problems.append(f"{f} ({what}{'' if f == path else ', its artifact manifest'}) changed after the start of "
                                "the command")
    for m, path in sorted(files.items()):
        for p in ol.present(path):
            if os.path.realpath(p) not in watched and os.stat(p).st_ctime_ns >= started:
                problems.append(f"{p} (of {m}, in an export closure) changed after the start of the command")
    rows = {}
    if not code:
        for ln in open(digests, encoding="utf-8"):
            w = ln.split()
            if len(w) == 13 and w[1] == "sha256" and w[3] == "lines":
                rows[w[0]] = (w[2], w[4])
    lost = [t for t, _, _ in pairs if t not in rows]
    if not code and lost:
        problems.append(f"{digests} names no proof export of {', '.join(lost[:3])}")
    if problems:
        print(f"bind {name}: FAILED: {'; '.join(problems)}")
        print(output, end="")
        return 1
    block = ["evidence begin bind v3", f"evidence started {started}"]
    block += [f"evidence root {label} {os.path.realpath(d)}" for label, d in roots] + block_search
    block += [f"evidence step {sha256_file(step)}"]
    block += [f"evidence olean {m} {digest_of(p)}" for m, p in sorted(oleans.items())]
    block += [f"evidence loaded {m} {n}" for m, n in sorted(loaded.items())]
    block += [f"evidence pair {t} {s} {m} {rows[t][0]} {rows[t][1]}" for t, s, m in pairs]
    sep = b"" if data.endswith(b"\n") or not data else b"\n"
    block.append(f"evidence end bind {len(pairs)} pairs output {hashlib.sha256(data + sep).hexdigest()}")
    with open(log, "ab") as fh:
        fh.write(sep + "".join(b + "\n" for b in block).encode())
    for t, _, _ in pairs:
        os.remove(os.path.join(out, f"proof-{t}.ndjson"))
    print(f"bind {name}: ok, {len(pairs)} (theorem, statement) pairs bound to {step} (sha256 {sha256_file(step)[:16]}), "
          f"exported over a search path of {len(search)} entries where {len(loaded)} modules and the {len(files)} modules "
          f"of their closures resolve to the files of the Lean run, the same bytes, unchanged, appended to {log}")
    return 0


def verify_bind(log, step, oleans, roots=None, run=None):
    """(problems, record) of the bind block of `log` against `step` and the .olean files `oleans`
    ({module: path}) as they are now, the exporter's search path recorded in the block (each root
    label in `roots`, a dict, else at its recorded directory) and the Lean run's record `run`
    (verify's record, of the Lean run as its log is now).  record: pairs ({theorem: (statement, module)}),
    closures ({statement: (constants, digest)}), step and oleans (their sha256 in the block),
    loaded ({module: the size of its closure now})."""
    problems, lines, output = read_block(log, "evidence begin bind v3", 7)
    if problems:
        return problems, None
    end = lines[-1].split(" ")
    if not (end[2] == "bind" and end[4] == "pairs" and end[5] == "output"):
        return [f"{log}: its evidence block is not `evidence begin bind v3` ... `evidence end bind` at the end of the log"], None
    rec = {"pairs": {}, "exports": {}, "oleans": {}, "roots": {}, "search": [], "loaded": {}}
    for ln in lines[1:-1]:
        w = ln.split(" ")
        if len(w) == 4 and w[1] == "search":
            try:
                w[3] = ol.decode_path(w[3])
            except OleanError as e:
                return [f"{log}: a malformed evidence line ({e}): {ln}"], None
        if len(w) == 3 and w[1] in ("started", "step"):
            rec[w[1]] = w[2]
        elif len(w) >= 4 and w[1] == "root":
            rec["roots"][w[2]] = " ".join(w[3:])
        elif len(w) == 4 and w[1] == "search":
            rec["search"].append((w[2], w[3]))
        elif len(w) == 4 and w[1] == "olean":
            rec["oleans"][w[2]] = w[3]
        elif len(w) == 4 and w[1] == "loaded" and w[3].isdigit():
            rec["loaded"][w[2]] = int(w[3])
        elif len(w) == 7 and w[1] == "pair":
            rec["pairs"][w[2]] = (w[3], w[4])
            rec["exports"][w[2]] = (w[5], w[6])
        else:
            return [f"{log}: a malformed evidence line: {ln}"], None
    if not all(k in rec for k in ("started", "step")) or not rec["search"]:
        return [f"{log}: its evidence block has no started, search or step line"], None
    if end[3] != str(len(rec["pairs"])):
        problems.append(f"{log}: its evidence end line counts {end[3]} pairs, the block {len(rec['pairs'])}")
    if hashlib.sha256(output).hexdigest() != end[6]:
        problems.append(f"{log}: the bind output is not the one that its evidence block hashed (edited after the command)")
    text = output.decode("utf-8", errors="replace")
    bound = {m.group(1): m.group(2) for m in BOUND.finditer(text) if not (set(map(str.strip, m.group(5).split(","))) - LEAN_AXIOMS - {""})}
    rec["closures"] = {m.group(1): (int(m.group(2)), m.group(3)) for m in CLOSURE.finditer(text)}
    ok = re.search(r"^bind: ok, (\d+) \(theorem, statement\) pairs of ", text, re.M)
    if not ok or ok.group(1) != str(len(rec["pairs"])):
        problems.append(f"{log}: no `bind: ok, {len(rec['pairs'])} (theorem, statement) pairs` line of bind_statement.py")
    for t, (s, _) in rec["pairs"].items():
        if bound.get(t) != s or s not in rec["closures"]:
            problems.append(f"{log}: bind_statement.py's lines do not bind {t} to {s}")
    if not os.path.exists(step):
        problems.append(f"no {step}")
    elif sha256_file(step) != rec["step"]:
        problems.append(f"{step} is not the step export that the logged command bound against (sha256)")
    for m, path in sorted(oleans.items()):
        if m not in rec["oleans"]:
            problems.append(f"{log}: no evidence olean line of {m}")
        elif not os.path.exists(path):
            problems.append(f"no {path}")
        elif digest_of(path) != rec["oleans"][m]:
            problems.append(f"{path} is not the .olean of {m} that the logged command exported from (the sha256 of its "
                            f"artifact manifest: {ol.describe(path) or 'not a readable .olean'})")
    # The export and the Lean run load the same files, recomputed now.
    if run is None:
        problems.append(f"{log}: no checked Lean run to compare the export with")
    else:
        search, _ = at_roots(rec, roots or {})
        if None in search:
            problems.append(f"{log}: a search path entry of the exporter at an unknown root")
        else:
            modules = sorted({m for _, m in rec["pairs"].values()})
            more, loaded, _ = export_problems(search, modules, oleans, run, {})
            problems += more
            for m in modules:
                if m in loaded and loaded[m] != rec["loaded"].get(m):
                    problems.append(f"{log}: the closure of {m} has {loaded[m]} modules now, {rec['loaded'].get(m)} in the block")
            rec["loaded"] = loaded
    return problems, rec


def main(argv):
    if len(argv) >= 1 and argv[0] == "run":
        return run(argv[1:])
    if len(argv) >= 1 and argv[0] == "bind":
        return bind(argv[1:])
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
