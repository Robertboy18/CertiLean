#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""How many requested certified functions have their emitted Clight in stmt_fragment.

THIS IS A PYTHON MEASUREMENT, NOT A PROOF.  It re-implements in Python the booleans of
audit/bridge/rocq/FragmentCheck.v (s5_fragment_b, args_fragment_b, head_fragment_b,
state_head_b, stmt_fragment_b; their soundness theorems are the proofs, this script is not)
and runs them on the emitted Clight of the functions that the corpus reports certify.  A
count it prints is about the dumps of one tree (named in its output) and the corpus reports
of one revision (named too), never about every program certify certifies; it is not
`bridge_check` (audit/bridge/rocq/BridgeCheck.v), which only the Rocq checker computes.

    python3 audit/bridge/fragment_census.py dump [--jobs N] [--deadline HH:MM] [--timeout S] [--modules M...]
    python3 audit/bridge/fragment_census.py census [--json FILE] [--top N] [--per-module]
    python3 audit/bridge/fragment_census.py show MODULE NAME

with the common options --tree DIR (the repository whose sources and oleans the dumps are of,
default this one), --corpus DIR (the corpus reports, default audit/corpus/out of this
repository) and --dumps DIR (default build/census of this repository).

The inventory is REQUESTED, not found: the certified rows (`status` "certified") of every
report <Module>.json of --corpus; a report that does not parse is an error.  The output names
the commit that certify ran at (the reports' `report.commit`) and the git revision of --corpus.

`dump` first checks that the oleans of --tree are up to date (`lake build --no-build
LeanCodegen LeanCodegenTest`, else it refuses), then runs `lake env lean --run
audit/bridge/census/ClightDump.lean` (the dumper of this repository) in --tree once per
module of the inventory (the modules with most certified functions first, at most --jobs at
a time, none started after --deadline, UTC): it elaborates the module's source file (under
the tree, its tests/, or the toolchain's src/lean), records each requested function with the
local declarations it uses, runs the pipeline of LeanCodegen.EndToEnd.Evaluation on the
recording and writes the lowered translation unit to <dumps>/<Module>.txt.  Each dump begins
with a FINGERPRINT line, the SHA-256 of: the git tree entries of the tree's Lean sources
(LeanCodegen.lean, LeanCodegen/, tests/, lakefile.lean, lake-manifest.json, lean-toolchain)
with the content hash of each file that differs from them, the toolchain (`lean --version`),
the dumper's content hash, the module, its source file's content hash and the requested
names in order.  A dump is reused only when its fingerprint equals the one computed now;
otherwise it is deleted and made again.  A dump is written under a temporary name and renamed
when the dumper exits 0; a failure leaves <Module>.txt.failed (with its fingerprint).  `dump`
exits 1 when a module failed or was not started.

`census` computes the same fingerprints (and prints the SHA-256 of this script, which a dump's
fingerprint does not hash: the dump is the dumper's output) and refuses every dump whose
fingerprint differs (stale) or that is malformed or truncated (no END line).  It matches every
requested function to its NAME line by position and by the requested name itself, and lists
every requested function it did not measure (module not dumped or failed, stale or malformed
dump, recording or evaluation error, C name not defined in the dump).  For each measured
function it prints:

* own body: the function's own Clight definition (the one named by its C name, or for a
  constant its initializer `_init_<C name>`) is in stmt_fragment (fundef_fragment of Layout.v
  at that definition);
* direct calls: the own body and every internal function it reaches by direct calls (an
  `Scall` at an `Evar`) among the definitions of its translation unit (its recording and the
  configuration's header, lean.h) are in it;
* Clight run: the same with the indirect calls: when a function reached makes an `Scall` at an
  expression other than an `Evar`, every internal function whose address the translation unit
  takes is reached too (an `Evar` or `Eaddrof` of a function anywhere but as the callee of a
  direct call, in any function of the unit, or an `Init_addrof` of a global initializer).  This
  is every internal function a Clight run of it can enter, if every function pointer the run
  calls is such an address (CompCert's external calls never enter an internal function, and
  this measurement assumes that no external call returns a function pointer the program did
  not give it);
* with runtime callbacks: the same, and every address-taken internal function once a function
  reached calls an external function (the runtime calls back the closures it was given, as
  lean_apply_* calls the code pointer that lean_alloc_closure stored; CompCert's semantics
  does not model this, the runtime contracts must);
* the constructs that block, by the number of functions they block;
* with --per-module, each module's counts and every function outside with its blockers and
  the internal callees outside.

`show` prints, for one requested function (NAME: its C name or Lean name) of a dump with the
current fingerprint, every internal function its run reaches with runtime callbacks (how:
direct call, or address taken), each with its blockers, its direct callees (internal or
external), its indirect calls and the functions whose address it takes, and every memory
access of its body (each outermost Ederef or Efield, and each Eaddrof of one) with the reasons
s5_fragment_b is false at it, if any.

Every error (a missing or unreadable file, malformed input, a stale dump in `show`) ends the
command with a non-zero exit status; `census` exits 1 when a requested function was not
measured, 0 when every one was (functions outside stmt_fragment are a result, not an error).
"""
import argparse
import collections
import concurrent.futures
import datetime
import glob
import hashlib
import json
import os
import subprocess
import sys
import threading
import traceback

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DUMPER = os.path.join(ROOT, "audit", "bridge", "census", "ClightDump.lean")
SOURCES = ["LeanCodegen.lean", "LeanCodegen", "tests", "lakefile.lean", "lake-manifest.json", "lean-toolchain"]
FORMAT = 2          # the dump format of ClightDump.lean (NAME with the request, EXT, ADDR, END)


# ----------------------------------------------------------------------------------------
# The requested inventory

def certified_functions(corpus):
    """({module: [nameComponents of each certified function]}, number of reports read) from the
    corpus reports <Module>.json of the directory corpus; ValueError on a report that does not
    parse or has no module and functions."""
    result, read = {}, 0
    paths = sorted(glob.glob(os.path.join(corpus, "*.json")))
    if not paths:
        raise FileNotFoundError(f"no corpus reports in {corpus}")
    for path in paths:
        if path.endswith(".run.json") or path.endswith(".causes.json"):
            continue
        try:
            with open(path) as handle:
                report = json.load(handle)
            module, functions = report["module"], report["functions"]
            names = [f["nameComponents"] for f in functions if f["status"] == "certified"]
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f"corpus report {path} is malformed: {type(error).__name__}: {error}")
        read += 1
        if names:
            result[module] = names
    return result, read


def corpus_revision(corpus):
    """The commits certify ran at (the reports' report.commit) and the git revision of corpus."""
    commits = collections.Counter()
    for path in glob.glob(os.path.join(corpus, "*.run.json")):
        try:
            with open(path) as handle:
                commits[json.load(handle)["report"]["commit"]] += 1
        except (ValueError, OSError, KeyError, TypeError):
            commits["unreadable run record"] += 1
    run = ", ".join(f"{c} ({n} modules)" for c, n in commits.most_common()) or "none"
    log = subprocess.run(["git", "log", "-1", "--format=%h", "--", "."], cwd=corpus,
                         capture_output=True, text=True)
    dirty = subprocess.run(["git", "status", "--porcelain", "--", "."], cwd=corpus,
                           capture_output=True, text=True)
    revision = log.stdout.strip() or "not in a git tree"
    if dirty.returncode == 0 and dirty.stdout.strip():
        revision += f" with {len(dirty.stdout.splitlines())} files changed"
    return run, revision


def encode(components):
    return "\x1f".join(f"n:{c}" if isinstance(c, int) else f"s:{c}" for c in components)


# ----------------------------------------------------------------------------------------
# Fingerprints

def sha256(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def file_hash(path):
    with open(path, "rb") as handle:
        return sha256(handle.read())


def git(tree, *arguments):
    return subprocess.run(["git"] + list(arguments), cwd=tree, capture_output=True, text=True,
                          check=True).stdout


def tree_fingerprint(tree):
    """What every dump of tree depends on: its Lean sources, the toolchain and the dumper."""
    entries = git(tree, "ls-tree", "HEAD", "--", *SOURCES)
    changed = git(tree, "status", "--porcelain=v1", "-z", "--untracked-files=all", "--", *SOURCES)
    paths = sorted({item[3:] for item in changed.split("\0") if len(item) > 3})
    changes = []
    for path in paths:
        full = os.path.join(tree, path)
        changes.append(f"{path} {file_hash(full) if os.path.isfile(full) else 'absent'}")
    version = subprocess.run(["lake", "env", "lean", "--version"], cwd=tree, capture_output=True,
                             text=True, check=True).stdout.strip()
    prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=tree,
                            capture_output=True, text=True, check=True).stdout.strip()
    return {"sources": sha256(entries + "\n".join(changes)), "toolchain": version,
            "dumper": file_hash(DUMPER), "format": FORMAT,
            # not hashed into a dump's fingerprint (a dump is the dumper's output, whatever this
            # script computes from it), but printed by `census` and in its --json fingerprint: the
            # script that computed the census
            "script": file_hash(os.path.abspath(__file__)),
            # not hashed: where the dumps come from, for the output
            "tree": os.path.abspath(tree), "commit": git(tree, "rev-parse", "HEAD").strip(),
            "changed": len(paths), "toolchainSource": os.path.join(prefix, "src", "lean")}


HASHED = ("sources", "toolchain", "dumper", "format")


def source_of(module, tree, fingerprint):
    relative = os.path.join(*module.split(".")) + ".lean"
    for base in (tree, os.path.join(tree, "tests"), fingerprint["toolchainSource"]):
        if os.path.exists(os.path.join(base, relative)):
            return os.path.join(base, relative)
    return None


def module_fingerprint(fingerprint, module, source, names):
    parts = {key: fingerprint[key] for key in HASHED}
    parts.update(module=module, source=file_hash(source) if source else "no source file",
                 names=sha256("\n".join(encode(n) for n in names)))
    return sha256(json.dumps(parts, sort_keys=True))


def fingerprint_line(digest, fingerprint):
    info = {key: fingerprint[key] for key in ("tree", "commit", "changed", "toolchain")}
    return f"FINGERPRINT\t{digest}\t{json.dumps(info, sort_keys=True)}\n"


def recorded_fingerprint(path):
    """The fingerprint digest of a dump (or .failed) file, or None if it has none."""
    with open(path) as handle:
        parts = handle.readline().rstrip("\n").split("\t")
    return parts[1] if len(parts) == 3 and parts[0] == "FINGERPRINT" else None


# ----------------------------------------------------------------------------------------
# Dumping

def remove(path):
    if os.path.exists(path):
        os.remove(path)


def dump_module(module, names, timeout, tree, fingerprint, dumps):
    source = source_of(module, tree, fingerprint)
    digest = module_fingerprint(fingerprint, module, source, names)
    out = os.path.join(dumps, module + ".txt")
    head = fingerprint_line(digest, fingerprint)

    def fail(reason):
        with open(out + ".failed", "w") as handle:
            handle.write(head + reason + "\n")
        return module, "failed: " + reason.splitlines()[0][:80] if reason else "failed"

    if source is None:
        return fail("no source file")
    command = ["lake", "env", "lean", "--run", DUMPER, source, module] + [encode(n) for n in names]
    try:
        run = subprocess.run(command, cwd=tree, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return fail(f"timeout {timeout} s")
    if run.returncode != 0:
        return fail(f"exit {run.returncode}\n" + run.stdout[-2000:] + run.stderr[-2000:])
    with open(out + ".tmp", "w") as handle:
        handle.write(head + run.stdout)
    os.replace(out + ".tmp", out)
    return module, "ok"


def dump(arguments):
    tree = os.path.abspath(arguments.tree)
    functions, _ = certified_functions(arguments.corpus)
    check = subprocess.run(["lake", "build", "--no-build", "LeanCodegen", "LeanCodegenTest"], cwd=tree,
                           capture_output=True, text=True)
    if check.returncode != 0:
        raise RuntimeError(f"dump: the oleans of {tree} are not up to date (lake build --no-build "
                           f"LeanCodegen LeanCodegenTest exits {check.returncode}); build them first")
    fingerprint = tree_fingerprint(tree)
    os.makedirs(arguments.dumps, exist_ok=True)
    unknown = [m for m in arguments.modules or [] if m not in functions]
    if unknown:
        raise LookupError(f"dump: {', '.join(unknown)}: no certified function in the inventory")
    modules = arguments.modules or sorted(functions, key=lambda m: (-len(functions[m]), m))
    deadline = None
    if arguments.deadline:
        hours, minutes = map(int, arguments.deadline.split(":"))
        now = datetime.datetime.now(datetime.timezone.utc)
        deadline = now.replace(hour=hours, minute=minutes, second=0, microsecond=0)
    todo, reused = [], 0
    for module in modules:
        out = os.path.join(arguments.dumps, module + ".txt")
        digest = module_fingerprint(fingerprint, module, source_of(module, tree, fingerprint), functions[module])
        if os.path.exists(out) and recorded_fingerprint(out) == digest:
            reused += 1
            continue
        remove(out)
        remove(out + ".failed")
        todo.append(module)
    print(f"dump: tree {tree} at {fingerprint['commit'][:12]} ({fingerprint['changed']} source files "
          f"changed), {fingerprint['toolchain']}; {len(modules)} modules requested, {reused} dumps "
          f"reused (same fingerprint), {len(todo)} to run", flush=True)
    results = collections.Counter()
    not_started = 0

    def report(future):
        module, status = future.result()
        results["ok" if status == "ok" else "failed"] += 1
        print(f"dump: {module} {status}", flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=arguments.jobs) as pool:
        running = set()
        for position, module in enumerate(todo):
            while len(running) >= arguments.jobs:
                done, running = concurrent.futures.wait(running, return_when="FIRST_COMPLETED")
                for future in done:
                    report(future)
            if deadline and datetime.datetime.now(datetime.timezone.utc) >= deadline:
                not_started = len(todo) - position
                print(f"dump: deadline {arguments.deadline}Z reached, {module} and later not started", flush=True)
                break
            running.add(pool.submit(dump_module, module, functions[module], arguments.timeout, tree,
                                    fingerprint, arguments.dumps))
        for future in concurrent.futures.as_completed(running):
            report(future)
    print(f"dump: {results['ok']} dumped, {results['failed']} failed, {not_started} not started, "
          f"{reused} reused", flush=True)
    return 1 if results["failed"] or not_started else 0


# ----------------------------------------------------------------------------------------
# S-expressions and identifiers

def parse(text):
    """The S-expression text as nested lists of strings; ValueError if it is malformed."""
    stack, current, token = [], [], ""
    for ch in text:
        if ch in "() ":
            if token:
                current.append(token)
                token = ""
            if ch == "(":
                stack.append(current)
                current = []
            elif ch == ")":
                if not stack:
                    raise ValueError(f"malformed S-expression (unbalanced ')'): {text[:80]}")
                finished = current
                current = stack.pop()
                current.append(finished)
        else:
            token += ch
    if token:
        current.append(token)
    if stack or len(current) != 1 or not isinstance(current[0], list):
        raise ValueError(f"malformed S-expression: {text[:80]}")
    return current[0]


def ident_name(text):
    """The C name of a source identifier (LP64ClightContext.sourceIdentifier), or None."""
    n = int(text)
    if n % 2:
        return None
    bits = bin(n // 2)[3:]
    if len(bits) % 21:
        return None
    return "".join(chr(int(bits[i:i + 21][::-1], 2)) for i in range(0, len(bits), 21))


# ----------------------------------------------------------------------------------------
# The booleans of FragmentCheck.v, in Python

def kind(t):
    return t[0]


def is_float(t):
    return t[0] == "float"


def typeconv(t):
    if t[0] == "array":
        return ["ptr", t[1]]
    if t[0] == "fun":
        return ["ptr", t]
    return t


def binarith_word(t1, t2):          # classify_binarith is bin_case_i or bin_case_l
    return t1[0] in ("int", "long") and t2[0] in ("int", "long")


def add_pointer(t1, t2):            # add_element t1 t2 <> None (classify_add)
    a, b = typeconv(t1)[0], typeconv(t2)[0]
    return (a == "ptr" and b in ("int", "long")) or (a in ("int", "long") and b == "ptr")


def compare_pointer(t1, t2):        # classify_cmp t1 t2 <> cmp_default
    a, b = typeconv(t1)[0], typeconv(t2)[0]
    return (a == "ptr" and b in ("ptr", "int", "long")) or (a in ("int", "long") and b == "ptr")


def cast_float(tfrom, tto):         # not cast_float_free: one of the 12 float conversions
    if tto[0] == "void":
        return False
    if is_float(tfrom) and is_float(tto) and tfrom[1:] == tto[1:]:
        return False                # f2f and s2s, the identity casts
    return ((is_float(tto) and tfrom[0] in ("int", "long", "float")) or
            (is_float(tfrom) and tto[0] in ("int", "long", "float")))


def fun_arguments(t):               # classify_fun: fun_case_f tyargs
    if t[0] == "fun":
        return t[1]
    if t[0] == "ptr" and t[1][0] == "fun":
        return t[1][1]
    return None


WORD = {"add", "sub", "mul", "eq", "ne", "lt", "gt", "le", "ge"}
DIVISION = {"div", "mod"}
BITWISE = {"and", "or", "xor"}
COMPARISON = {"eq", "ne", "lt", "gt", "le", "ge"}


def kinds(t1, t2):
    return f"{typeconv(t1)[0]},{typeconv(t2)[0]}"


def s5(e, out):
    """Append to out the reasons s5_fragment_b e is false."""
    head = e[0]
    if head in ("cint", "cfloat", "csingle", "clong", "var", "temp", "sizeof", "alignof"):
        return
    if head == "unop":
        op, a = e[1], e[2]
        if op == "absfloat":
            out.append("Eunop Oabsfloat")
        elif op in ("notbool", "neg") and is_float(typeconv(a[-1])):
            out.append(f"Eunop O{op} at a float")
        s5(a, out)
    elif head == "binop":
        op, a, b = e[1], e[2], e[3]
        t1, t2 = a[-1], b[-1]
        word = binarith_word(t1, t2)
        ok = ((op in WORD or op in DIVISION or op in BITWISE) and word) or op in ("shl", "shr") or \
             (op == "add" and add_pointer(t1, t2)) or (op in COMPARISON and compare_pointer(t1, t2))
        if not ok:
            out.append(f"Ebinop O{op} at {kinds(t1, t2)}")
        s5(a, out)
        s5(b, out)
    elif head == "cast":
        a, t = e[1], e[2]
        if cast_float(a[-1], t):
            out.append("Ecast with a float")
        s5(a, out)
    elif head in ("deref", "field"):
        s5(e[1], out)
    elif head == "addrof":
        a = e[1]
        if a[0] in ("deref", "field"):
            s5(a[1], out)
    else:
        out.append(f"expression {head}")


def args_fragment(args, types, out):
    if len(args) != len(types):
        out.append("Scall with a different number of arguments and parameter types")
    for a, t in zip(args, types):
        s5(a, out)
        if cast_float(a[-1], t):
            out.append("Scall argument with a float cast")


def statement(ret, s, out):
    """Append the reasons stmt_fragment_b is false at s."""
    work = [s]
    while work:
        s = work.pop()
        head = s[0]
        if head in ("skip", "break", "continue", "goto"):
            pass
        elif head in ("seq", "loop"):
            work += [s[1], s[2]]
        elif head == "label":
            work.append(s[1])
        elif head == "set":
            s5(s[1], out)
        elif head == "assign":
            s5(s[1], out)
            s5(s[2], out)
            if cast_float(s[2][-1], s[1][-1]):
                out.append("Sassign with a float cast")
        elif head == "if":
            s5(s[1], out)
            if is_float(typeconv(s[1][-1])):
                out.append("Sifthenelse on a float")
            work += [s[2], s[3]]
        elif head == "return":
            if len(s) > 1:
                s5(s[1], out)
                if cast_float(s[1][-1], ret):
                    out.append("Sreturn with a float cast")
        elif head == "call":
            f, args = s[1], s[2]
            s5(f, out)
            types = fun_arguments(f[-1])
            if types is None:
                out.append("Scall at a type that is not a function type")
            else:
                args_fragment(args, types, out)
        elif head == "switch":
            s5(s[1], out)
            work += s[2]
        elif head == "builtin":
            out.append(f"Sbuiltin {s[1]}")
        else:
            out.append(f"statement {head}")


Info = collections.namedtuple("Info", "blockers direct taken indirect tree")


def children(x):
    """The items under the node x of a dump: every element of a list node (the case statements of
    `(switch e (s1 s2 ...))`, the arguments of `(call f (a1 ...))` and `(builtin ef (a1 ...))`,
    whose first element is itself a node), and the elements after the head of any other node."""
    return x if isinstance(x[0], list) else x[1:]


def uses(body, direct, taken):
    """Collect the callees of the direct calls of body (an Scall at an Evar) into direct, and
    every other variable it names into taken; True if body makes an indirect call."""
    indirect, stack = False, [body]
    while stack:
        x = stack.pop()
        if not isinstance(x, list) or not x:
            continue
        if x[0] == "call":
            f = x[1]
            if f[0] == "var":
                direct.add(f[1])
            else:
                indirect = True
                stack.append(f)
            stack.extend(x[2])
        elif x[0] == "var":
            taken.add(x[1])
        else:
            stack.extend(children(x))
    return indirect


def function_info(sexp):
    tree = parse(sexp)
    if len(tree) != 3 or tree[0] != "function":
        raise ValueError(f"malformed function: {sexp[:80]}")
    blockers, direct, taken = [], set(), set()
    statement(tree[1], tree[2], blockers)
    indirect = uses(tree[2], direct, taken)
    return Info(blockers, direct, taken, indirect, tree)


# ----------------------------------------------------------------------------------------
# Reading a dump

FIELDS = {"FINGERPRINT": 3, "HDR": 4, "HEXT": 4, "HADDR": 4, "NAME": 5, "FN": 4, "EXT": 4,
          "ADDR": 4, "ERR": 3, "END": 2}


class Dump:
    """One dump: the header (lean.h) unit and, for the k-th requested name, its NAME line,
    its unit (internal functions as text, externals, address-holding globals) or its error."""

    def __init__(self, path):
        self.path = path
        self.header = {}
        self.header_externals, self.header_addresses = {}, {}
        self.names, self.errors = {}, {}
        self.defs = collections.defaultdict(dict)
        self.externals = collections.defaultdict(dict)
        self.addresses = collections.defaultdict(dict)
        self.digest, self.end = None, None
        with open(path) as handle:
            for number, line in enumerate(handle, 1):
                parts = line.rstrip("\n").split("\t")
                if parts[0] not in FIELDS or len(parts) != FIELDS[parts[0]] or \
                        (number == 1) != (parts[0] == "FINGERPRINT") or self.end is not None:
                    raise ValueError(f"{path}:{number}: malformed dump line: {line[:80]!r}")
                kind, k = parts[0], parts[1]
                if kind == "FINGERPRINT":
                    self.digest = k
                elif kind == "END":
                    self.end = int(k)
                elif kind in ("HDR", "HEXT", "HADDR"):
                    {"HDR": self.header, "HEXT": self.header_externals,
                     "HADDR": self.header_addresses}[kind][parts[2]] = parts[3]
                elif kind == "ERR":
                    self.errors[k] = parts[2]
                elif kind == "NAME":
                    self.names[k] = (parts[2], parts[3], parts[4])
                else:
                    {"FN": self.defs, "EXT": self.externals, "ADDR": self.addresses}[kind][k][parts[2]] = parts[3]
        if self.end is None:
            raise ValueError(f"{path}: truncated dump (no END line)")


def requested_entries(dump, names):
    """[(position k, requested components, NAME fields or None, reason if None)]; ValueError if
    a NAME line does not match its request."""
    if dump.end != len(names):
        raise ValueError(f"{dump.path}: END {dump.end}, but {len(names)} names were requested")
    if "-" in dump.errors or (dump.names and not dump.header):
        raise ValueError(f"{dump.path}: the header (lean.h) unit is missing: {dump.errors.get('-', 'no HDR line')}")
    extra = set(dump.names) - {str(k) for k in range(1, len(names) + 1)}
    if extra:
        raise ValueError(f"{dump.path}: NAME lines at positions not requested: {sorted(extra)}")
    rows = []
    for k, components in enumerate(names, 1):
        entry = dump.names.get(str(k))
        if entry is None:
            reason = dump.errors.get(str(k), "absent from the dump")
            rows.append((str(k), components, None, f"recording or evaluation error: {reason}"
                         if str(k) in dump.errors else reason))
        elif entry[2] != encode(components):
            raise ValueError(f"{dump.path}: NAME {k} is for {entry[1]}, not the requested {components}")
        else:
            rows.append((str(k), components, entry, None))
    return rows


class Unit:
    """The translation unit of one recorded function: its definitions and the header's."""

    def __init__(self, dump, k, cache):
        self.cache = cache
        self.text = dict(dump.header)
        self.text.update(dump.defs[k])
        self.origin = {i: ("recording" if i in dump.defs[k] else "lean.h") for i in self.text}
        self.externals = set(dump.header_externals) | set(dump.externals[k])
        targets = set()
        for line in list(dump.header_addresses.values()) + list(dump.addresses[k].values()):
            targets.update(line.split())
        for i in self.text:
            targets.update(self.info(i).taken)
        self.taken = targets & set(self.text)       # address-taken internal functions

    def info(self, i):
        text = self.text[i]
        if text not in self.cache:
            self.cache[text] = function_info(text)
        return self.cache[text]

    def reach(self, own, mode):
        """The internal functions a run of own can enter, each with how: mode "direct" (direct
        calls), "clight" (and at an indirect call every address-taken function) or "callback"
        (and the same once an external function is called)."""
        how, todo, widened = {own: "own"}, [own], False
        indirect, external = [], False
        while True:
            while todo:
                i = todo.pop()
                info = self.info(i)
                if info.indirect:
                    indirect.append(i)
                for c in info.direct:
                    if c in self.text:
                        if c not in how:
                            how[c] = "direct call"
                            todo.append(c)
                    else:
                        external = True
            if widened or mode == "direct" or not (indirect or (mode == "callback" and external)):
                return how, indirect
            widened = True
            for c in sorted(self.taken):
                if c not in how:
                    how[c] = "address taken"
                    todo.append(c)


def own_function(unit, cname):
    own = [i for i in unit.text if unit.origin[i] == "recording" and ident_name(i) == cname] or \
        [i for i in unit.text if unit.origin[i] == "recording" and ident_name(i) == "_init_" + cname]
    return own[0] if own else None


def load(arguments):
    """The inventory, the tree fingerprint and, for each module of the inventory, its Dump or
    the reason it has none (missing, failed, stale, malformed)."""
    tree = os.path.abspath(arguments.tree)
    functions, read = certified_functions(arguments.corpus)
    fingerprint = tree_fingerprint(tree)
    dumps, reasons = {}, {}
    for module in sorted(functions):
        path = os.path.join(arguments.dumps, module + ".txt")
        digest = module_fingerprint(fingerprint, module, source_of(module, tree, fingerprint), functions[module])
        if not os.path.exists(path):
            failed = path + ".failed"
            if os.path.exists(failed) and recorded_fingerprint(failed) == digest:
                with open(failed) as handle:
                    reasons[module] = "dump failed: " + (handle.read().splitlines()[1:2] or ["?"])[0][:60]
            else:
                reasons[module] = "not dumped at this tree"
            continue
        if recorded_fingerprint(path) != digest:
            reasons[module] = "stale dump (its fingerprint is not the tree's)"
            continue
        try:
            dumps[module] = Dump(path)
        except ValueError as error:
            reasons[module] = f"malformed dump: {error}"
    return functions, read, fingerprint, dumps, reasons


# ----------------------------------------------------------------------------------------
# The census

MODES = ("direct", "clight", "callback")


def census(arguments):
    functions, read, fingerprint, dumps, reasons = load(arguments)
    total = sum(len(v) for v in functions.values())
    cache = {}
    unmeasured = []             # (module, Lean name, reason)
    rows, header_info = [], {}
    for module in sorted(functions):
        if module not in dumps:
            unmeasured += [(module, ".".join(map(str, n)), reasons[module]) for n in functions[module]]
            continue
        dump = dumps[module]
        for i, text in dump.header.items():
            if i not in header_info:
                header_info[i] = function_info(text)
        try:
            entries = requested_entries(dump, functions[module])
        except ValueError as error:
            reasons[module] = f"malformed dump: {error}"
            unmeasured += [(module, ".".join(map(str, n)), reasons[module]) for n in functions[module]]
            continue
        for k, components, entry, reason in entries:
            lname = ".".join(map(str, components))
            if entry is None:
                unmeasured.append((module, lname, reason))
                continue
            cname = entry[0]
            unit = Unit(dump, k, cache)
            own = own_function(unit, cname)
            if own is None:
                unmeasured.append((module, lname, f"C name {cname} not defined in the dump"))
                continue
            row = {"module": module, "name": lname, "cName": cname,
                   "ownBlockers": sorted(set(unit.info(own).blockers))}
            for mode in MODES:
                how, indirect = unit.reach(own, mode)
                blockers = set()
                for i in how:
                    blockers.update(unit.info(i).blockers)
                row[mode] = {"blockers": sorted(blockers), "reached": len(how),
                             "outside": sorted(ident_name(i) or i for i in how if i != own and unit.info(i).blockers),
                             "addressTaken": sum(1 for v in how.values() if v == "address taken"),
                             "indirect": sorted(ident_name(i) or i for i in indirect)}
            rows.append(row)
    n = len(rows)
    run, revision = corpus_revision(arguments.corpus)
    inventory = sha256("\n".join(f"{m}\t{encode(c)}" for m in sorted(functions) for c in functions[m]))
    own_ok = sum(1 for r in rows if not r["ownBlockers"])
    ok = {mode: sum(1 for r in rows if not r[mode]["blockers"]) for mode in MODES}
    own_block, with_block, callee_block = (collections.Counter() for _ in range(3))
    for r in rows:
        own_block.update(r["ownBlockers"])
        with_block.update(r["callback"]["blockers"])
        callee_block.update(r["callback"]["outside"])
    indirect_rows = [r for r in rows if r["clight"]["indirect"]]
    widened = sum(1 for r in rows if r["callback"]["addressTaken"])
    header_out = sorted((ident_name(i) or i, sorted(set(info.blockers))) for i, info in header_info.items() if info.blockers)
    lines = [
        "fragment census: A PYTHON MEASUREMENT, NOT A PROOF (audit/bridge/fragment_census.py",
        "re-implements the booleans of audit/bridge/rocq/FragmentCheck.v; their soundness",
        "theorems are the proofs; this is not bridge_check, which only the Rocq checker computes).",
        f"inventory (requested): the certified rows of {read} corpus reports in {arguments.corpus}, "
        f"certified at {run}; git revision of the reports: {revision}; {total} certified functions in {len(functions)} modules; "
        f"SHA-256 of the requested rows: {inventory[:16]}",
        f"dumps: tree {fingerprint['tree']} at {fingerprint['commit'][:12]} ({fingerprint['changed']} Lean source files "
        f"differ from it), {fingerprint['toolchain']}; sources SHA-256 {fingerprint['sources'][:16]}, dumper "
        f"SHA-256 {fingerprint['dumper'][:16]}, format {fingerprint['format']}; {len(dumps)} modules with a dump of this fingerprint; "
        f"census script SHA-256 {fingerprint['script'][:16]}",
        f"measured: {n} of the {total} requested functions; not measured: {len(unmeasured)}",
        f"own body in stmt_fragment: {own_ok} / {n}",
        f"with every internal function reached by direct calls (its recording and the lean.h header) in stmt_fragment: {ok['direct']} / {n}",
        f"with every internal function a Clight run can enter (direct calls; at an indirect call every address-taken "
        f"function of the unit) in stmt_fragment: {ok['clight']} / {n}",
        f"with runtime callbacks too (every address-taken function of the unit once an external is called) "
        f"in stmt_fragment: {ok['callback']} / {n}",
        f"functions whose Clight run reaches an indirect call: {len(indirect_rows)}; functions whose reach with "
        f"callbacks adds address-taken functions: {widened}",
    ]
    reason_count = collections.Counter(reason.split(":")[0] for _, _, reason in unmeasured)
    lines.append(f"requested functions not measured: {len(unmeasured)} {dict(reason_count) if reason_count else ''}".rstrip())
    for module, lname, reason in unmeasured:
        lines.append(f"  NOT MEASURED  {module}  {lname}: {reason}")
    lines.append("top blocking constructs of the own bodies (functions blocked):")
    for r, k in own_block.most_common(arguments.top):
        lines.append(f"  {k:6d}  {r}")
    lines.append("top blocking constructs among the functions reached with callbacks (functions blocked):")
    for r, k in with_block.most_common(arguments.top):
        lines.append(f"  {k:6d}  {r}")
    lines.append("callees outside stmt_fragment (functions whose run with callbacks reaches them):")
    for name, k in callee_block.most_common(arguments.top):
        lines.append(f"  {k:6d}  {name}")
    lines.append(f"header (lean.h) functions outside stmt_fragment: {len(header_out)} of {len(header_info)}")
    for name, why in header_out[:arguments.top]:
        lines.append(f"  {name}: {'; '.join(why)}")
    lines.append(f"functions with an indirect call in their Clight run: {len(indirect_rows)}")
    for r in indirect_rows[:arguments.top]:
        lines.append(f"  {r['module']}  {r['name']}: {', '.join(r['clight']['indirect'])}")
    if arguments.per_module:
        per = collections.defaultdict(lambda: [0, 0, 0, 0])
        for r in rows:
            entry = per[r["module"]]
            entry[0] += 1
            entry[1] += not r["callback"]["blockers"]
            entry[2] += not r["direct"]["blockers"]
            entry[3] += not r["ownBlockers"]
        lines.append(f"per module, all {len(functions)} modules with certified functions (certified; measured; "
                     "in stmt_fragment with callbacks; with direct calls; own body in stmt_fragment):")
        missing = collections.Counter(m for m, _, _ in unmeasured)
        for module in sorted(functions):
            measured, inside, direct, own = per.get(module, (0, 0, 0, 0))
            notes = [reasons[module]] if module in reasons else []
            if missing[module] and module not in reasons:
                notes.append(f"{missing[module]} not measured")
            note = f"  ({'; '.join(notes)})" if notes else ""
            lines.append(f"  {module}  {len(functions[module])}  {measured}  {inside}  {direct}  {own}{note}")
        outside = [r for r in rows if r["callback"]["blockers"]]
        lines.append(f"functions outside stmt_fragment with callbacks: {len(outside)} (module, Lean name, "
                     "C name: blockers of the own body; blockers reached; internal callees outside)")
        for r in outside:
            lines.append(f"  {r['module']}  {r['name']}  {r['cName']}: {r['ownBlockers']}; "
                         f"{r['callback']['blockers']}; {r['callback']['outside']}")
    print("\n".join(lines))
    if arguments.json:
        with open(arguments.json, "w") as handle:
            json.dump({"note": "a Python measurement, not a proof", "tree": fingerprint["commit"],
                       "fingerprint": {key: fingerprint[key] for key in HASHED + ("script",)},
                       "inventory": run, "inventoryRevision": revision, "inventoryHash": inventory, "total": total, "measured": n, "ownInFragment": own_ok,
                       "inFragment": ok, "notMeasured": unmeasured, "header": header_out,
                       "functions": rows}, handle, indent=1)
    return 1 if unmeasured else 0


# ----------------------------------------------------------------------------------------
# One function

def render(e):
    """An S-expression with its source identifiers as C names (a number of five digits or
    more that decodes to a C identifier)."""
    if isinstance(e, list):
        return "(" + " ".join(render(x) for x in e) + ")"
    if len(e) >= 5 and e.isdigit():
        name = ident_name(e)
        if name and (name[0].isalpha() or name[0] == "_") and all(c.isalnum() or c == "_" for c in name):
            return name
    return e


def accesses(e, found):
    """Append to found the outermost memory accesses of the expression e."""
    if not isinstance(e, list) or not e:
        return
    if e[0] in ("deref", "field") or (e[0] == "addrof" and isinstance(e[1], list) and e[1][0] in ("deref", "field")):
        found.append(e)
        return
    for x in children(e):
        accesses(x, found)


def show(arguments):
    functions, _, fingerprint, dumps, reasons = load(arguments)
    if arguments.module not in functions:
        raise LookupError(f"show: {arguments.module} has no certified function in {arguments.corpus}")
    if arguments.module not in dumps:
        raise LookupError(f"show: {arguments.module}: {reasons[arguments.module]}")
    dump = dumps[arguments.module]
    entries = requested_entries(dump, functions[arguments.module])
    hits = [(k, entry) for k, components, entry, _ in entries
            if entry and arguments.name in (entry[0], ".".join(map(str, components)))]
    if not hits:
        raise LookupError(f"show: {arguments.name} is not a measured certified function of {dump.path}")
    k, (cname, lname, _) = hits[0]
    unit = Unit(dump, k, {})
    own = own_function(unit, cname)
    if own is None:
        raise LookupError(f"show: the C name {cname} is not defined in the dump")
    print("A PYTHON MEASUREMENT, NOT A PROOF (the booleans of audit/bridge/rocq/FragmentCheck.v in Python)")
    print(f"{arguments.module}  {lname}  {cname}  (dump of {fingerprint['commit'][:12]})")
    how, indirect = unit.reach(own, "callback")
    outside = 0
    for i in sorted(how, key=lambda i: (how[i] != "own", ident_name(i) or i)):
        info = unit.info(i)
        outside += bool(info.blockers)
        print(f"function {ident_name(i) or i} ({unit.origin[i]}; {how[i]}): "
              f"{'in stmt_fragment' if not info.blockers else 'outside: ' + '; '.join(sorted(set(info.blockers)))}")
        found = []
        accesses(info.tree[2], found)
        counts = collections.Counter(render(e) for e in found)
        why = {}
        for e in found:
            out = []
            s5(e, out)
            why[render(e)] = out
        for text, count in counts.items():
            verdict = "in s5_fragment" if not why[text] else "outside: " + "; ".join(sorted(set(why[text])))
            print(f"  access x{count}: {text}: {verdict}")
        if info.direct:
            print("  direct calls: " + ", ".join(
                f"{ident_name(c) or c} ({unit.origin.get(c, 'external' if c in unit.externals else 'undefined')})"
                for c in sorted(info.direct, key=lambda c: ident_name(c) or c)))
        if info.indirect:
            print("  indirect call(s)")
        taken = sorted(ident_name(c) or c for c in info.taken if c in unit.text)
        if taken:
            print("  address taken: " + ", ".join(taken))
    print(f"{len(how)} internal functions reached ({sum(1 for v in how.values() if v == 'address taken')} "
          f"by address), {outside} outside stmt_fragment, {len(indirect)} with an indirect call")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    commands = {}
    for name, function in (("dump", dump), ("census", census), ("show", show)):
        commands[name] = sub.add_parser(name)
        commands[name].set_defaults(run=function)
        commands[name].add_argument("--tree", default=ROOT, help="the repository the dumps are of")
        commands[name].add_argument("--corpus", default=os.path.join(ROOT, "audit", "corpus", "out"),
                                    help="the directory of the corpus reports (the requested inventory)")
        commands[name].add_argument("--dumps", default=os.path.join(ROOT, "build", "census"))
    d = commands["dump"]
    d.add_argument("--jobs", type=int, default=4)
    d.add_argument("--deadline", help="HH:MM UTC; no module starts after it")
    d.add_argument("--timeout", type=int, default=600)
    d.add_argument("--modules", nargs="*")
    c = commands["census"]
    c.add_argument("--json")
    c.add_argument("--top", type=int, default=25)
    c.add_argument("--per-module", action="store_true",
                   help="also print each module's counts and every function outside with its reasons")
    w = commands["show"]
    w.add_argument("module")
    w.add_argument("name", help="the C name or the Lean name of a certified function of the module")
    arguments = parser.parse_args()
    sys.setrecursionlimit(100000)
    threading.stack_size(512 * 1024 * 1024)
    # the worker thread has the large stack the recursive booleans need; every exception it
    # raises (I/O, malformed input, a lookup) is reported here with exit status 1
    outcome = {}

    def target():
        try:
            outcome["status"] = arguments.run(arguments)
        except BaseException as error:
            outcome["error"] = error
            outcome["trace"] = traceback.format_exc()

    worker = threading.Thread(target=target)
    worker.start()
    worker.join()
    if "error" in outcome:
        error = outcome["error"]
        if not isinstance(error, (LookupError, ValueError, OSError, RuntimeError)):
            sys.stderr.write(outcome["trace"])
        sys.stderr.write(f"fragment_census.py {arguments.command}: {type(error).__name__}: {error}\n")
        sys.exit(1)
    sys.exit(outcome.get("status", 1))


if __name__ == "__main__":
    main()
