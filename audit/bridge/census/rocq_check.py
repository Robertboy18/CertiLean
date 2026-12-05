#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""bridge_check, computed by Rocq, at the entry program of each certified function of corpus modules.

This script only prepares input and compares; the verdicts are computed by Rocq (vm_compute)
from audit/bridge/rocq/BridgeCheck.v and audit/compcert/LeanClightRepresentation.v and pinned by
a Qed theorem.  It covers the certified functions (the `status` "certified" rows of the corpus
reports <Module>.json of --corpus) of the modules named on the command line (with --all, of every
module with one), nothing else.

    python3 audit/bridge/census/rocq_check.py [--tree DIR] [--corpus DIR] [--out DIR]
        [--compose DIR] [--timeout S] [--jobs N] (MODULE... | --all)

For each module, `lake env lean --run audit/bridge/census/ClightDump.lean --rocq` (in --tree)
renders, for each certified function f, the program
`zeroParameterProgram (RocqExport.assembled? cfg recording) entry (callEntry f temp zeros)`:
the assembled program of certify --compcert (its helpers, string constants, lean.h header and
the lowered recording, at `RocqExport.config`) with the C0 wrapper
`int lean_codegen_entry(void) { temp = f(0, ..., 0); return temp; }` appended as its main
(LeanCodegen/EmitC/ZeroParameterMain.lean; the arguments are the zero constants of f's
parameter types, and by EntryCheck.entry_check_arguments the check is the same at every
constants of those types).  The rendering is `RocqEncoding.renderProgramInput`, a
LeanClight.program_input term (the representation of Mirror.v); the script rewrites each
identifier into `(I "name")` (`I` below is LP64.sourceIdentifier) or `(P n)` (a positive
numeral), each string into a string literal, and names every repeated subterm once.  Each
rewrite is checked: the script decodes it back and compares with the rendered text.

It writes <out>/Check.v (--out, default build/rocqcheck of --tree; audit/bridge/run.sh deletes
build/bridge): the programs `u<k>` and, for each, `Eval vm_compute in parts u<k>`
with parts u = (the translation LeanClight.make_program u is OK, bridge_check at it,
the function check at every reached identifier but the entry, the function check of the entry,
main_check, globals_init_b, the number of internal functions reached from the entry other than
the entry), every external function admitted (`admit_all`: the externals are the runtime's
contracts, not this check).  It compiles Check.v with the includes of
audit/bridge/compose/run.sh at the .vo files of --compose (default build/compose of --tree,
a compose run's output), reads the values, writes <out>/Verdicts.v with the theorem
`verdicts : map parts programs = <the values read>` (by vm_compute) and its Print Assumptions,
compiles it and runs audit/bridge/scripts/check_assumptions.py on the log in fail mode.

Then it compares with the Python census (audit/bridge/fragment_census.py at the same modules:
`dump` into <out>/dumps, `census --json`): the census predicts the function check at the
reached identifiers but the entry when the function has no blocker and no indirect call
among the internal functions it reaches by direct calls, and predicts their number.  Every
difference is printed as DISAGREE; the script exits 1 when there is one or when a step fails.

Trust: the Rocq terms are the text that the compiled Lean code of renderProgramInput prints;
that it renders what the Lean definitions say is a trusted step (Mirror.v proves that the
LeanClight translation of the mirror of an imported program is the imported program's
translation; this script does not import the program, it renders it).
"""
import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import fragment_census as fc  # noqa: E402

ROOT = fc.ROOT
LEAN_IMPORT = os.environ.get("LEAN_IMPORT") or sys.exit(
    "rocq_check.py: set LEAN_IMPORT to the patched rocq-lean-import tree")
COMPCERT_TREE = os.environ.get("COMPCERT_TREE") or sys.exit(
    "rocq_check.py: set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built")

# ----------------------------------------------------------------------------------------
# Rewriting the rendered text

POSITIVE = re.compile(r"((?:\(LeanClight\.positive_bit[01] )*)LeanClight\.positive_one(\)*)")
STRING = re.compile(r"((?:\(String\.String \(Ascii\.Ascii(?: (?:true|false)){8}\) )*)String\.EmptyString(\)*)")
BITS = re.compile(r"\(Ascii\.Ascii((?: (?:true|false)){8})\)")


def source_identifier(name):
    """LP64.sourceIdentifier: bit0 of 1 followed, per character, by its 21 bits from the least
    significant one down."""
    v = 1
    for c in name:
        n = ord(c)
        for _ in range(21):
            v = 2 * v + (n & 1)
            n >>= 1
    return 2 * v


def source_name(value):
    """The printable ASCII name whose source_identifier is value, or None."""
    if value & 1:
        return None
    v, groups = value >> 1, []
    while v > 1:
        groups.append(v & ((1 << 21) - 1))
        v >>= 21
    if v != 1:
        return None
    chars = []
    for g in reversed(groups):
        n = int(format(g, "021b")[::-1], 2)
        if not 32 <= n < 127 or n == 34:
            return None
        chars.append(chr(n))
    name = "".join(chars)
    return name if name and source_identifier(name) == value else None


def positive_sub(m):
    openers, closers = m.group(1), m.group(2)
    k = openers.count("(")
    v = 1
    for b in reversed(re.findall(r"bit([01])", openers)):
        v = 2 * v + int(b)
    name = source_name(v)
    if name is not None:
        atom = f'(I "{name}")'
    else:
        atom = f"(P {v})"
    return atom + closers[k:]


def string_sub(m):
    openers, closers = m.group(1), m.group(2)
    k = openers.count("(String.String")     # each character closes its Ascii.Ascii inline
    chars = []
    for bits in BITS.findall(openers):
        n = sum(1 << i for i, b in enumerate(bits.split()) if b == "true")
        if not 32 <= n < 127:
            return m.group(0)
        chars.append(chr(n))
    text = "".join(chars).replace('"', '""')
    return f'"{text}"%string' + closers[k:]


def rewrite(text):
    return STRING.sub(string_sub, POSITIVE.sub(positive_sub, text))


def unrewrite(text):
    """The rendered text back from the rewritten one (the check of rewrite)."""
    def pos(v):
        out = "LeanClight.positive_one"
        for b in bin(v)[3:]:
            out = f"(LeanClight.positive_bit{b} {out})"
        return out

    def string(s):
        out = "String.EmptyString"
        for c in reversed(s.replace('""', '"')):
            n = ord(c)
            bits = " ".join("true" if n >> i & 1 else "false" for i in range(8))
            out = f"(String.String (Ascii.Ascii {bits}) {out})"
        return out
    text = re.sub(r'\(I "([^"]*)"\)', lambda m: pos(source_identifier(m.group(1))), text)
    text = re.sub(r"\(P (\d+)\)", lambda m: pos(int(m.group(1))), text)
    return re.sub(r'"((?:[^"]|"")*)"%string', lambda m: string(m.group(1)), text)


# ----------------------------------------------------------------------------------------
# Sharing: every repeated subterm is named once

TOKEN = re.compile(r'"(?:[^"]|"")*"%string|\(|\)|[^\s()]+')


class Terms:
    def __init__(self):
        self.ids = {}           # key (tuple of children) -> node id
        self.keys = []          # node id -> key
        self.count = []         # occurrences
        self.size = []          # characters of its text
        self.det = []           # its type is determined by its text

    @staticmethod
    def atom_det(a):
        return a.startswith("LeanClight.") or a in ("true", "false") or a.endswith("%string") or \
            a.endswith("%Z") or a in ("I", "P")

    def node(self, children):
        key = tuple(children)
        i = self.ids.get(key)
        if i is None:
            i = len(self.keys)
            self.ids[key] = i
            self.keys.append(key)
            self.count.append(0)
            self.size.append(sum(len(c) if isinstance(c, str) else self.size[c] for c in key) + len(key) + 1)
            self.det.append(self.determinate(key))
        self.count[i] += 1
        return i

    def child_det(self, c):
        return self.atom_det(c) if isinstance(c, str) else self.det[c]

    def determinate(self, key):
        head = key[0]
        if not isinstance(head, str):
            return False
        if head.startswith("LeanClight.") or head in ("I", "P"):
            return True
        if head == "pair":
            return len(key) == 3 and self.child_det(key[1]) and self.child_det(key[2])
        if head == "Some":
            return len(key) == 2 and self.child_det(key[1])
        if head == "cons":
            return len(key) == 3 and (self.child_det(key[1]) or self.child_det(key[2]))
        return len(key) == 1 and self.atom_det(head)

    def parse(self, text):
        """The node of the one parenthesized term text."""
        stack = [[]]
        for t in TOKEN.findall(text):
            if t == "(":
                stack.append([])
            elif t == ")":
                children = stack.pop()
                stack[-1].append(self.node(children))
            else:
                stack[-1].append(t)
        if len(stack) != 1 or len(stack[0]) != 1 or isinstance(stack[0][0], str):
            raise ValueError("the rendered program is not one parenthesized term")
        return stack[0][0]


def emit(terms, roots, handle, threshold=60):
    """Definitions of the shared subterms and of each root; returns the root names."""
    named = {}

    def text(i):
        parts = []
        for c in terms.keys[i]:
            parts.append(c if isinstance(c, str) else (named.get(c) or text(c)))
        return "(" + " ".join(parts) + ")"
    for i in range(len(terms.keys)):
        if terms.count[i] >= 2 and terms.det[i] and terms.size[i] >= threshold:
            body = text(i)
            named[i] = f"t{i}"
            handle.write(f"Definition t{i} := {body}.\n")
    names = []
    for k, i in roots:
        handle.write(f"Definition u{k} : LeanClight.program_input := {named.get(i) or text(i)}.\n")
        names.append(f"u{k}")
    return names


def chunked(name, typ, items, width=100):
    """Definitions of the list items as name, in pieces of at most width elements (the
    parser's nesting stays small)."""
    out, pieces = [], []
    for start in range(0, len(items), width):
        body = "nil"
        for item in reversed(items[start:start + width]):
            body = f"(cons {item} {body})"
        pieces.append(f"{name}_{len(pieces) + 1}")
        out.append(f"Definition {pieces[-1]} : {typ} := {body}.\n")
    body = "nil"
    for piece in reversed(pieces):
        body = f"(app {piece} {body})"
    out.append(f"Definition {name} : {typ} := {body}.\n")
    return "".join(out)


# ----------------------------------------------------------------------------------------
# Rocq

PRELUDE = r"""(** Generated by audit/bridge/census/rocq_check.py; see its docstring.  The
    programs [u<k>] are the entry programs of the certified functions listed in
    functions.tsv, rendered by LeanCodegen.CompCert.V318.RocqEncoding.renderProgramInput. *)
From Stdlib Require Import String List PArith.
From compcert Require Import Coqlib Maps Errors AST Ctypes Clight.
Require Import Bridge.LeanClightRepresentation.
Require Import Bridge.BridgeCheck.
Require Bridge.Mirror.
Require Bridge.ClightEq.

Definition P (p : positive) : LeanClight.positive := Bridge.Mirror.mirror_positive p.

(** LP64.sourceIdentifier: [positive_bit0] of [positive_one] followed, per character, by its
    21 bits from the least significant one down. *)
Fixpoint push_bits (k v : nat) (p : LeanClight.positive) : LeanClight.positive :=
  match k with
  | O => p
  | S k => push_bits k (Nat.div2 v) (if Nat.even v then LeanClight.positive_bit0 p else LeanClight.positive_bit1 p)
  end.
Fixpoint push_chars (s : string) (p : LeanClight.positive) : LeanClight.positive :=
  match s with EmptyString => p | String c s => push_chars s (push_bits 21 (Ascii.nat_of_ascii c) p) end.
Definition I (s : string) : LeanClight.positive := LeanClight.positive_bit0 (push_chars s LeanClight.positive_one).

(** Every external function admitted: the externals are the runtime's contracts. *)
Definition admit_all : external_check := fun _ _ _ _ => true.

(** The parts of [bridge_check] at the translation of [u]. *)
Definition parts (u : LeanClight.program_input) : bool * bool * bool * bool * bool * bool * nat :=
  match LeanClight.make_program u with
  | OK cp =>
      let defs := Ctypes.prog_defs cp in
      let main := Ctypes.prog_main cp in
      let dm := PTree_Properties.of_list defs in
      let r := reach_from dm (length defs) (main :: nil) in
      (true, bridge_check cp admit_all,
       forallb (fun id => if Pos.eqb id main then true else
                  match dm ! id with Some (Gfun fd) => fun_check_b admit_all r fd | _ => true end) r,
       match dm ! main with Some (Gfun fd) => fun_check_b admit_all r fd | _ => false end,
       main_check dm main, Bridge.ClightEq.globals_init_b defs,
       length (filter (fun id => if Pos.eqb id main then false else
                  match dm ! id with Some (Gfun (Internal _)) => true | _ => false end) r))
  | Error _ => (false, false, false, false, false, false, O)
  end.

Definition error_of (u : LeanClight.program_input) : errmsg :=
  match LeanClight.make_program u with OK _ => nil | Error m => m end.
"""

PARTS = re.compile(r"=\s*\(((?:\s*(?:true|false)\s*,){6}\s*\d+)(?:%nat)?\s*\)\s*:\s*bool")


def includes(compose):
    flags = ["-Q", f"{LEAN_IMPORT}/src", "LeanImport", "-I", f"{LEAN_IMPORT}/src", "-R", compose, "Bridge"]
    for d in "lib common x86_64 x86 backend cfrontend driver cparser export".split():
        flags += ["-R", f"{COMPCERT_TREE}/{d}", f"compcert.{d}"]
    return flags + ["-R", f"{COMPCERT_TREE}/flocq", "Flocq", "-R", f"{COMPCERT_TREE}/MenhirLib", "MenhirLib"]


def rocq(out, compose, name, log):
    command = ["/usr/bin/time", "-f", "TIME_%e_s_MAXRSS_%M_KB", "rocq", "compile", "-test-mode", "-w",
               "-register-all"] + includes(compose) + ["-R", out, "RocqCheck", f"{name}.v"]
    with open(log, "w") as handle:
        try:
            run = subprocess.run(command, cwd=out, stdout=handle, stderr=subprocess.STDOUT, timeout=7200)
        except subprocess.TimeoutExpired:
            return 124, f"rocq compile {name}.v: timeout 7200 s", ("7200", "?")
    with open(log) as handle:
        text = handle.read()
    timing = re.findall(r"TIME_(\S+)_s_MAXRSS_(\d+)_KB", text)
    return run.returncode, text, timing[-1] if timing else ("?", "?")


# ----------------------------------------------------------------------------------------
# The steps

def dump_rocq(module, names, tree, fingerprint, timeout):
    """[(k, cName, Lean name, rewritten program or None, error or None)] of one module, from
    ClightDump --rocq, and the seconds it took."""
    source = fc.source_of(module, tree, fingerprint)
    if source is None:
        raise RuntimeError(f"{module}: no source file")
    command = ["lake", "env", "lean", "--run", fc.DUMPER, "--rocq", source, module] + [fc.encode(n) for n in names]
    process = subprocess.Popen(command, cwd=tree, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    rows, pending, start, ended = [], {}, time.time(), False
    for line in process.stdout:
        if time.time() - start > timeout:
            process.kill()
            raise RuntimeError(f"{module}: timeout {timeout} s")
        fields = line.rstrip("\n").split("\t")
        if fields[0] == "NAME":
            k, cname, lname = fields[1], fields[2], fields[3]
            pending[k] = (cname, lname)
        elif fields[0] == "ROCQ":
            k, program = fields[1], fields[3]
            text = rewrite(program)
            if unrewrite(text) != program:
                raise RuntimeError(f"{module} {k}: the rewrite of the rendered program does not decode back")
            rows.append((k, *pending.pop(k), text, None))
        elif fields[0] == "ERR":
            rows.append((fields[1], *pending.pop(fields[1], ("?", "?")), None, "\t".join(fields[2:])))
        elif fields[0] == "END":
            ended = True
    err = process.stderr.read()
    if process.wait() != 0 or not ended:
        raise RuntimeError(f"{module}: the dumper exited {process.returncode} (END line: {ended})\n{err[-2000:]}")
    if len(rows) != len(names):
        raise RuntimeError(f"{module}: {len(rows)} rows for {len(names)} requested functions")
    return rows, time.time() - start


def python_census(modules, corpus, tree, out):
    """The census JSON rows of modules: the reports of modules alone in <out>/corpus, dumped
    into <out>/dumps."""
    sub = os.path.join(out, "corpus")
    shutil.rmtree(sub, ignore_errors=True)
    os.makedirs(sub)
    for m in modules:
        for suffix in (".json", ".run.json"):
            path = os.path.join(corpus, m + suffix)
            if os.path.exists(path):
                shutil.copy(path, sub)
    script = os.path.join(os.path.dirname(HERE), "fragment_census.py")
    common = ["--tree", tree, "--corpus", sub, "--dumps", os.path.join(out, "dumps")]
    for step in (["dump", "--jobs", "4"], ["census", "--json", os.path.join(out, "census.json")]):
        run = subprocess.run([sys.executable, script, step[0]] + common + step[1:], capture_output=True, text=True)
        if run.returncode != 0:
            raise RuntimeError(f"fragment_census.py {step[0]} exited {run.returncode}\n{run.stdout[-3000:]}{run.stderr[-3000:]}")
    with open(os.path.join(out, "census.json")) as handle:
        data = json.load(handle)
    return {(r["module"], r["cName"]): r for r in data["functions"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("modules", nargs="*")
    parser.add_argument("--all", action="store_true", help="every module with a certified function")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--tree", default=ROOT)
    parser.add_argument("--corpus", default=None)
    parser.add_argument("--out", default=None)
    parser.add_argument("--compose", default=None)
    parser.add_argument("--timeout", type=int, default=900)
    a = parser.parse_args()
    tree = os.path.abspath(a.tree)
    corpus = os.path.abspath(a.corpus or os.path.join(tree, "audit", "corpus", "out"))
    out = os.path.abspath(a.out or os.path.join(tree, "build", "rocqcheck"))
    compose = os.path.abspath(a.compose or os.path.join(tree, "build", "compose"))
    os.makedirs(out, exist_ok=True)
    functions, _ = fc.certified_functions(corpus)
    modules = sorted(functions) if a.all else a.modules
    if not modules:
        raise SystemExit("rocq_check: name modules or --all")
    missing = [m for m in modules if m not in functions]
    if missing:
        raise SystemExit(f"rocq_check: no certified function in the corpus reports of {missing}")
    fingerprint = fc.tree_fingerprint(tree)
    terms, rows = Terms(), []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        futures = [pool.submit(dump_rocq, m, functions[m], tree, fingerprint, a.timeout) for m in modules]
        for m, future in zip(modules, futures):
            result, seconds = future.result()
            for k, cname, lname, text, error in result:
                rows.append((m, k, cname, lname, terms.parse(text) if error is None else "error: " + error))
            print(f"rendered {m}: {len(functions[m])} functions, {round(seconds)} s", flush=True)
    errors = [r for r in rows if isinstance(r[4], str)]
    good = [r for r in rows if not isinstance(r[4], str)]
    with open(os.path.join(out, "Check.v"), "w") as handle:
        handle.write(PRELUDE)
        names = emit(terms, [(i + 1, r[4]) for i, r in enumerate(good)], handle)
        handle.write(chunked("programs", "list LeanClight.program_input", names))
        for n in names:
            handle.write(f"Eval vm_compute in parts {n}.\n")
    with open(os.path.join(out, "functions.tsv"), "w") as handle:
        for i, r in enumerate(good):
            handle.write(f"u{i + 1}\t{r[0]}\t{r[2]}\t{r[3]}\n")
    size = os.path.getsize(os.path.join(out, "Check.v"))
    print(f"Check.v: {len(good)} programs, {size} bytes; {len(errors)} functions not rendered", flush=True)
    code, text, timing = rocq(out, compose, "Check", os.path.join(out, "Check.log"))
    print(f"rocq compile Check.v: exit {code}, {timing[0]} s, max RSS {timing[1]} KB", flush=True)
    if code != 0:
        print(text[-3000:])
        return 1
    values = [tuple(x.strip() for x in m.group(1).split(",")) for m in PARTS.finditer(text)]
    if len(values) != len(good):
        print(f"Check.log: {len(values)} values for {len(good)} programs")
        return 1
    with open(os.path.join(out, "Verdicts.v"), "w") as handle:
        handle.write("(** Generated by audit/bridge/census/rocq_check.py: the parts of bridge_check at every\n"
                     "    program of Check.v, by computation. *)\nFrom Stdlib Require Import List.\n"
                     "Require Import RocqCheck.Check.\n\n")
        handle.write(chunked("values", "list (bool * bool * bool * bool * bool * bool * nat)",
                             [f"({', '.join(v[:6])}, {v[6]}%nat)" for v in values]))
        handle.write("Theorem verdicts : map parts programs = values.\nProof. vm_compute. reflexivity. Qed.\n\n"
                     "Print Assumptions verdicts.\n")
    code, vtext, vtiming = rocq(out, compose, "Verdicts", os.path.join(out, "Verdicts.log"))
    print(f"rocq compile Verdicts.v: exit {code}, {vtiming[0]} s, max RSS {vtiming[1]} KB", flush=True)
    if code != 0:
        print(vtext[-3000:])
        return 1
    trusted = os.path.join(tree, "audit", "bridge", "compose", "trusted-assumptions.txt")
    check = subprocess.run([sys.executable, os.path.join(tree, "audit", "bridge", "scripts", "check_assumptions.py"),
                            trusted, os.path.join(out, "Verdicts.log"), "fail"], capture_output=True, text=True)
    print("assumption check (fail) RocqCheck.Verdicts.verdicts: exit", check.returncode)
    print(check.stdout.rstrip())
    if check.returncode != 0:
        return 1
    census = python_census(modules, corpus, tree, out)
    disagree = 0
    counts = {"bridge_check": 0, "reached": 0, "entry": 0}
    lines = []
    for (m, k, cname, lname, node), v in zip(good, values):
        ok, bc, rest, entry, mc, gi, n = v
        counts["bridge_check"] += bc == "true"
        counts["reached"] += rest == "true"
        counts["entry"] += entry == "true"
        row = census.get((m, cname))
        if row is None:
            lines.append(f"DISAGREE {m} {lname} {cname}: not in the census")
            disagree += 1
            continue
        d = row["direct"]
        predicted = not d["blockers"] and not d["indirect"]
        notes = []
        if ok != "true":
            notes.append("the translation fails")
        if (rest == "true") != predicted:
            notes.append(f"function check at the reached functions {rest}, census {predicted}")
        if int(n) != d["reached"]:
            notes.append(f"{n} internal functions reached, census {d['reached']}")
        if notes:
            disagree += 1
            lines.append(f"DISAGREE {m} {lname} {cname}: " + "; ".join(notes))
    for m, k, cname, lname, error in errors:
        disagree += 1
        lines.append(f"DISAGREE {m} {lname} {cname}: not rendered ({error})")
    print("\n".join(lines))
    print(f"rocq_check: {len(rows)} certified functions of {len(modules)} modules ({', '.join(modules) if len(modules) < 10 else 'every module with one'}); "
          f"rendered {len(good)}; bridge_check true at {counts['bridge_check']}; function check at every "
          f"function reached but the entry {counts['reached']}; at the entry {counts['entry']}; "
          f"{disagree} disagreements with the Python census")
    return 1 if disagree else 0


if __name__ == "__main__":
    sys.exit(main())
