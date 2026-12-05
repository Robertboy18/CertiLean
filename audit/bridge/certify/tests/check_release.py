#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regression of the release record (audit/bridge/certify/release.py):

    python3 audit/bridge/certify/tests/check_release.py <work directory>

It writes scratch trees (no Lean, no Rocq) with a table of three certify rows, the Lean entry
module with its imports (a closure of 6 modules under the roots lit, certify, lake and toolchain,
Init.Prelude a `module` file, its ModuleData.isModule set, with .olean.server, .olean.private,
.ir.sig and .ir parts as the toolchain's; each .olean a version-2 file whose header lists its
imports, fake_olean, so that olean.py reads the closure from the headers, with
LeanCodegen.EndToEnd.Entry a transitive-only import), its .olean and its log, written by
audit/bridge/certify/evidence.py run (compose.sh's lean step) over a stub `lean` that prints the
#print axioms lines and the `lean import` closure and writes the .olean, the bind log of
evidence.py bind (compose.sh's bind step) over the real audit/bridge/scripts/
bind_statement.py and a stub `lean4export` that prints a small lean4export 3.1.0 export per pair of
rocq/bind.txt (b.Runs := forall p : Prop, p -> p with b.runs := fun p h => h, the entry's
<S>_Runs := b.Runs with <S>_runs := b.runs: fixtures for the structural checks of
bind_statement.py, which does not type-check; the Lean kernel does in compose.sh), a fabricated
toolchain (COMPCERT_TREE, LEAN_IMPORT, OPAM_SWITCH_PREFIX: the .vo files the rows load), a bridge
directory (ImportStep.v, a file it Loads, the out/step.ndjson it imports, an export of every
row's two statements, EvalExpr.v), the common Frontend files (FrontendEntry.v,
Compare<X>.v), the current allow-list (two --trusted files) and per row the files of c5.sh's
row mode in the layout c5.sh writes (Entry<rowid>.v with its lemmas, .vo, .glob, .out;
Compiled<rowid>.v, .vo, .glob, its PA_ .v and raw log, LOC_ log and assumptions summary; each
.glob with the DIGEST of its .v and the libraries it loads), then runs release.py on each.  Cases:
  ok: every row's conditional theorem checked, its Lean run theorem checked and bound to the
    statement Rocq imports ("Lean proof checked and bound to the Rocq premise; the premise itself
    remains a hypothesis of the Rocq theorem"), compilation equation open, assembly theorem
    conditional; "0 of 3" with every premise discharged, "3 of 3" conditional theorems and
    bound proofs, exit 0.
  tags: row 2's Entry .out has coqc's error inside <tag>_tags and no .vo: its first failing
    premise is tags, entry_check and chain closed before it, rn and noext not checked; exit 1.
  word: row 2's error is inside <tag>_word (not a premise): no premise fails, no .vo, exit 1.
  unreached: row 3 has no Entry file, and a fourth row names no Lean entry constant: "not
    reached: #3 #4", exit 1.
  stale: row 1's .vo and .out are older than its .v: "no premise checked", exit 1.
  runs: the lean step ran without row 1's theorem (its log has no axioms of it): Lean run theorem
    not checked, exit 1.
  stale-summary: row 2's raw PA_ log lists an axiom outside the allow-list
    while its summary still says 0 not in the list: row 2's conditional theorem not checked, exit 1.
  allow-list (ii): the current compiler-statement list lacks a name that every raw log lists
    (c5.sh's summaries were written against the old list): no row checked, exit 1.
  import (iii): Compare<X>.vo of row 2 is newer than row 2's Entry .vo: no premise checked
    (stale inputs), exit 1.
  step (iii): the bridge's out/step.ndjson (Lean Import of ImportStep.v) is newer than
    ImportStep.vo, which every Entry .vo loads: no row checked, exit 1.
  source (iii): Compare<X>.v of row 3 changed after its .vo with the same mtime: the .glob
    DIGEST is not its MD5, no premise checked, exit 1.
  raw-log (iv): row 3 has its summary and no raw PA_ log: conditional theorem not checked, exit 1.
  glob: row 1's Entry .glob is missing: no premise checked, exit 1.
  unresolved: COMPCERT_TREE unset: the compcert libraries do not resolve, no row checked, exit 1.
  lean-import: an .olean that BridgeCertifyEntries imports is rebuilt (other bytes) after the
    lean step: stale evidence, Lean run theorem not checked at every row, exit 1.
  order: the entry source, then an old clean log, then a rebuilt import, then a
    rebuilt entry .olean, each newer than the one before (an mtime check alone takes it
    for fresh): stale evidence (the .olean and the import), 0 of 3, exit 1.
  no-evidence: a log without its evidence block (the lean step): stale, exit 1.
  edited: the log's Lean output changed after the block: stale, exit 1.
  olean-rebuilt: the entry .olean alone rewritten: stale, exit 1.
  toolchain-part: the .private part of a toolchain import changed: stale, exit 1.
  touch: the mtime of every Lean file moved, the bytes kept: 3 of 3, exit 0 (no mtime counts).
  rebuilt: an import rebuilt and the lean and bind steps rerun: 3 of 3, exit 0.
  producer-axioms, producer-root, producer-changed, producer-olean, producer-closure: evidence.py
    run refuses (exit 1, no block) an axiom outside Lean's three (and the record then counts no
    row), an import under no root, an import changed while Lean runs, an .olean that the run did
    not write, and a direct import of the source missing from the logged closure.
The resolution and the transitive closure:
  producer-transitive: the printed closure lacks LeanCodegen.EndToEnd.Entry, which only a module
    of the closure imports (a direct-import check alone passes it): evidence.py run refuses.
  transitive: the clean log with that import line and its evidence line removed, the hashes
    resealed: stale (not the transitive closure of the .olean headers), 0 of 3, exit 1.
  producer-shadow: a printed file (lit/BridgeCertify/M_A.olean) that is not its module's
    resolution over the printed search path (certify, earlier, has BridgeCertify): refused.
  producer-search: no `lean search` line: refused.
  shadow: a same-named BridgeCertify/M_A.olean (and M_B) placed under lake, which precedes
    certify in the search path, after the run: stale (the hashed files are not what the modules
    resolve to now), 0 of 3, exit 1.
  v1-log: a v1 block (the producer): stale, exit 1.
The artifact manifest (the files that Lean 4.35's importModules reads for
a module, olean.py's manifest) and the names:
  v2-log: a v2 block (an older producer, no artifact manifest): stale, exit 1.
  toolchain-ir, toolchain-ir-sig: Init.Prelude's .ir, then its .ir.sig, changed after the run:
    stale, 0 of 3, exit 1.
  ir-added: an .ir.sig and .ir added beside LeanCodegen/EndToEnd/Entry.olean (no IR at the
    run) after the run: Lean would read them, so stale, exit 1.
  root-split: the lean step writes a `module` root (isModule set) with its .olean.server,
    .olean.private, .ir.sig and .ir, the bind step reruns: 3 of 3 with the five parts in the
    manifest, exit 0.
  root-private, root-server: that tree with the root's .olean.private, then its .olean.server,
    changed after both steps: stale (the Lean run and the bind), 0 of 3, exit 1.
  root-ir-later: an .ir.sig added beside a non-module root after both steps: stale, exit 1.
  producer-root-ir: an .ir.sig left beside the root before the run (an exporter would load it
    with the new .olean): evidence.py run refuses.
  name-dotted: a lake module LeanCodegen.«B.C» (text form LeanCodegen.B%2eC) imported by
    LeanCodegen.EndToEnd.Entry, at lake/LeanCodegen/B.C.olean as Lean's modToFilePath gives, a
    decoy lake/LeanCodegen/B/C.olean (where splitting the dotted text would look): the lean and
    bind steps rerun, 3 of 3 with 7 imports, exit 0; then name-dotted-stale: B.C.olean changed:
    stale (the import LeanCodegen.B%2eC), exit 1; the decoy changed instead: still 3 of 3.
  name-space: the same with LeanCodegen.«B C» (LeanCodegen.B%20C, lake/LeanCodegen/B C.olean,
    its path logged as B%20C.olean): 3 of 3, exit 0.
  name-space-direct: the same, imported directly by the entry source in one line with another
    module (`import LeanCodegen.«B C» Lean.Elab`) and by the root .olean's header: the
    lean step's and the record's direct-import checks find it in the closure, 3 of 3, exit 0.
  producer-names: evidence.py run refuses a logged name with a `..` component, a name not in
    its one text form (`%41`), and a `lean import-unsupported` line (a numeric component).
  names: olean.py's encode/decode round trip and refusals, the import-line split, modToFilePath of
    A.«B.C», the name of a path back, the name literal of lean4export and the supported-name check.
  bind-env: every export ran with the LEAN_PATH and LEAN_SYSROOT that bind set (the stub prints
    them to the log).
  bind-env-set, bind-shadow, bind-closure: evidence.py bind refuses (exit 1, the log left with
    the reason and no block) a command that sets LEAN_PATH, an exporter search path (lit first)
    where BridgeCertify.M_A resolves to a shadow in lit, and one where a module of the closure
    (LeanCodegen.EndToEnd.Entry) resolves to a file in lit other than the Lean run's; the Lean
    run is still checked (certify and lake precede lit in its path), no row bound.
  bind-shadow-later: bound over the lit-first path, then the shadow placed in lit: not bound
    (verify_bind recomputes the exporter's resolution now), exit 1.
  discharge: row 1 has a fabricated Compiles<rowid>.v whose Qed theorem states the compilation
    equation: "discharged by Compiles<rowid>.<tag>_compiles", the assembly theorem still
    conditional (Box Runs open), "0 of 3" with every premise discharged, exit 0.
  discharge-admitted: that theorem ends in Admitted: INCONSISTENT, exit 2.
  misstated: row 2's chain lemma is stated at E for E_all: INCONSISTENT, exit 2.
  admitted: row 2's tags lemma ends in Admitted: INCONSISTENT, exit 2.
  axioms: row 3's Lean theorem depends on sorryAx in a log whose hashes match (forged: the
    producer refuses it): INCONSISTENT, exit 2.
  entry: row 1's Abbreviation names another constant: INCONSISTENT, exit 2.
The bind:
  unbound: no bind log: "Rocq run premise not bound" at every row, the Rocq checks and the
    conditional theorem still checked, "0 of 3" bound, exit 1.
  bind-step: the step export rewritten (row 2's statement at row 3's b.Runs) with its mtime kept,
    so ImportStep.vo is not older than it: not bound (the sha256 of the step), exit 1.
  bind-pairs: bind.txt without row 3's pairs: not bound (the logged pairs are not bind.txt's), exit 1.
  bind-edited: the bind log's output changed after its block: not bound, exit 1.
  bind-forged: bind_statement.py's line of a pair lists sorryAx, the hashes resealed: not bound,
    exit 1.
  bind-axioms, bind-statement, bind-type, bind-changed: evidence.py bind refuses (exit 1, no
    block) a proof export that declares sorryAx, an entry statement at another row's b.Runs (its
    closure differs from the step's), an entry theorem stated at b.Runs instead of its <S>_Runs,
    and an .olean changed while lean4export runs; the record then binds no row.
The release application (--generate, then the files that run.sh release compiles,
fabricated as above, then --apply):
  generate: row 2's tags lemma fails: Release<rowid>.v of rows 1 and 3 only, "2 of 3", rows.txt
    names them; each file's theorem has exactly the hypotheses tp, runs (Box Runs of the row's
    entry) and compiles (the compilation equation of Compare<X>.E), its conclusion at the row's
    int, and its proof applies FrontendEntry.entry_compiled at exactly the five lemmas of the
    row's Entry file, each a Qed lemma there; exit 0.
  apply-unchecked: that tree compiled and recorded with --apply: rows 1 and 3 checked, row 2
    "not generated", exit 1 (not 3: no generated row fails).
  apply: every row checked, "3 of 3", exit 0.
  apply-error: row 2's .out has Rocq's error at a line of its Release file and no .vo: the
    application fails with that line, exit 3.
  apply-outside: row 3's raw PA_ log lists an axiom outside the allow-list: fails, exit 3.
  apply-edited: row 1's Release file ends with an added Axiom line (not the generated text):
    fails, exit 3.
  apply-missing: row 1 has no Release file: fails, exit 3.
  apply-uncompiled: row 1's Release file has no .out and no .vo: fails, not compiled, exit 3.
  apply-stale: row 2's Release .vo is older than its Entry .vo: fails (stale input), exit 3.
  stage, stage-error, stage-outside: `run.sh release` itself (copied with release.py, evidence.py
    and check_assumptions.py into a scratch repository holding a tree as above, the tree's lake
    root in the repository's .lake, its times moved to the past) with a stub `rocq` on PATH that writes the .vo and .glob of a compiled file and
    the Check and Print Assumptions lines of a PA_ file, and checks the options (Bridge the
    certify rows' compose directory, Frontend c4, Release `.`): every application checked and
    each file compiled once, its PA_ file once (exit 0); the stub fails on row 2's file (exit
    3, row 2 fails with the stub's line); the stub prints an outside axiom for row 3 (exit 3).
  labels: over the output of every case, a premise column (runs, compilation equation) says
    "discharged" only as "discharged by <the name of a Qed theorem of the tree>", the status,
    Rocq checks, conditional theorem and application columns never say "discharged", and the
    assembly theorem says "every premise discharged" only when both premise columns do; and
    the check finds the forged lines of a discharged column without a name, a name that is not
    a Qed theorem, an assembly theorem with an open premise, a Rocq run premise and an
    application said discharged, and a bound run proof whose premise is not said to remain a
    hypothesis.
Each case prints PASS with its exit code and the output its first pattern matched (shortened), or
FAIL with the reason; the last line counts them; the script exits 1
when one fails.
"""
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import time
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
RELEASE = os.path.join(HERE, "..", "release.py")
EVIDENCE = os.path.join(HERE, "..", "evidence.py")
ROWS = [("M.A", "M.A.f", "BridgeCertifyEntry.Certify1_f", "lp_f((uint8_t)1)", "20"),
        ("M.B", "M.B.g'", "BridgeCertifyEntry.Certify2_g", "lp_g((uint32_t)3)", "7"),
        ("M.B", "M.B.h", "BridgeCertifyEntry.Certify3_h", "lp_h()", "42")]
TOOLCHAIN = {"COMPCERT_TREE": "compcert", "LEAN_IMPORT": "rli", "OPAM_SWITCH_PREFIX": "opam"}
TC_FILES = ["compcert/lib/Coqlib.vo", "compcert/common/Errors.vo", "compcert/driver/Compiler.vo", "rli/src/Lean.vo",
            "opam/lib/coq/user-contrib/Stdlib/Strings/String.vo"]
ALLOWED = "ax_one : Prop\nax_two : nat -> Prop\n"
COMPILER = "cc_oracle : Prop\n"


def entry_v(x, tag, entry, word):
    c = f"Compare{x}"
    return f"""(* Generated by audit/bridge/frontend/c5.sh: the row ({x}, f) of t. *)
From Frontend Require Tags Globals FrontendCompare Inject TransportCheck Main FrontendEntry {c}.

Abbreviation entry := Bridge.ImportStep.{entry}.

(** The premises (comment: no external function admitted). *)
Lemma {tag}_entry_check : FrontendEntry.entry_check_b entry = true.
Proof. unfold FrontendEntry.entry_check_b. lazy. reflexivity. Qed.

Lemma {tag}_chain : FrontendEntry.entry_chain_b entry {c}.E_all = true.
Proof.
  unfold FrontendEntry.entry_chain_b.
  lazy.
  reflexivity.
Qed.

Lemma {tag}_main_void :
  match FrontendEntry.entry_program entry with
  | OK cq => Frontend.Main.main_void_b {c}.E_all
  | Error _ => false
  end = true.
Proof.
  lazy.
  reflexivity.
Qed.

Lemma {tag}_tags : Frontend.Tags.check_tags {c}.rn_pairs {c}.E_all {c}.E_rn = true.
Proof. vm_compute. reflexivity. Qed.

Lemma {tag}_rn : Frontend.Globals.check_rn {c}.rn_pairs {c}.E_rn {c}.E = true.
Proof. vm_compute. reflexivity. Qed.

Lemma {tag}_noext : Inject.side_b {c}.E_rn {c}.E_rn && TransportCheck.noext_b {c}.E_rn = true.
Proof. vm_compute. reflexivity. Qed.

Lemma {tag}_word : FrontendEntry.entry_word entry = Integers.Int.repr {word}.
Proof.
  unfold FrontendEntry.entry_word.
  vm_compute. reflexivity.
Qed.

Eval lazy in ("ENTRY_CHAIN", 0).
"""


def compiled_v(x, tag, rowid):
    c = f"Compare{x}"
    return f"""(* Generated by audit/bridge/frontend/c5.sh. *)
Theorem {tag}_entry_compiled tp :
  Bridge.EvalExpr.Box R ->
  Compiler.transf_clight_program {c}.E = OK tp ->
  goal.
Proof.
  rewrite <- Entry{rowid}.{tag}_word.
  exact (fun R P => FrontendEntry.entry_compiled Entry{rowid}.entry {c}.E_all {c}.E_rn {c}.E
    {c}.rn_pairs {c}.rn_pairs tp R Entry{rowid}.{tag}_entry_check Entry{rowid}.{tag}_chain
    Entry{rowid}.{tag}_tags Entry{rowid}.{tag}_rn Entry{rowid}.{tag}_noext P).
Qed.
"""


def compiles_v(x, tag, rowid, close="Qed."):
    return f"""(* A proof of the compilation equation of the row (no step writes one today). *)
From compcert Require Compiler.
From Frontend Require Compare{x}.

Definition tp := Compiler.the_asm_of_the_artifact.

Theorem {tag}_compiles : Compiler.transf_clight_program Compare{x}.E = Errors.OK Compiles{rowid}.tp.
Proof.
  reflexivity.
{close}
"""


def ids(function, const):
    x = const.split(".")[-1] + "Wrap"
    fid = re.sub(r"[^A-Za-z0-9_]", "_", function)
    return x, f"{x}_{fid}", x[0].lower() + x[1:] + "_" + fid


def write(path, text, t):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    os.utime(path, (t, t))


def write_bytes(path, data, t):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as fh:
        fh.write(data)
    os.utime(path, (t, t))


def fake_olean(imports, salt, is_module=False):
    """A Lean 4.35 .olean that audit/bridge/certify/olean.py reads: the header (`olean`, version
    2, a base address, the root object) and the compacted objects of a ModuleData whose imports
    are `imports` (names in olean.py's text form; each Name.str cell, its string, each Import,
    the Array Import) and whose isModule is `is_module`, then `salt` (the bytes after the graph,
    which vary the sha256)."""
    base, objs = 0x10000000, []

    def put(tag, other, body):
        body += b"\0" * (-len(body) % 8)
        off = 96 + sum(len(o) for o in objs)
        objs.append(struct.pack("<iHBB", 1, 0, other, tag) + body)
        return base + off

    def name(text):
        ptr = 1  # lean_box(0): Name.anonymous
        for c in (urllib.parse.unquote(e) for e in text.split(".")):  # olean.py's text form
            b = c.encode() + b"\0"
            s_ptr = put(249, 0, struct.pack("<QQQ", len(b), len(b), len(c)) + b)
            ptr = put(1, 2, struct.pack("<QQQ", ptr, s_ptr, 0))
        return ptr
    imps = [put(0, 1, struct.pack("<Q", name(m)) + b"\0\1\0") for m in imports]
    arr = put(246, 0, struct.pack("<QQ", len(imps), len(imps)) + b"".join(struct.pack("<Q", i) for i in imps))
    empty = put(246, 0, struct.pack("<QQ", 0, 0))
    root = put(0, 5, struct.pack("<QQQQQ", arr, empty, empty, empty, empty) + (b"\1" if is_module else b"\0"))
    head = (b"olean\2\1" + b"4.35.0 (check_release.py)").ljust(40, b"\0") + b"0" * 40 + struct.pack("<QQ", base, root)
    return head + b"".join(objs) + salt.encode()


def rocq(v, logical, libs, text, t):
    """v (at t - 1) with its .vo and .glob (at t), the .glob loading `libs`."""
    write(v, text, t - 1)
    glob = (f"DIGEST {hashlib.md5(text.encode()).hexdigest()}\nF{logical}\n"
            + "".join(f"R{10 * k}:{10 * k + len(l)} {l} <> <> lib\n" for k, l in enumerate(libs, 1))
            + f"R900:910 {logical} <> some_def def\n")
    write(v[:-2] + ".glob", glob, t)
    write(v + "o", "", t)


def pa(c4, file, name, t, axioms, root="Frontend"):
    key = f"{file}_{name}"
    write(f"{c4}/PA_{key}.v", f"Require {root}.{file}.\nCheck {root}.{file}.{name}.\nPrint Assumptions {root}.{file}.{name}.\n", t)
    write(f"{c4}/PA_{key}.log", f"{file}.{name}\n     : forall tp, goal\n\nAxioms:\n{axioms}", t + 1)
    write(f"{c4}/LOC_{key}.log", "", t + 1)
    write(f"{c4}/assumptions-{key}.txt", f"{c4}/PA_{key}.log: {axioms.count(chr(10))} assumptions, 0 not in {c4}/trusted-compiled.txt\n", t + 1)


LEAN_IMPORTS = [("Init.Prelude", "toolchain", "Init/Prelude.olean"), ("Lean.Elab", "toolchain", "Lean/Elab.olean"),
                ("LeanCodegen.EndToEnd.Entry", "lake", "LeanCodegen/EndToEnd/Entry.olean"),
                ("BridgeGeneralEntry", "lit", "BridgeGeneralEntry.olean"),
                ("BridgeCertify.M_A", "certify", "BridgeCertify/M_A.olean"),
                ("BridgeCertify.M_B", "certify", "BridgeCertify/M_B.olean")]
# The header imports of each fixture .olean: the closure of BridgeCertifyEntries over them is
# LEAN_IMPORTS (LeanCodegen.EndToEnd.Entry only a transitive import).
OLEAN_IMPORTS = {"Init.Prelude": [], "Lean.Elab": ["Init.Prelude"], "LeanCodegen.EndToEnd.Entry": ["Lean.Elab"],
                 "BridgeGeneralEntry": ["LeanCodegen.EndToEnd.Entry"], "BridgeCertify.M_A": ["LeanCodegen.EndToEnd.Entry"],
                 "BridgeCertify.M_B": ["LeanCodegen.EndToEnd.Entry", "BridgeCertify.M_A"],
                 "BridgeCertifyEntries": ["BridgeGeneralEntry", "BridgeCertify.M_A", "BridgeCertify.M_B", "Lean.Elab"]}


MODULE_FILES = {"Init.Prelude"}  # `module` files (isModule): their data in three parts


def module_olean(m, salt=None, is_module=None):
    return fake_olean(OLEAN_IMPORTS[m], f"the .olean of {m}\n" if salt is None else salt,
                      m in MODULE_FILES if is_module is None else is_module)


STUB_LEAN = """import os, shutil, sys
sys.stdout.write(open(sys.argv[1], encoding="utf-8").read())
if sys.argv[3] != "-":
    shutil.copyfile(sys.argv[3], sys.argv[2])
    for a, b in ((".olean.server", ".olean.server"), (".olean.private", ".olean.private"), (".ir.sig", ".ir.sig"), (".ir", ".ir")):
        if os.path.exists(sys.argv[3][:-6] + a):
            shutil.copyfile(sys.argv[3][:-6] + a, sys.argv[2][:-6] + b)
for f in sys.argv[4:]:
    open(f, "a").write("changed while Lean ran\\n")
"""


def lean_dirs(root, lake=None):
    """The roots of the Lean step's LEAN_PATH in a tree: label -> directory (the toolchain's
    lib/lean under the sysroot <root>/toolchain)."""
    return {"lit": f"{root}/certify/compose/lit", "certify": f"{root}/certify/lean", "lake": lake or f"{root}/lake",
            "toolchain": f"{root}/toolchain/lib/lean"}


def lean_path(root, lake=None):
    """compose.sh's "$lean_path:$work/lit" in a tree: lake's LEAN_PATH (lake, toolchain), certify, lit."""
    d = lean_dirs(root, lake)
    return ":".join([d["lake"], d["toolchain"], d["certify"], d["lit"]])


def enc_path(path):
    """A path in olean.py's text form: a byte other than printable ASCII but `%` as `%` and two hex digits."""
    return "".join(chr(b) if 0x21 <= b <= 0x7e and b != 0x25 else f"%{b:02x}" for b in path.encode())


def lean_output(root, lake=None, rows=(1, 2, 3), axioms="propext,\n Classical.choice, Quot.sound", imports=None, search=None):
    """What `lean` prints for BridgeCertifyEntries: the #print axioms of the rows' theorems, the
    search path and the closure of the #eval and /usr/bin/time's line."""
    d = lean_dirs(root, lake)
    out = "".join(f"'BridgeCertifyEntry.{ROWS[i - 1][2].split('.')[-1]}_runs' depends on axioms: [{axioms}]\n" for i in rows)
    out += "".join(f"lean search {enc_path(p)}\n" for p in (lean_path(root, lake).split(":") + [d["toolchain"]] if search is None else search))
    out += "".join(f"lean import {m} {enc_path(d[label] + '/' + rel)}\n" for m, label, rel in (LEAN_IMPORTS if imports is None else imports))
    return out + "TIME_1.00_s_MAXRSS_1000_KB\n"


def lean_step(root, lake=None, rows=(1, 2, 3), out=None, olean="the .olean of BridgeCertifyEntries\n", change=(), split=False,
              root_imports=None):
    """compose.sh's lean step of BridgeCertifyEntries (evidence.py run, generate.py's text) over a
    stub of `lean` that prints `out` (default lean_output), writes the .olean (module_olean with
    the salt `olean`, unless `olean` is "-"; with `split`, a `module` root, isModule set, and its
    .olean.server, .olean.private, .ir.sig and .ir beside it) and appends to the files `change`
    while it runs; `root_imports` replaces the root .olean's header imports: (exit, output)."""
    d, b = lean_dirs(root, lake), f"{root}/certify/compose"
    os.makedirs(f"{b}/log", exist_ok=True)
    with open(f"{root}/stub-lean.out", "w", encoding="utf-8") as fh:
        fh.write(lean_output(root, lake, rows) if out is None else out)
    for part in (".olean.server", ".olean.private", ".ir.sig", ".ir"):
        if os.path.exists(f"{root}/stub-lean{part}"):
            os.remove(f"{root}/stub-lean{part}")
        if split:
            with open(f"{root}/stub-lean{part}", "w", encoding="utf-8") as fh:
                fh.write(f"the {part} part of the split root, {olean}")
    if olean != "-":
        with open(f"{root}/stub-lean.olean", "wb") as fh:
            fh.write(module_olean("BridgeCertifyEntries", olean, is_module=split) if root_imports is None
                     else fake_olean(root_imports, olean, split))
    theorems = [x for i in rows for x in ("--theorem", f"BridgeCertifyEntry.{ROWS[i - 1][2].split('.')[-1]}_runs")]
    p = subprocess.run([sys.executable, EVIDENCE, "run", "--name", "BridgeCertifyEntries",
                        "--log", f"{b}/log/lean-BridgeCertifyEntries.log", "--source", f"{b}/lit/BridgeCertifyEntries.lean",
                        "--olean", f"{b}/lit/BridgeCertifyEntries.olean"]
                       + [x for k, v in d.items() for x in ("--root", f"{k}={v}")] + theorems
                       + ["--", sys.executable, "-c", STUB_LEAN, f"{root}/stub-lean.out", f"{b}/lit/BridgeCertifyEntries.olean",
                          "-" if olean == "-" else f"{root}/stub-lean.olean"] + list(change), capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def reseal(root, output_subs, block_subs, log="lean-BridgeCertifyEntries.log"):
    """The log (of compose/log) with the substitutions (a, b) in its output and in its evidence
    block, and the new output's sha256 in the block's end line: a forged log whose hashes match."""
    log = f"{root}/certify/compose/log/{log}"
    text = open(log, encoding="utf-8").read()
    i = text.index("evidence begin ")
    head, block = text[:i], text[i:]
    for a, b in output_subs:
        assert a in head, a
        head = head.replace(a, b, 1)
    for a, b in block_subs:
        assert a in block, a
        block = block.replace(a, b, 1)
    block = re.sub(r"output [0-9a-f]{64}\n$", "output " + hashlib.sha256(head.encode()).hexdigest() + "\n", block)
    with open(log, "w", encoding="utf-8") as fh:
        fh.write(head + block)


META = ('{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},'
        '"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}')
PROP = ("sort",)
STATEMENT = ("forallE", "p", PROP, ("forallE", "h", ("bvar", 0), ("bvar", 1)))  # ∀ p : Prop, p → p
PROOF_TERM = ("lam", "p", PROP, ("lam", "h", ("bvar", 0), ("bvar", 0)))  # fun p h => h


def ndjson(decls):
    """A lean4export 3.1.0 export (the rows that bind_statement.py reads) of `decls`, each (kind,
    name, type, value) with kind def, thm or axiom (value None) and terms ("sort",) (Prop),
    ("const", name), ("bvar", i), ("forallE" or "lam", binder, type, body)."""
    rows, names, exprs = [META], {"": 0}, {}

    def row(d):
        rows.append(json.dumps(d, sort_keys=True, separators=(",", ":")))

    def name(n):
        if n not in names:
            pre, _, last = n.rpartition(".")
            p = name(pre)
            names[n] = len(names)
            row({"in": names[n], "str": {"pre": p, "str": last}})
        return names[n]

    def expr(t):
        if t not in exprs:
            if t[0] == "sort":
                d = {"sort": 0}
            elif t[0] == "const":
                d = {"const": {"name": name(t[1]), "us": []}}
            elif t[0] == "bvar":
                d = {"bvar": t[1]}
            else:
                ty, body = expr(t[2]), expr(t[3])
                d = {t[0]: {"binderInfo": "default", "body": body, "name": name(t[1]), "type": ty}}
            exprs[t] = len(exprs)
            d["ie"] = exprs[t]
            row(d)
        return exprs[t]

    for kind, n, ty, value in decls:
        body = {"levelParams": [], "name": name(n), "type": expr(ty)}
        if kind == "axiom":
            body["isUnsafe"] = False
        else:
            body.update({"all": [body["name"]], "value": expr(value)})
        if kind == "def":
            body.update({"hints": "abbrev", "safety": "safe"})
        row({kind: body})
    return "".join(r + "\n" for r in rows)


def bind_pairs(rows=(1, 2, 3)):
    """generate.py's rocq/bind.txt pairs of the rows: (theorem, statement, module) of b.Runs, then
    of the entry's Runs."""
    out = []
    for i in rows:
        m, f, const, _, _ = ROWS[i - 1]
        b, s = f"{f}.codegen.bridge", const.split(".")[-1]
        out += [(f"{b}.runs", f"{b}.Runs", "BridgeCertify." + m.replace(".", "_")),
                (f"BridgeCertifyEntry.{s}_runs", f"BridgeCertifyEntry.{s}_Runs", "BridgeCertifyEntries")]
    return out


def statement_decls(i, bridge=None):
    """The statements of row i: b.Runs (∀ p : Prop, p → p) and the entry's Runs, a def at b.Runs of
    row `bridge` (default i)."""
    b, s = bind_pairs((i,)), bind_pairs((bridge or i,))
    return [("def", b[0][1], PROP, STATEMENT), ("def", b[1][1], PROP, ("const", s[0][1]))] + (
        [("def", s[0][1], PROP, STATEMENT)] if bridge else [])


def step_decls():
    """The statements of every row, as the compose step exports them (Rocq imports them)."""
    return [d for i in range(1, len(ROWS) + 1) for d in statement_decls(i)]


def proof_decls(i):
    """The proof exports of row i: theorem -> declarations (its closure)."""
    (bt, bs, _), (et, es, _) = bind_pairs((i,))
    b = [("def", bs, PROP, STATEMENT), ("thm", bt, ("const", bs), PROOF_TERM)]
    return {bt: b, et: b + [("def", es, PROP, ("const", bs)), ("thm", et, ("const", es), ("const", bt))]}


STUB_EXPORT = """import os, sys
directory, change, (module, sep, theorem) = sys.argv[1], sys.argv[2:-3], sys.argv[-3:]
path = os.path.join(directory, module, theorem + ".ndjson")
if sep != "--" or not os.path.exists(path):
    sys.exit(f"stub lean4export: {module} does not export {theorem}")
sys.stderr.write(f"stub lean4export: LEAN_PATH={os.environ.get('LEAN_PATH')} LEAN_SYSROOT={os.environ.get('LEAN_SYSROOT')}\\n")
sys.stdout.write(open(path, encoding="utf-8").read())
for f in change:
    open(f, "a").write("changed while lean4export ran\\n")
"""


def bind_step(root, exports=None, change=(), search=None, lake=None, cmd=()):
    """compose.sh's bind step (evidence.py bind, generate.py's text) over the real bind_statement.py
    and a stub of lean4export that prints <root>/exports/<module>/<theorem>.ndjson, the proof
    export of each pair of <root>/certify/rocq/bind.txt (written from bind_pairs()), from the
    declarations of proof_decls() updated with `exports` (theorem -> declarations), prints the
    LEAN_PATH and LEAN_SYSROOT that it runs with (to the log) and appends to the files `change`
    while it runs; the exporter's LEAN_PATH `search` (default lean_path(root)), the sysroot
    <root>/toolchain, the command prefixed with `cmd`: (exit, output)."""
    b, pairs = f"{root}/certify/compose", bind_pairs()
    write(f"{root}/certify/rocq/bind.txt", "".join(" ".join(p) + "\n" for p in pairs), 1_800_000_000 - 90)
    decls = {t: d for i in range(1, len(ROWS) + 1) for t, d in proof_decls(i).items()}
    decls.update(exports or {})
    for t, _, m in pairs:
        os.makedirs(f"{root}/exports/{m}", exist_ok=True)
        with open(f"{root}/exports/{m}/{t}.ndjson", "w", encoding="utf-8") as fh:
            fh.write(ndjson(decls[t]))
    oleans = {"BridgeCertifyEntries": f"{b}/lit/BridgeCertifyEntries.olean",
              "BridgeCertify.M_A": f"{root}/certify/lean/BridgeCertify/M_A.olean",
              "BridgeCertify.M_B": f"{root}/certify/lean/BridgeCertify/M_B.olean"}
    d = lean_dirs(root, lake)
    p = subprocess.run([sys.executable, EVIDENCE, "bind", "--name", "certify", "--log", f"{b}/log/bind-certify.log",
                        "--pairs", f"{root}/certify/rocq/bind.txt", "--step", f"{b}/out/step.ndjson", "--dir", f"{b}/out",
                        "--run", f"{b}/log/lean-BridgeCertifyEntries.log", "--lean-path", search or lean_path(root, lake),
                        "--sysroot", f"{root}/toolchain"]
                       + [x for k, v in d.items() for x in ("--root", f"{k}={v}")]
                       + [x for m, path in oleans.items() for x in ("--olean", f"{m}={path}")]
                       + ["--"] + list(cmd) + [sys.executable, "-c", STUB_EXPORT, f"{root}/exports"] + list(change),
                       capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def tree(root, extra_row=False, lake=None):
    shutil.rmtree(root, ignore_errors=True)
    t0 = 1_800_000_000
    rows = ROWS + ([("M.C", "M.C.k", "-", "lp_k()", "1")] if extra_row else [])
    write(f"{root}/entries.txt", "".join(" ".join(r) + "\n" for r in rows), t0 - 10)
    write(f"{root}/trusted/trusted-assumptions.txt", "# the compose list\n" + ALLOWED, t0 - 200)
    write(f"{root}/trusted/compiler-statement.txt", "# the compiler statement\n" + COMPILER, t0 - 200)
    for f in TC_FILES:
        write(f"{root}/tc/{f}", "", t0 - 100)
    b = f"{root}/certify/compose"
    write(f"{b}/out/step.ndjson", ndjson(step_decls()), t0 - 95)
    write(f"{b}/Aux.v", "Definition aux := 0.\n", t0 - 95)
    rocq(f"{b}/ImportStep.v", "Bridge.ImportStep", ["LeanImport.Lean"],
         'From LeanImport Require Import Lean.\n\nLean Import "out/step.ndjson" 1 5.\nLoad "Aux.v".\n', t0 - 80)
    rocq(f"{b}/EvalExpr.v", "Bridge.EvalExpr", ["Bridge.ImportStep", "compcert.lib.Coqlib"], "Definition Box := 0.\n", t0 - 79)
    lean = "import BridgeGeneralEntry\nimport BridgeCertify.M_A BridgeCertify.M_B\nimport Lean.Elab\n\nnamespace BridgeCertifyEntry\n\n"
    for i, (m, f, const, _, _) in enumerate(ROWS, 1):
        s = const.split(".")[-1]
        lean += (f"/-- The entry of `{f}`. -/\nnoncomputable def {s} : BridgeGeneralEntry.Entry :=\n"
                 f"  ⟨{f}.codegen.bridge.input, {f}.codegen.bridge.callee⟩\n\n"
                 f"def {s}_Runs : Prop := {s}.Runs\n\ntheorem {s}_runs : {s}_Runs :=\n  {f}.codegen.bridge.runsAtPoint\n\n")
    write(f"{root}/certify/entries/BridgeCertifyEntries.lean", lean, t0 - 30)
    d = lean_dirs(root, lake)
    for m, label, rel in LEAN_IMPORTS:
        write_bytes(f"{d[label]}/{rel}", module_olean(m), t0 - 25)
    write(f"{d['toolchain']}/Init/Prelude.olean.server", "its server part\n", t0 - 25)
    write(f"{d['toolchain']}/Init/Prelude.olean.private", "its private part\n", t0 - 25)
    write(f"{d['toolchain']}/Init/Prelude.ir.sig", "its IR signatures\n", t0 - 25)
    write(f"{d['toolchain']}/Init/Prelude.ir", "its IR\n", t0 - 25)
    write(f"{b}/lit/BridgeCertifyEntries.lean", lean, t0 - 20)
    rc, out = lean_step(root, lake)
    if rc != 0:
        raise RuntimeError(f"the lean step of {root} fails: {out}")
    rc, out = bind_step(root, lake=lake)
    if rc != 0:
        raise RuntimeError(f"the bind step of {root} fails: {out}")
    c4 = f"{root}/c4"
    rocq(f"{c4}/FrontendEntry.v", "Frontend.FrontendEntry", ["Bridge.EvalExpr", "compcert.common.Errors"],
         "Corollary entry_compiled : True.\nProof. exact I. Qed.\n", t0 - 40)
    for i, (m, f, const, _, word) in enumerate(ROWS, 1):
        x, rowid, tag = ids(f, const)
        rocq(f"{c4}/Compare{x}.v", f"Frontend.Compare{x}", ["Bridge.ImportStep", "compcert.lib.Coqlib"],
             f"Definition E := {i}.\n", t0 - 40)
        rocq(f"{c4}/Entry{rowid}.v", f"Frontend.Entry{rowid}",
             ["Stdlib.Strings.String", "Frontend.FrontendEntry", f"Frontend.Compare{x}", "Bridge.ImportStep"],
             entry_v(x, tag, const.replace(".", "_"), word), t0 + 1)
        write(f"{c4}/Entry{rowid}.out", '("ENTRY_CHAIN", 0)\n', t0 + 1)
        rocq(f"{c4}/Compiled{rowid}.v", f"Frontend.Compiled{rowid}",
             ["compcert.driver.Compiler", "Bridge.EvalExpr", "Frontend.FrontendEntry", f"Frontend.Compare{x}", f"Frontend.Entry{rowid}"],
             compiled_v(x, tag, rowid), t0 + 3)
        pa(c4, f"Compiled{rowid}", f"{tag}_entry_compiled", t0 + 3, ALLOWED + COMPILER)
    return t0


def compiles(root, i, close="Qed."):
    """Row i's fabricated proof of the compilation equation, compiled, with its PA_ files."""
    _, f, const, _, _ = ROWS[i - 1]
    x, rowid, tag = ids(f, const)
    c4, t = f"{root}/c4", 1_800_000_010
    rocq(f"{c4}/Compiles{rowid}.v", f"Frontend.Compiles{rowid}", ["compcert.driver.Compiler", f"Frontend.Compare{x}"],
         compiles_v(x, tag, rowid, close), t)
    pa(c4, f"Compiles{rowid}", f"{tag}_compiles", t, COMPILER)


def run(root, unset=(), extra=(), release=RELEASE, lake=True):
    env = {k: v for k, v in os.environ.items() if k not in TOOLCHAIN and k != "TRUSTED_ASSUMPTIONS"}
    env.update({k: f"{root}/tc/{v}" for k, v in TOOLCHAIN.items() if k not in unset})
    p = subprocess.run([sys.executable, release] + (["--lake", f"{root}/lake"] if lake else []) +
                       ["--entries", f"{root}/entries.txt", "--c4", f"{root}/c4",
                        "--certify", f"{root}/certify", "--trusted", f"{root}/trusted/trusted-assumptions.txt",
                        "--trusted", f"{root}/trusted/compiler-statement.txt", "--out", f"{root}/release.txt"] + list(extra),
                       capture_output=True, text=True, env=env)
    return p.returncode, p.stdout + p.stderr


def generate(root):
    return run(root, extra=["--generate", f"{root}/release"])


def apply(root):
    return run(root, extra=["--apply", f"{root}/release"])


def compile_release(root, rows=(1, 2, 3), t=1_800_000_020, axioms=ALLOWED + COMPILER):
    """What run.sh release does after --generate, fabricated: each generated Release<rowid>.v of
    `rows` with its .vo and .glob (the libraries its Require commands load), its .out and its PA_
    files."""
    d = f"{root}/release"
    for i in rows:
        _, f, const, _, _ = ROWS[i - 1]
        x, rowid, tag = ids(f, const)
        v = f"{d}/Release{rowid}.v"
        rocq(v, f"Release.Release{rowid}", ["compcert.driver.Compiler", "Bridge.ImportStep", "Bridge.EvalExpr",
                                             "Frontend.FrontendEntry", f"Frontend.Compare{x}", f"Frontend.Entry{rowid}"],
             open(v, encoding="utf-8").read(), t)
        write(f"{d}/Release{rowid}.out", "", t)
        pa(d, f"Release{rowid}", f"{tag}_release", t, axioms, "Release")


STUB = r'''#!/usr/bin/env python3
# A stub of `rocq compile` (check_release.py, the stage cases): no Rocq.
import hashlib, os, re, sys
args = sys.argv[1:]
v, opts = args[-1], " ".join(args[1:-1])
with open(os.environ["STUB_LOG"], "a", encoding="utf-8") as fh:
    fh.write(f"{v} {opts}\n")
if args[0] != "compile" or not (re.search(r"-R /\S+/build/bridge/certify/compose Bridge( |$)", opts)
                                and re.search(r"-R /\S+/build/frontend/c4 Frontend( |$)", opts) and " -R . Release " in opts):
    print(f"Error: stub: unexpected options {opts}")
    sys.exit(1)
text = open(v, encoding="utf-8").read()
if v.startswith("PA_"):
    print(re.search(r"^Check (\S+)\.$", text, re.M).group(1) + "\n     : forall tp, goal\n\nAxioms:\n" + os.environ["STUB_AXIOMS"]
          + ("evil_axiom : False\n" if os.environ.get("STUB_EVIL") and os.environ["STUB_EVIL"] in v else ""))
    sys.exit(0)
if os.environ.get("STUB_FAIL") and os.environ["STUB_FAIL"] in v:
    print(f'File "./{v}", line 3, characters 0-5:\nError: stub failure.')
    sys.exit(1)
libs = [f"{m.group(1)}.{x}" for m in re.finditer(r"^From (Frontend) Require ([^.]*)\.$", text, re.M) for x in m.group(2).split()]
libs += ["compcert.driver.Compiler", "Bridge.ImportStep", "Bridge.EvalExpr"]
with open(v[:-2] + ".glob", "w", encoding="utf-8") as fh:
    fh.write(f"DIGEST {hashlib.md5(text.encode()).hexdigest()}\nFRelease.{v[:-2]}\n"
             + "".join(f"R{10 * k}:{10 * k + len(l)} {l} <> <> lib\n" for k, l in enumerate(libs, 1)))
open(v + "o", "w").close()
'''


def stage(work, name, stub_env):
    """`run.sh release` in a scratch repository with a tree of tree() and the stub rocq: (exit, output, root)."""
    repo = f"{work}/{name}"
    shutil.rmtree(repo, ignore_errors=True)
    t0 = tree(f"{repo}/t", lake=f"{repo}/.lake/build/lib/lean")
    back = t0 - int(time.time()) + 86400  # the files that run.sh writes are newer than the tree
    for d, _, files in os.walk(f"{repo}/t"):
        for f in files:
            m = os.stat(os.path.join(d, f)).st_mtime - back
            os.utime(os.path.join(d, f), (m, m))
    top = os.path.join(HERE, "..", "..", "..", "..")
    for f, to in [("audit/bridge/certify/run.sh", None), ("audit/bridge/certify/release.py", None),
                  ("audit/bridge/certify/evidence.py", None), ("audit/bridge/certify/olean.py", None),
                  ("audit/bridge/scripts/check_assumptions.py", None), ("t/entries.txt", "audit/bridge/certify/entries.txt"),
                  ("t/trusted/trusted-assumptions.txt", "audit/bridge/compose/trusted-assumptions.txt"),
                  ("t/trusted/compiler-statement.txt", "audit/bridge/frontend/compiler-statement.txt")]:
        os.makedirs(os.path.dirname(f"{repo}/{to or f}"), exist_ok=True)
        shutil.copy2(f"{repo}/{f}" if to else os.path.join(top, f), f"{repo}/{to or f}")
    os.makedirs(f"{repo}/build/frontend")
    os.makedirs(f"{repo}/build/bridge")
    os.rename(f"{repo}/t/c4", f"{repo}/build/frontend/c4")
    os.rename(f"{repo}/t/certify", f"{repo}/build/bridge/certify")
    write(f"{repo}/stub/rocq", STUB, t0)
    os.chmod(f"{repo}/stub/rocq", 0o755)
    env = {k: v for k, v in os.environ.items() if k not in TOOLCHAIN and k not in ("TRUSTED_ASSUMPTIONS", "RELEASE_TRUSTED")}
    env.update({k: f"{repo}/t/tc/{v}" for k, v in TOOLCHAIN.items()})
    env.update({"PATH": f"{repo}/stub:" + env.get("PATH", ""), "STUB_LOG": f"{repo}/stub.log", "STUB_AXIOMS": ALLOWED + COMPILER})
    env.update(stub_env)
    p = subprocess.run(["sh", f"{repo}/audit/bridge/certify/run.sh", "release"], capture_output=True, text=True, env=env, cwd=work)
    calls = open(f"{repo}/stub.log", encoding="utf-8").read().splitlines() if os.path.exists(f"{repo}/stub.log") else []
    names = sorted(c.split()[0] for c in calls)
    want = sorted([f"Release{e}.v" for _, f, c, _, _ in ROWS for e in [ids(f, c)[1]]] +
                  [f"PA_Release{ids(f, c)[1]}_{ids(f, c)[2]}_release.v" for _, f, c, _, _ in ROWS
                   if not (stub_env.get("STUB_FAIL") and stub_env["STUB_FAIL"] in ids(f, c)[1])])
    return p.returncode, p.stdout + p.stderr + (f"stub calls: {len(calls)}, the files and PA_ files of the generated rows\n"
                                                if names == want else f"stub calls: {names}\n"), repo


def generated_problems(root, want):
    """The problems of the files that --generate wrote in root/release, for the rows `want`."""
    d, problems = f"{root}/release", []
    names = {f"Release{ids(ROWS[i - 1][1], ROWS[i - 1][2])[1]}.v" for i in want}
    got = set(os.listdir(d)) - {"rows.txt"}
    if got != names:
        problems.append(f"files {sorted(got)}, not {sorted(names)}")
    rows_txt = open(f"{d}/rows.txt", encoding="utf-8").read()
    want_rows = "".join(f"Release{ids(ROWS[i - 1][1], ROWS[i - 1][2])[1]} {ids(ROWS[i - 1][1], ROWS[i - 1][2])[2]}_release\n"
                        for i in want)
    if rows_txt != want_rows:
        problems.append(f"rows.txt is {rows_txt!r}")
    for i in want:
        _, f, const, _, word = ROWS[i - 1]
        x, rowid, tag = ids(f, const)
        path = f"{d}/Release{rowid}.v"
        if not os.path.exists(path):
            continue
        text = re.sub(r"\(\*.*?\*\)", " ", open(path, encoding="utf-8").read(), flags=re.S)
        c, e, at = f"Compare{x}", f"Entry{rowid}", f"Terminates Events.E0 (Integers.Int.repr {word})"
        m = re.search(r"^Theorem (\S+) (.*?) :\n(.*?)\.\nProof\.(.*?)\nQed\.\n", text, re.M | re.S)
        if not m:
            problems.append(f"{path}: no theorem")
            continue
        hyps = re.findall(r"\((\w+) : ([^()]*(?:\([^()]*(?:\([^()]*\)[^()]*)*\)[^()]*)*)\)", m.group(2))
        want_hyps = [("tp", "Asm.program"),
                     ("runs", f"Bridge.EvalExpr.Box Bridge.ImportStep.{const.replace('.', '_')}_Runs"),
                     ("compiles", f"Compiler.transf_clight_program {c}.E = OK tp")]
        if m.group(1) != f"{tag}_release" or hyps != want_hyps or " ".join(m.group(2).split()) != " ".join(
                f"({n} : {t})" for n, t in want_hyps):
            problems.append(f"{path}: theorem {m.group(1)} with hypotheses {hyps}")
        concl = " ".join(m.group(3).split())
        if concl != (f"program_behaves (Asm.semantics tp) ({at}) /\\ (forall beh, program_behaves "
                     f"(Asm.semantics tp) beh -> beh = {at})"):
            problems.append(f"{path}: conclusion {concl}")
        app = re.search(r"exact \(FrontendEntry\.entry_compiled (.*?)\)\.\s*$", m.group(4), re.S)
        lemmas = [f"{e}.{tag}_{p}" for p in ("entry_check", "chain", "tags", "rn", "noext")]
        if not app or app.group(1).split() != ([f"{e}.entry", f"{c}.E_all", f"{c}.E_rn", f"{c}.E", f"{c}.rn_pairs",
                                                 f"{c}.rn_pairs", "tp", "runs"] + lemmas + ["compiles"]):
            problems.append(f"{path}: the proof does not apply entry_compiled at exactly the five lemmas")
        if [ln.strip() for ln in m.group(4).strip().splitlines()][0] != f"rewrite <- {e}.{tag}_word.":
            problems.append(f"{path}: the proof does not start with the word rewrite")
        etext = open(f"{root}/c4/{e}.v", encoding="utf-8").read()
        for lm in lemmas:
            if not re.search(r"^Lemma " + re.escape(lm.split(".")[1]) + r" :.*?\bQed\.", etext, re.M | re.S):
                problems.append(f"{path}: {lm} is not a Qed lemma of {e}.v")
    return problems


def row_file(root, i, kind):
    _, f, const, _, _ = ROWS[i - 1]
    x, rowid, tag = ids(f, const)
    return f"{root}/c4/{kind}{rowid if kind != 'Compare' else x}", tag


def line_of(path, needle):
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            if needle in line:
                return n
    raise AssertionError(needle)


def sub(path, a, b):
    st = os.stat(path)
    text = open(path, encoding="utf-8").read()
    assert a in text, (path, a)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text.replace(a, b, 1))
    os.utime(path, (st.st_atime, st.st_mtime))


def error_in(root, i, lemma_suffix):
    base, tag = row_file(root, i, "Entry")
    n = line_of(base + ".v", f"Lemma {tag}_{lemma_suffix} ") + 1
    os.remove(base + ".vo")
    write(base + ".out", f'File "./{os.path.basename(base)}.v", line {n}, characters 6-17:\nError: Tactic failure.\n',
          os.stat(base + ".v").st_mtime + 1)


COLUMNS = re.compile(r"^release row .*?: (?P<status>.*?); runs: (?P<runs>.*?); Rocq checks: (?P<checks>.*?); "
                     r"conditional theorem: (?P<cond>.*?); compilation equation: (?P<eq>.*?); application: (?P<app>.*?); "
                     r"assembly theorem: (?P<asm>.*)$")
PROOF = r"discharged by ([A-Za-z0-9_]+)\.([A-Za-z0-9_']+)"


def qed_theorem(root, file, name):
    path = f"{root}/c4/{file}.v"
    if not os.path.exists(path):
        return False
    m = re.search(r"^Theorem " + re.escape(name) + r"\b.*?\b(Qed|Admitted|Defined)\.", open(path, encoding="utf-8").read(), re.M | re.S)
    return bool(m) and m.group(1) == "Qed"


def label_problems(out, root):
    """The premise labels of the row lines of `out` that the release record must not print."""
    problems = []
    for line in out.splitlines():
        if not line.startswith("release row "):
            continue
        c = COLUMNS.match(line)
        if not c:
            problems.append(f"no premise columns: {line[:100]}")
            continue
        named = {}
        for col in ("runs", "eq"):
            text = c.group(col)
            for m in re.finditer(r"\bdischarged\b", text):
                p = re.match(PROOF, text[m.start():])
                if not p:
                    problems.append(f"{col} column says discharged without a proof name: {text[:120]}")
                elif not qed_theorem(root, p.group(1), p.group(2)):
                    problems.append(f"{col} column names {p.group(1)}.{p.group(2)}, not a Qed theorem of the tree")
                else:
                    named[col] = p.group(0)
        if not re.match(r"(Lean proof checked and bound to the Rocq premise; the premise itself remains a hypothesis of the "
                        r"Rocq theorem \(|.*; Rocq run premise (not bound\b|discharged by ))", c.group("runs")):
            problems.append(f"runs column says neither that the premise remains a hypothesis, nor not bound, nor discharged by a "
                            f"proof: {c.group('runs')[:120]}")
        if not re.match(r"(open\b|discharged by )", c.group("eq")):
            problems.append(f"compilation equation column is neither open nor discharged by a proof: {c.group('eq')[:120]}")
        for col in ("status", "checks", "cond", "app"):
            if re.search(r"\bdischarged\b", c.group(col)):
                problems.append(f"{col} column says discharged: {c.group(col)[:120]}")
        asm = c.group("asm")
        if "every premise discharged" in asm and not ({"runs", "eq"} <= set(named)
                                                     and all(named[k][len("discharged by "):] in asm for k in named)):
            problems.append(f"assembly theorem says every premise discharged with an open premise: {line[:100]}")
        if re.search(r"\bdischarged\b", asm.replace("every premise discharged", "")):
            problems.append(f"assembly column says discharged otherwise: {asm[:120]}")
    return problems


NAMES = r"""import os, sys, tempfile
sys.path.insert(0, sys.argv[1])
import olean as ol
bad, n = [], [0]
def want(what, got, value):
    n[0] += 1
    if got != value:
        bad.append(f"{what}: {got!r}, want {value!r}")
def refused(what, f, *a):
    n[0] += 1
    try:
        f(*a)
        bad.append(f"{what}: not refused")
    except ol.OleanError:
        pass
want("decode A.B%2eC", ol.decode("A.B%2eC"), ["A", "B.C"])
want("encode [A, B.C]", ol.encode(["A", "B.C"]), "A.B%2eC")
want("encode [x y, z%, é]", ol.encode(["x y", "z%", "é"]), "x%20y.z%25.%c3%a9")
want("round trip", ol.decode(ol.encode(["x y", "z%", "é", "a.b"])), ["x y", "z%", "é", "a.b"])
want("modToFilePath A.«B.C»", ol.path_of("/s", "A.B%2eC"), "/s/A/B.C.olean")
want("name of A/B.C.olean", ol.name_of_path("A/B.C.olean"), "A.B%2eC")
want("name of A/B C.olean", ol.name_of_path("A/B C.olean"), "A.B%20C")
want("literal A.«B.C»", ol.lit("A.B%2eC"), "A.«B.C»")
want("literal BridgeCertify.M_A", ol.lit("BridgeCertify.M_A"), "BridgeCertify.M_A")
want("parse A.«B.C»", ol.parse_ident("A.«B.C»"), ["A", "B.C"])
want("split A.«B C» D", ol.split_imports("A.«B C»  D\t«x y».z"), ["A.«B C»", "D", "«x y».z"])
want("split A.«B", ol.split_imports("A.«B C"), ["A.«B C"])
want("supported A.B%2eC", ol.check_name("A.B%2eC"), None)
for t in ("A.%41", "A..B", "A.%2E", "A b", "A.%2", "A.%ff", ""):
    refused(f"decode {t!r}", ol.decode, t)
for t in ("A.%2e%2e", "A.%2e", "A.a/b", "A.a%00"):
    n[0] += 1
    if ol.check_name(t) is None:
        bad.append(f"{t} supported")
    refused(f"resolve {t}", ol.resolve, ["/nonexistent"], t)
with tempfile.TemporaryDirectory() as d:
    for rel in ("A/B.C.olean", "A/B/C.olean"):
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w").close()
    want("resolve A.«B.C»", ol.resolve([d], "A.B%2eC"), os.path.join(d, "A", "B.C.olean"))
    want("resolve A.B.C", ol.resolve([d], "A.B.C"), os.path.join(d, "A", "B", "C.olean"))
print(f"names: {'ok' if not bad else 'FAILED'}, {n[0]} checks" + "".join(f"; {b}" for b in bad))
sys.exit(1 if bad else 0)
"""


def main():
    work = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "build/bridge/certify/tests/release")
    failed, passed, outputs = 0, 0, []

    def check(name, rc, out, want_rc, needles, root=None):
        nonlocal failed, passed
        outputs.append((name, out, root))
        miss = [n for n in needles if not re.search(n, out, re.M)]
        if rc == want_rc and not miss:
            passed += 1
            m = re.search(needles[0], out, re.M).group(0)
            print(f"PASS {name} (exit {rc}): " + (m if len(m) <= 420 else m[:160] + " ... " + m[-240:]))
        else:
            failed += 1
            print(f"FAIL {name}: exit {rc} (want {want_rc}), missing {miss}\n{out}")

    def case(name, extra_row=False):
        r = f"{work}/{name}"
        return r, tree(r, extra_row)

    E1, E2, E3 = (ids(f, c)[1] for _, f, c, _, _ in ROWS)
    T1, T2, T3 = (ids(f, c)[2] for _, f, c, _, _ in ROWS)
    RUNS_OK = (r"Lean proof checked and bound to the Rocq premise; the premise itself remains a hypothesis of the Rocq "
               r"theorem \(Lean run theorem checked: BridgeCertifyEntry\.Certify1_f_runs \(.*BridgeCertifyEntries\.lean:13\), "
               r"in the logged command \(evidence\.py run\) whose \.olean \(artifact manifest: \.olean, no IR; sha256 "
               r"([0-9a-f]{16})\) and 6 imports of the closure \(2 certify, 1 lake, 1 lit, 2 toolchain\), each with its artifact "
               r"manifest, are those files now, each the resolution of its module over the 5 "
               r"entries of the logged search path now and together the transitive import closure of the \.olean's header "
               r"imports, #print axioms \[propext, Classical\.choice, "
               r"Quot\.sound\]; bound in the logged command \(evidence\.py bind, .*/certify/compose/log/bind-certify\.log; "
               r"bind_statement\.py --list\): the type of BridgeCertifyEntry\.Certify1_f_runs is BridgeCertifyEntry\."
               r"Certify1_f_Runs, whose closure \(2 constants, digest [0-9a-f]{16}\) is identical in the proof export of "
               r"BridgeCertifyEntry\.Certify1_f_runs alone \(sha256 [0-9a-f]{16}, 27 lines\) and in "
               r".*/certify/compose/out/step\.ndjson \(sha256 [0-9a-f]{16}\), which Bridge\.ImportStep imports as "
               r"BridgeCertifyEntry_Certify1_f_Runs\.  The exporter loaded BridgeCertifyEntries from the file "
               r"BridgeCertifyEntries\.olean \(artifact manifest sha256 \1\) that the Lean run wrote, and each of the 6 modules of its "
               r"transitive import closure from the file that the Lean run loaded and hashed: recomputed now over the "
               r"exporter's recorded search path \(Lean's resolution rule, the \.olean header imports\), the same path and "
               r"the same artifact manifest sha256 as the Lean run's evidence\); ")
    BOUND3 = (r"Lean run theorem checked: 3 of 3: #1 #2 #3; Lean proof bound to the Rocq premise \(the premise itself a "
              r"hypothesis of the Rocq theorem\): 3 of 3: #1 #2 #3; ")
    r, t0 = case("ok"); rc, out = run(r)
    check("ok", rc, out, 0, [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: "
                             + RUNS_OK +
                             r"Rocq checks: entry_check, chain, tags, rn, noext kernel-checked \(.*: entry_check :7, chain :10, "
                             r"tags :27, rn :30, noext :33; .*EntryCertify1_fWrap_M_A_f\.vo not older than its 4 inputs\); "
                             r"conditional theorem: CompiledCertify1_fWrap_M_A_f\.certify1_fWrap_M_A_f_entry_compiled "
                             r"\(FrontendEntry\.entry_compiled at the five Rocq checks\) checked: its \.vo not older than its 5 "
                             r"inputs; 3 assumptions recomputed from .*PA_CompiledCertify1_fWrap_M_A_f_certify1_fWrap_M_A_f_"
                             r"entry_compiled\.log, 0 outside the current allow-list \(0 import flags under a module alias\); "
                             r"compilation equation: open \(no Qed theorem proves Compiler\.transf_clight_program "
                             r"CompareCertify1_fWrap\.E = OK tp for the row's artifact: [^;]*\); application: not run \(no "
                             r"--apply: run\.sh release generates and compiles it\); assembly theorem: conditional: "
                             r"open premises: Box Runs, the compilation equation$",
                             r"^release row 2 Certify2_g \(M\.B M\.B\.g', 7\): conditional theorem checked;",
                             r"^# release \(.*, allow-list .*trusted-assumptions\.txt \+ .*compiler-statement\.txt\): 3 certify rows; "
                             r"assembly theorem with every premise discharged: 0 of 3 \(Box Runs: a hypothesis of the Rocq "
                             r"theorem at every row\); conditional theorem <tag>_entry_compiled checked: 3 of 3: #1 #2 #3 \([^)]*\); "
                             r"release application <tag>_release checked: not run \(no --apply\); "
                             + BOUND3 + r"five Rocq checks kernel-checked: 3 of 3: #1 #2 #3; compilation equation discharged: "
                             r"0 of 3; rows with the conditional theorem, the Lean run theorem bound to its premise and the five "
                             r"checks: 3 of 3; without them: none; not reached: none$"], r)
    if open(f"{r}/release.txt").read() != out:
        failed += 1; print("FAIL ok: --out is not the output")
    r, t0 = case("tags"); error_in(r, 2, "tags"); rc, out = run(r)
    check("tags", rc, out, 1, [r"release row 2 .*: first failing premise: tags \(EntryCertify2_gWrap_M_B_g_\.v:28, in "
                               r"certify2_gWrap_M_B_g__tags: Tactic failure\.\); closed before it \(in that run, no \.vo\): "
                               r"entry_check, chain; not checked: rn, noext; runs: .*; Rocq checks: not kernel-checked \(no \.vo\); "
                               r"conditional theorem: not checked;",
                               r"conditional theorem <tag>_entry_compiled checked: 2 of 3: #1 #3 .* without them: #2; not reached: none$"], r)
    r, t0 = case("word"); error_in(r, 2, "word"); rc, out = run(r)
    check("word", rc, out, 1, [r"release row 2 .*: no premise fails, no \.vo: .* fails in certify2_gWrap_M_B_g__word, not a premise",
                               r"not checked: none"], r)
    r, t0 = case("unreached", True); os.remove(row_file(r, 3, "Entry")[0] + ".v"); rc, out = run(r)
    check("unreached", rc, out, 1, [r"release row 3 Certify3_h .*: not reached: no .*EntryCertify3_hWrap_M_B_h\.v",
                                    r"release row 4 - .*: not reached: the table names no Lean Entry constant",
                                    r"checked: 2 of 4: #1 #2 .* without them: none; not reached: #3 #4$"], r)
    r, t0 = case("stale"); b = row_file(r, 1, "Entry")[0]
    for e in (".vo", ".out"):
        os.utime(b + e, (t0 - 1, t0 - 1))
    rc, out = run(r)
    check("stale", rc, out, 1, [r"release row 1 .*: no premise checked \(EntryCertify1_fWrap_M_A_f\.v not compiled"], r)
    r, t0 = case("runs"); lean_step(r, rows=(2, 3)); rc, out = run(r)
    check("runs", rc, out, 1, [r"release row 1 .*: Lean run theorem not checked; runs: Lean run theorem not checked: "
                               r"BridgeCertifyEntry\.Certify1_f_runs .*: .* has no evidence of its axioms \(not a theorem of the "
                               r"logged command\); Rocq run premise not bound \(the Lean run theorem is not checked\)",
                               r"Lean run theorem checked: 2 of 3: #2 #3; Lean proof bound to the Rocq premise \(.*\): 2 of 3: #2 #3; .* without "
                               r"them: #1;"], r)
    r, t0 = case("stale-summary"); b = row_file(r, 2, "Compiled")
    log = f"{r}/c4/PA_Compiled{E2}_{T2}_entry_compiled.log"
    sub(log, "Axioms:\n", "Axioms:\nevil_axiom : False\n"); rc, out = run(r)
    summary = open(f"{r}/c4/assumptions-Compiled{E2}_{T2}_entry_compiled.txt").read()
    check("stale-summary", rc, out + ("" if " 0 not in " in summary else "SUMMARY NOT STALE"), 1,
          [r"release row 2 .*: conditional theorem not checked; .*conditional theorem: CompiledCertify2_gWrap_M_B_g_\."
           r"certify2_gWrap_M_B_g__entry_compiled \(.*\) not checked: .*PA_CompiledCertify2_gWrap_M_B_g__certify2_gWrap_M_B_g__"
           r"entry_compiled\.log rechecked: 1 of its 4 assumptions outside the current allow-list: evil_axiom;",
           r"conditional theorem <tag>_entry_compiled checked: 2 of 3: #1 #3 "], r)
    r, t0 = case("allow-list"); sub(f"{r}/trusted/compiler-statement.txt", COMPILER, ""); rc, out = run(r)
    check("allow-list", rc, out, 1, [r"release row 1 .*: conditional theorem not checked; .* rechecked: 1 of its 3 assumptions "
                                     r"outside the current allow-list: cc_oracle;",
                                     r"conditional theorem <tag>_entry_compiled checked: 0 of 3 \(.* without them: #1 #2 #3;"], r)
    r, t0 = case("import"); b = row_file(r, 2, "Compare")[0]; os.utime(b + ".vo", (t0 + 50, t0 + 50)); rc, out = run(r)
    check("import", rc, out, 1, [r"release row 2 .*: no premise checked \(stale inputs: .*EntryCertify2_gWrap_M_B_g_\.vo is older "
                                 r"than its input .*CompareCertify2_gWrap\.vo",
                                 r"five Rocq checks kernel-checked: 2 of 3: #1 #3; "], r)
    r, t0 = case("step"); os.utime(f"{r}/certify/compose/out/step.ndjson", (t0 + 50, t0 + 50)); rc, out = run(r)
    check("step", rc, out, 1, [r"release row 1 .*: no premise checked \(stale inputs: .*ImportStep\.vo is older than its input "
                               r".*certify/compose/out/step\.ndjson",
                               r"five Rocq checks kernel-checked: 0 of 3; .*without them: #1 #2 #3;"], r)
    r, t0 = case("source"); sub(row_file(r, 3, "Compare")[0] + ".v", "Definition E := 3.", "Definition E := 4."); rc, out = run(r)
    check("source", rc, out, 1, [r"release row 3 .*: no premise checked \(stale inputs: .*CompareCertify3_hWrap\.glob: its DIGEST is "
                                 r"not the MD5 of .*CompareCertify3_hWrap\.v",
                                 r"five Rocq checks kernel-checked: 2 of 3: #1 #2; "], r)
    r, t0 = case("raw-log"); os.remove(f"{r}/c4/PA_Compiled{E3}_{T3}_entry_compiled.log"); rc, out = run(r)
    check("raw-log", rc, out, 1, [r"release row 3 .*: conditional theorem not checked; .*conditional theorem: .* not checked: no raw "
                                  r"Print Assumptions log .*PA_CompiledCertify3_hWrap_M_B_h_certify3_hWrap_M_B_h_entry_compiled\.log;",
                                  r"conditional theorem <tag>_entry_compiled checked: 2 of 3: #1 #2 "], r)
    r, t0 = case("glob"); os.remove(row_file(r, 1, "Entry")[0] + ".glob"); rc, out = run(r)
    check("glob", rc, out, 1, [r"release row 1 .*: no premise checked \(stale inputs: .*EntryCertify1_fWrap_M_A_f\.glob \(the "
                               r"libraries its Require commands loaded\) is missing"], r)
    r, t0 = case("unresolved"); rc, out = run(r, unset=("COMPCERT_TREE",))
    check("unresolved", rc, out, 1, [r"release row 1 .*: no premise checked \(stale inputs: .*: its library compcert\.\S+ does not "
                                     r"resolve \(COMPCERT_TREE unset\)",
                                     r"five Rocq checks kernel-checked: 0 of 3; "], r)
    r, t0 = case("lean-import"); write_bytes(f"{r}/certify/lean/BridgeCertify/M_B.olean", module_olean("BridgeCertify.M_B", "M_B rebuilt\n"), t0 - 25)
    rc, out = run(r)
    check("lean-import", rc, out, 1, [r"release row 1 .*: Lean run theorem not checked; runs: Lean run theorem not checked: .*"
                                      r"stale evidence: 1 of the 6 imports differ: .*/certify/lean/BridgeCertify/M_B\.olean \(the "
                                      r"import BridgeCertify\.M_B\) is not the file that the logged command loaded \(the sha256 "
                                      r"of its artifact manifest: \.olean, no IR\);",
                                      r"Lean run theorem checked: 0 of 3; "], r)
    # Entry source < old clean log < rebuilt import < rebuilt entry .olean, each
    # newer than the one before; an mtime check alone takes it for fresh.
    r, t0 = case("order"); lit = f"{r}/certify/compose/lit"
    os.utime(f"{lit}/BridgeCertifyEntries.lean", (t0 - 20, t0 - 20))
    os.utime(f"{r}/certify/compose/log/lean-BridgeCertifyEntries.log", (t0 - 19, t0 - 19))
    write_bytes(f"{r}/certify/lean/BridgeCertify/M_B.olean", module_olean("BridgeCertify.M_B", "M_B rebuilt\n"), t0 - 18)
    write_bytes(f"{lit}/BridgeCertifyEntries.olean", module_olean("BridgeCertifyEntries", "rebuilt\n"), t0 - 17); rc, out = run(r)
    check("order", rc, out, 1, [r"release row 1 .*: Lean run theorem not checked; runs: Lean run theorem not checked: .*: stale "
                                r"evidence: .*/lit/BridgeCertifyEntries\.olean is not the \.olean that the logged command wrote "
                                r"\(the sha256 of its artifact manifest: \.olean, no IR\); 1 of the 6 imports differ: "
                                r".*BridgeCertify/M_B\.olean \(the import BridgeCertify\.M_B\)",
                                r"Lean run theorem checked: 0 of 3; .*: 0 of 3; without them: #1 #2 #3;"], r)
    r, t0 = case("no-evidence"); log = f"{r}/certify/compose/log/lean-BridgeCertifyEntries.log"
    text = open(log, encoding="utf-8").read()
    write(log, text[:text.index("evidence begin")], t0 - 19); rc, out = run(r)
    check("no-evidence", rc, out, 1, [r"release row 2 .*: Lean run theorem not checked; .*: stale evidence: .*lean-BridgeCertify"
                                      r"Entries\.log has no evidence block \(a log of an older lean step",
                                      r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("edited"); sub(f"{r}/certify/compose/log/lean-BridgeCertifyEntries.log", "TIME_1.00_s", "TIME_2.00_s"); rc, out = run(r)
    check("edited", rc, out, 1, [r"release row 3 .*: stale evidence: .*: the Lean output is not the one that its evidence block "
                                 r"hashed \(edited after the command\)",
                                 r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("olean-rebuilt")
    write_bytes(f"{r}/certify/compose/lit/BridgeCertifyEntries.olean", module_olean("BridgeCertifyEntries", "rebuilt alone\n"), t0)
    rc, out = run(r)
    check("olean-rebuilt", rc, out, 1, [r"release row 1 .*: stale evidence: .*/lit/BridgeCertifyEntries\.olean is not the \.olean "
                                        r"that the logged command wrote \(the sha256 of its artifact manifest: \.olean, no IR\); Rocq "
                                        r"run premise not bound \(the Lean run theorem is not checked\)",
                                        r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("toolchain-part"); write(f"{r}/toolchain/lib/lean/Init/Prelude.olean.private", "another private part\n", t0 - 25)
    rc, out = run(r)
    check("toolchain-part", rc, out, 1, [r"release row 1 .*: stale evidence: 1 of the 6 imports differ: .*/toolchain/lib/lean/Init/Prelude"
                                         r"\.olean \(the import Init\.Prelude\) is not the file",
                                         r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("touch")
    for d, _, files in os.walk(r):
        for f in files:
            if f.endswith((".olean", ".lean", ".log", ".server", ".private", ".ir", ".sig")):
                os.utime(os.path.join(d, f), (t0 + 500, t0 + 500))
    rc, out = run(r)
    check("touch", rc, out, 0, [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: "
                                + RUNS_OK,
                                BOUND3], r)
    r, t0 = case("rebuilt"); write_bytes(f"{r}/certify/lean/BridgeCertify/M_B.olean", module_olean("BridgeCertify.M_B", "M_B rebuilt\n"), t0 - 18)
    rc0, out0 = lean_step(r, olean="the .olean of BridgeCertifyEntries, rebuilt\n"); rc1, out1 = bind_step(r); rc, out = run(r)
    check("rebuilt", rc if rc0 == rc1 == 0 else rc0 + rc1 + 100, out + out0 + out1, 0,
          [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: " + RUNS_OK,
           BOUND3], r)
    # the producer: evidence.py run refuses, the log keeps no block and the record counts no row.
    r, t0 = case("producer-axioms")
    rc, out = lean_step(r, out=lean_output(r).replace("Certify3_h_runs' depends on axioms: [propext,",
                                                      "Certify3_h_runs' depends on axioms: [sorryAx, propext,"))
    rc2, out2 = run(r)
    check("producer-axioms", rc + 10 * rc2, out + out2, 11,
          [r"^lean BridgeCertifyEntries: FAILED: unexpected axioms of BridgeCertifyEntry\.Certify3_h_runs: sorryAx$",
           r"^lean BridgeCertifyEntries: ok, TIME_1\.00_s_MAXRSS_1000_KB$",
           r"stale evidence: .* has no evidence block", r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("producer-root"); write(f"{r}/elsewhere/Evil.olean", "another root\n", t0 - 25)
    rc, out = lean_step(r, out=lean_output(r) + f"lean import Evil {r}/elsewhere/Evil.olean\n")
    check("producer-root", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: the import Evil \(.*/elsewhere/Evil\.olean\) lies "
                                        r"under no root$"], r)
    r, t0 = case("producer-changed"); rc, out = lean_step(r, change=(f"{r}/certify/lean/BridgeCertify/M_A.olean",))
    check("producer-changed", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: .*/certify/lean/BridgeCertify/M_A\.olean \(of the "
                                           r"import BridgeCertify\.M_A\) changed after the start of the command$"], r)
    r, t0 = case("producer-olean"); rc, out = lean_step(r, olean="-")
    check("producer-olean", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: .*/lit/BridgeCertifyEntries\.olean was not written "
                                         r"by this command \(changed before its start\)$"], r)
    r, t0 = case("producer-closure")
    rc, out = lean_step(r, out=lean_output(r, imports=[i for i in LEAN_IMPORTS if i[0] != "BridgeCertify.M_B"]))
    check("producer-closure", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: the direct imports BridgeCertify\.M_B of "
                                           r".*BridgeCertifyEntries\.lean are not in the logged closure; 1 of the 6 modules of "
                                           r"the transitive import closure of .*/lit/BridgeCertifyEntries\.olean \(the import "
                                           r"lists of its \.olean headers, read recursively\) are not logged: BridgeCertify\.M_B$"], r)
    # A module that only a module of the closure imports (LeanCodegen.EndToEnd.Entry,
    # which the source does not import) missing from the printed closure: a direct-import check
    # alone passes it; the transitive closure of the .olean headers does not.
    r, t0 = case("producer-transitive")
    rc, out = lean_step(r, out=lean_output(r, imports=[i for i in LEAN_IMPORTS if i[0] != "LeanCodegen.EndToEnd.Entry"]))
    check("producer-transitive", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: 1 of the 6 modules of the transitive import "
                                              r"closure of .*/lit/BridgeCertifyEntries\.olean \(the import lists of its \.olean "
                                              r"headers, read recursively\) are not logged: LeanCodegen\.EndToEnd\.Entry$"], r)
    r, t0 = case("transitive")  # the same log forged: the import line and its evidence line removed, the hashes resealed
    d = lean_dirs(r)
    entry = [x for x in open(f"{r}/certify/compose/log/lean-BridgeCertifyEntries.log", encoding="utf-8")
             if x.startswith("evidence import LeanCodegen.EndToEnd.Entry ")][0]
    reseal(r, [(f"lean import LeanCodegen.EndToEnd.Entry {d['lake']}/LeanCodegen/EndToEnd/Entry.olean\n", "")],
           [(entry, ""), ("evidence end 6 imports", "evidence end 5 imports")])
    rc, out = run(r)
    check("transitive", rc, out, 1, [r"release row 1 .*: Lean run theorem not checked; runs: Lean run theorem not checked: .*: "
                                     r"stale evidence: 1 of the 6 modules of the transitive import closure of "
                                     r".*/lit/BridgeCertifyEntries\.olean \(the import lists of its \.olean headers, read "
                                     r"recursively\) are not in the evidence block: LeanCodegen\.EndToEnd\.Entry",
                                     r"Lean run theorem checked: 0 of 3; "], r)
    # A logged import file that is not its module's resolution over the logged
    # search path (lit/BridgeCertify/M_A.olean, a same-named file that certify, earlier, shadows).
    r, t0 = case("producer-shadow"); d = lean_dirs(r)
    write_bytes(f"{d['lit']}/BridgeCertify/M_A.olean", module_olean("BridgeCertify.M_A", "another M_A\n"), t0 - 25)
    imports = [(m, "lit", rel) if m == "BridgeCertify.M_A" else (m, label, rel) for m, label, rel in LEAN_IMPORTS]
    rc, out = lean_step(r, out=lean_output(r, imports=imports))
    check("producer-shadow", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: the logged file .*/lit/BridgeCertify/M_A\.olean "
                                          r"of the import BridgeCertify\.M_A is not its resolution over the logged search path "
                                          r"\(.*/certify/lean/BridgeCertify/M_A\.olean\); 1 logged imports are not the files of "
                                          r"the closure: BridgeCertify\.M_A \(.*/lit/BridgeCertify/M_A\.olean; the closure: "
                                          r".*/certify/lean/BridgeCertify/M_A\.olean\)$"], r)
    r, t0 = case("producer-search"); rc, out = lean_step(r, out=lean_output(r, search=[]))
    check("producer-search", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: the log prints no `lean search` line \(the "
                                          r"source's #eval prints no search path\)$"], r)
    # a same-named .olean placed after the run in an earlier search path entry (lake precedes
    # certify): Lean would load it, so the hashed file is no longer what the module resolves to.
    r, t0 = case("shadow"); d = lean_dirs(r)
    write_bytes(f"{d['lake']}/BridgeCertify/M_A.olean", module_olean("BridgeCertify.M_A", "a shadow of M_A\n"), t0 - 25)
    write_bytes(f"{d['lake']}/BridgeCertify/M_B.olean", module_olean("BridgeCertify.M_B"), t0 - 25)  # M_B's bytes, copied
    rc, out = run(r)
    check("shadow", rc, out, 1, [r"release row 1 .*: Lean run theorem not checked; runs: Lean run theorem not checked: .*: "
                                 r"stale evidence: 2 of the 6 imports do not resolve to their hashed file over the recorded "
                                 r"search path now \(a shadowed module\): BridgeCertify\.M_A resolves to "
                                 r".*/lake/BridgeCertify/M_A\.olean, not to its hashed file .*/certify/lean/BridgeCertify/"
                                 r"M_A\.olean; BridgeCertify\.M_B resolves to .*/lake/BridgeCertify/M_B\.olean",
                                 r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("v1-log"); reseal(r, [], [("evidence begin v3", "evidence begin v1")]); rc, out = run(r)
    check("v1-log", rc, out, 1, [r"release row 1 .*: stale evidence: .*lean-BridgeCertifyEntries\.log: its evidence block is "
                                 r"not `evidence begin v3` \.\.\. `evidence end` at the end of the log \(a log of the "
                                 r"producer's format v1\)",
                                 r"Lean run theorem checked: 0 of 3; "], r)
    # The artifact manifest, every file that importModules reads.
    r, t0 = case("v2-log"); reseal(r, [], [("evidence begin v3", "evidence begin v2")]); rc, out = run(r)
    check("v2-log", rc, out, 1, [r"release row 1 .*: stale evidence: .*lean-BridgeCertifyEntries\.log: its evidence block is "
                                 r"not `evidence begin v3` \.\.\. `evidence end` at the end of the log \(a log of the "
                                 r"producer's format v2: no artifact manifest\)",
                                 r"Lean run theorem checked: 0 of 3; "], r)
    MODULE5 = r"\.olean, \.olean\.server, \.olean\.private, \.ir\.sig, \.ir"
    for name, part in (("toolchain-ir", "ir"), ("toolchain-ir-sig", "ir.sig")):
        r, t0 = case(name); write(f"{r}/toolchain/lib/lean/Init/Prelude.{part}", "another IR part\n", t0 - 25); rc, out = run(r)
        check(name, rc, out, 1, [r"release row 1 .*: stale evidence: 1 of the 6 imports differ: .*/toolchain/lib/lean/Init/Prelude"
                                 r"\.olean \(the import Init\.Prelude\) is not the file that the logged command loaded \(the sha256 "
                                 r"of its artifact manifest: " + MODULE5 + r"\)",
                                 r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("ir-added"); e = f"{r}/lake/LeanCodegen/EndToEnd/Entry"
    write(e + ".ir.sig", "IR signatures added\n", t0 - 25); write(e + ".ir", "IR added\n", t0 - 25); rc, out = run(r)
    check("ir-added", rc, out, 1, [r"release row 1 .*: stale evidence: 1 of the 6 imports differ: .*/lake/LeanCodegen/EndToEnd/"
                                   r"Entry\.olean \(the import LeanCodegen\.EndToEnd\.Entry\) is not the file that the logged "
                                   r"command loaded \(the sha256 of its artifact manifest: \.olean, \.ir\.sig, \.ir\)",
                                   r"Lean run theorem checked: 0 of 3; "], r)
    RUNS_SPLIT = RUNS_OK.replace(r"artifact manifest: \.olean, no IR;", "artifact manifest: " + MODULE5 + ";")
    lit_root = "certify/compose/lit/BridgeCertifyEntries"
    for name, part in (("root-split", None), ("root-private", ".olean.private"), ("root-server", ".olean.server")):
        r, t0 = case(name)
        rc0, out0 = lean_step(r, olean="the .olean of a module root\n", split=True); rc1, out1 = bind_step(r)
        parts = [os.path.exists(f"{r}/{lit_root}{x}") for x in (".olean.server", ".olean.private", ".ir.sig", ".ir")]
        if part:
            write(f"{r}/{lit_root}{part}", "another part of the root\n", t0 + 400)
        rc, out = run(r)
        if part is None:
            check(name, rc if rc0 == rc1 == 0 and all(parts) else rc0 + rc1 + 100, out + out0 + out1, 0,
                  [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: " + RUNS_SPLIT, BOUND3,
                   r"^lean BridgeCertifyEntries: evidence: 6 imports .*artifact manifest \(" + MODULE5 + r"\) sha256 "], r)
        else:
            check(name, rc if rc0 == rc1 == 0 and all(parts) else rc0 + rc1 + 100, out + out0 + out1, 1,
                  [r"release row 1 .*: stale evidence: .*/lit/BridgeCertifyEntries\.olean is not the \.olean that the logged "
                   r"command wrote \(the sha256 of its artifact manifest: " + MODULE5 + r"\); Rocq run premise not bound",
                   r"Lean run theorem checked: 0 of 3; Lean proof bound to the Rocq premise \(.*\): 0 of 3;"], r)
    r, t0 = case("root-ir-later"); write(f"{r}/{lit_root}.ir.sig", "an IR signature file added\n", t0 + 400); rc, out = run(r)
    check("root-ir-later", rc, out, 1, [r"release row 1 .*: stale evidence: .*/lit/BridgeCertifyEntries\.olean is not the "
                                        r"\.olean that the logged command wrote \(the sha256 of its artifact manifest: \.olean, "
                                        r"\.ir\.sig, \.ir absent\)",
                                        r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("producer-root-ir"); write(f"{r}/{lit_root}.ir.sig", "an IR signature file of an older build\n", t0 - 20)
    rc, out = lean_step(r)
    check("producer-root-ir", rc, out, 1, [r"^lean BridgeCertifyEntries: FAILED: .*/lit/BridgeCertifyEntries\.ir\.sig was not "
                                           r"written by this command \(changed before its start\)$"], r)
    # A name component with a dot (or a space) resolves as Lean's modToFilePath.
    def dotted(r, component, decoy=None, direct=False):
        d = lean_dirs(r)
        m = "LeanCodegen." + "".join(chr(b) if 0x21 <= b <= 0x7e and b not in (0x25, 0x2e) else f"%{b:02x}"
                                     for b in component.encode())
        root = None
        if direct:  # The entry imports it directly, `import LeanCodegen.«B C» Lean.Elab`
            for src, t in ((f"{r}/certify/entries/BridgeCertifyEntries.lean", t0 - 30),
                           (f"{r}/certify/compose/lit/BridgeCertifyEntries.lean", t0 - 20)):
                text = open(src, encoding="utf-8").read()
                write(src, text.replace("import Lean.Elab\n", f"import LeanCodegen.«{component}» Lean.Elab\n", 1), t)
            root = OLEAN_IMPORTS["BridgeCertifyEntries"] + [m]
        rel = f"LeanCodegen/{component}.olean"
        write_bytes(f"{d['lake']}/{rel}", fake_olean(["Init.Prelude"], f"the .olean of {m}\n"), t0 - 25)
        write_bytes(f"{d['lake']}/LeanCodegen/EndToEnd/Entry.olean",
                    fake_olean(["Lean.Elab", m], "the .olean of LeanCodegen.EndToEnd.Entry\n"), t0 - 25)
        if decoy:
            write_bytes(f"{d['lake']}/{decoy}", fake_olean([], "a decoy\n"), t0 - 25)
        rc0, out0 = lean_step(r, out=lean_output(r, imports=LEAN_IMPORTS + [(m, "lake", rel)]), root_imports=root)
        rc1, out1 = bind_step(r)
        return m, rel, rc0 + rc1, out0 + out1
    RUNS7 = RUNS_OK.replace(r"6 imports of the closure \(2 certify, 1 lake,", r"7 imports of the closure \(2 certify, 2 lake,") \
        .replace("each of the 6 modules", "each of the 7 modules")
    r, t0 = case("name-dotted"); m, rel, rc0, out0 = dotted(r, "B.C", decoy="LeanCodegen/B/C.olean")
    write_bytes(f"{lean_dirs(r)['lake']}/LeanCodegen/B/C.olean", fake_olean([], "the decoy, changed\n"), t0 - 25); rc, out = run(r)
    check("name-dotted", rc if rc0 == 0 else rc0 + 100, out + out0, 0,
          [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: " + RUNS7, BOUND3,
           r"^lean BridgeCertifyEntries: evidence: 7 imports \(2 toolchain, 2 lake, 1 lit, 2 certify\)"], r)
    write_bytes(f"{lean_dirs(r)['lake']}/{rel}", fake_olean(["Init.Prelude"], "B.C rebuilt\n"), t0 - 25); rc, out = run(r)
    check("name-dotted-stale", rc, out, 1, [r"release row 1 .*: stale evidence: 1 of the 7 imports differ: .*/lake/LeanCodegen/"
                                            r"B\.C\.olean \(the import LeanCodegen\.B%2eC\) is not the file",
                                            r"Lean run theorem checked: 0 of 3; "], r)
    r, t0 = case("name-space"); m, rel, rc0, out0 = dotted(r, "B C"); rc, out = run(r)
    log_ok = "evidence import LeanCodegen.B%20C lake LeanCodegen/B%20C.olean " in open(
        f"{r}/certify/compose/log/lean-BridgeCertifyEntries.log", encoding="utf-8").read()
    check("name-space", rc if rc0 == 0 and log_ok else rc0 + 100, out + out0, 0,
          [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: " + RUNS7, BOUND3], r)
    r, t0 = case("name-space-direct"); m, rel, rc0, out0 = dotted(r, "B C", direct=True); rc, out = run(r)
    src_ok = "import LeanCodegen.«B C» Lean.Elab\n" in open(f"{r}/certify/compose/lit/BridgeCertifyEntries.lean",
                                                           encoding="utf-8").read()
    check("name-space-direct", rc if rc0 == 0 and src_ok else rc0 + 100, out + out0, 0,
          [r"^release row 1 Certify1_f .*: conditional theorem checked; runs: " + RUNS7, BOUND3], r)
    r, t0 = case("producer-names"); d = lean_dirs(r)
    rc1, out1 = lean_step(r, out=lean_output(r) + f"lean import LeanCodegen.%2e%2e {d['lake']}/LeanCodegen/x.olean\n")
    rc2, out2 = lean_step(r, out=lean_output(r) + f"lean import Init.%50relude {d['toolchain']}/Init/Prelude.olean\n")
    rc3, out3 = lean_step(r, out=lean_output(r) + "lean import-unsupported LeanCodegen.1\n")
    check("producer-names", rc1 + rc2 + rc3, out1 + out2 + out3, 3,
          [r"^lean BridgeCertifyEntries: FAILED: .*the module name LeanCodegen\.%2e%2e has the component '\.\.' \(unsupported",
           r"^lean BridgeCertifyEntries: FAILED: the logged import line of Init\.%50relude: '%50relude' is not an encoded "
           r"name \(not in its one form\)",
           r"^lean BridgeCertifyEntries: FAILED: the import LeanCodegen\.1 has a name that olean\.py does not support \(a "
           r"numeric component\)"], r)
    p = subprocess.run([sys.executable, "-c", NAMES, os.path.join(HERE, "..")], capture_output=True, text=True)
    check("names", p.returncode, p.stdout + p.stderr, 0, [r"^names: ok, 30 checks$"])
    r, t0 = case("discharge"); compiles(r, 1); rc, out = run(r)
    check("discharge", rc, out, 0, [r"release row 1 .*; compilation equation: discharged by CompilesCertify1_fWrap_M_A_f\."
                                    r"certify1_fWrap_M_A_f_compiles \(.*CompilesCertify1_fWrap_M_A_f\.v:7, Qed, = OK "
                                    r"CompilesCertify1_fWrap_M_A_f\.tp; its \.vo not older than its 2 inputs; 1 assumptions "
                                    r"recomputed .*\); assembly theorem: conditional: open premises: Box Runs$",
                                    r"assembly theorem with every premise discharged: 0 of 3 .*; compilation equation discharged: "
                                    r"1 of 3: #1; "], r)
    r, t0 = case("discharge-admitted"); compiles(r, 1, "Admitted."); rc, out = run(r)
    check("discharge-admitted", rc, out, 2, [r"^# release: INCONSISTENT: .*CompilesCertify1_fWrap_M_A_f\.v has an Admitted"], r)
    r, t0 = case("misstated"); b, tag = row_file(r, 2, "Entry")
    sub(b + ".v", "entry_chain_b entry CompareCertify2_gWrap.E_all", "entry_chain_b entry CompareCertify2_gWrap.E"); rc, out = run(r)
    check("misstated", rc, out, 2, [r"^# release: INCONSISTENT: .*EntryCertify2_gWrap_M_B_g_\.v:10: certify2_gWrap_M_B_g__chain states "], r)
    r, t0 = case("admitted"); b, tag = row_file(r, 2, "Entry")
    sub(b + ".v", "Proof. vm_compute. reflexivity. Qed.", "Proof. vm_compute. Admitted."); rc, out = run(r)
    check("admitted", rc, out, 2, [r"^# release: INCONSISTENT: .* has an Admitted, admit or axiom"], r)
    r, t0 = case("axioms")  # a log whose hashes match while its axioms are not Lean's three (forged: the producer refuses it)
    reseal(r, [("Certify3_h_runs' depends on axioms: [propext,", "Certify3_h_runs' depends on axioms: [sorryAx, propext,")],
           [("Certify3_h_runs propext,", "Certify3_h_runs sorryAx, propext,")])
    rc, out = run(r)
    check("axioms", rc, out, 2, [r"^# release: INCONSISTENT: .*: BridgeCertifyEntry.Certify3_h_runs depends on sorryAx"], r)
    r, t0 = case("entry"); b, tag = row_file(r, 1, "Entry")
    sub(b + ".v", "Bridge.ImportStep.BridgeCertifyEntry_Certify1_f.", "Bridge.ImportStep.BridgeCertifyEntry_Certify2_g."); rc, out = run(r)
    check("entry", rc, out, 2, [r"^# release: INCONSISTENT: .*EntryCertify1_fWrap_M_A_f\.v: no `Abbreviation entry := "
                                r"Bridge\.ImportStep\.BridgeCertifyEntry_Certify1_f\.`"], r)

    # the bind: the statement Rocq imports is the type of the Lean run theorem.
    NOT_BOUND = r"Lean proof bound to the Rocq premise \(the premise itself a hypothesis of the Rocq theorem\): 0 of 3; "
    blog = "certify/compose/log/bind-certify.log"
    r, t0 = case("unbound"); os.remove(f"{r}/{blog}"); rc, out = run(r)
    check("unbound", rc, out, 1, [r"^release row 1 Certify1_f .*: Rocq run premise not bound; runs: Lean run theorem checked: "
                                  r"BridgeCertifyEntry\.Certify1_f_runs .*; Rocq run premise not bound: stale bind evidence: no "
                                  r".*/certify/compose/log/bind-certify\.log; Rocq checks: entry_check, chain, tags, rn, noext "
                                  r"kernel-checked ",
                                  r"Lean run theorem checked: 3 of 3: #1 #2 #3; " + NOT_BOUND + r".*the Lean run theorem bound to "
                                  r"its premise and the five checks: 0 of 3; without them: #1 #2 #3; not reached: none$"], r)
    r, t0 = case("bind-step")  # row 2's imported statement at row 3's b.Runs, the mtime of the step kept
    write(f"{r}/certify/compose/out/step.ndjson", ndjson(statement_decls(1) + statement_decls(2, 3) + statement_decls(3)), t0 - 95)
    rc, out = run(r)
    check("bind-step", rc, out, 1, [r"^release row 2 .*: Rocq run premise not bound; runs: .*; Rocq run premise not bound: stale "
                                    r"bind evidence: .*/certify/compose/out/step\.ndjson is not the step export that the logged "
                                    r"command bound against \(sha256\); Rocq checks: entry_check, chain, tags, rn, noext "
                                    r"kernel-checked ",
                                    r"five Rocq checks kernel-checked: 3 of 3: #1 #2 #3; ", NOT_BOUND], r)
    r, t0 = case("bind-pairs"); write(f"{r}/certify/rocq/bind.txt", "".join(" ".join(p) + "\n" for p in bind_pairs((1, 2))), t0)
    rc, out = run(r)
    check("bind-pairs", rc, out, 1, [r"^release row 3 .*; Rocq run premise not bound: stale bind evidence: .*/certify/compose/log/"
                                     r"bind-certify\.log: its pairs are not those of .*/certify/rocq/bind\.txt; ", NOT_BOUND], r)
    r, t0 = case("bind-edited")
    sub(f"{r}/{blog}", "export proof M.A.f.codegen.bridge.runs from BridgeCertify.M_A",
        "export proof M.A.f.codegen.bridge.runs from BridgeCertify.M_B"); rc, out = run(r)
    check("bind-edited", rc, out, 1, [r"^release row 1 .*; Rocq run premise not bound: stale bind evidence: .*bind-certify\.log: "
                                      r"the bind output is not the one that its evidence block hashed \(edited after the command\); ",
                                      NOT_BOUND], r)
    r, t0 = case("bind-forged")  # an outside axiom in bind_statement.py's line, the hashes resealed
    reseal(r, [("declares the axioms [], no unsafe", "declares the axioms [sorryAx], no unsafe")], [], log="bind-certify.log")
    rc, out = run(r)
    check("bind-forged", rc, out, 1, [r"^release row 2 .*; Rocq run premise not bound: stale bind evidence: .*bind-certify\.log: "
                                      r"bind_statement\.py's lines do not bind M\.A\.f\.codegen\.bridge\.runs to M\.A\.f\.codegen\."
                                      r"bridge\.Runs; ", NOT_BOUND], r)
    # the producer: evidence.py bind (over the real bind_statement.py) refuses, the log keeps no block.
    (bt1, bs1, _), (et1, es1, _), (bt2, bs2, _), (et2, es2, _), (bt3, bs3, _), (et3, es3, _) = bind_pairs()
    NO_BLOCK = (r"Rocq run premise not bound: stale bind evidence: .*bind-certify\.log has no evidence block \(not a log of "
                r"evidence\.py bind\)")
    for name, exports, change, want, record in [
            ("bind-axioms", {et3: proof_decls(3)[et3] + [("axiom", "sorryAx", PROP, None)]}, (),
             r"^bind: FAILED, the proof export declares the axioms sorryAx$", NO_BLOCK),
            ("bind-statement", {et2: proof_decls(3)[bt3] + [("def", es2, PROP, ("const", bs3)), ("thm", et2, ("const", es2),
                                                                                                   ("const", bt3))]}, (),
             r"^bind: FAILED, the closures of BridgeCertifyEntry\.Certify2_g_Runs differ in 2 names, e\.g\. M\.B\.g'\.codegen\."
             r"bridge\.Runs, M\.B\.h\.codegen\.bridge\.Runs$", NO_BLOCK),
            ("bind-type", {et1: proof_decls(1)[et1][:3] + [("thm", et1, ("const", bs1), ("const", bt1))]}, (),
             r"^bind: FAILED, the type of BridgeCertifyEntry\.Certify1_f_runs is not the constant BridgeCertifyEntry\."
             r"Certify1_f_Runs$", NO_BLOCK),
            ("bind-changed", None, ("certify/lean/BridgeCertify/M_A.olean",),
             r"^bind certify: FAILED: .*/certify/lean/BridgeCertify/M_A\.olean \(the \.olean of BridgeCertify\.M_A\) changed after "
             r"the start of the command$",  # the .olean is also an import of the Lean run, now stale
             r"Lean run theorem not checked: .*; Rocq run premise not bound \(the Lean run theorem is not checked\)")]:
        r, t0 = case(name); rc, out = bind_step(r, exports, [f"{r}/{c}" for c in change]); rc2, out2 = run(r)
        check(name, rc + 10 * rc2, out + out2, 11,
              [want, r"^bind certify: FAILED: ", record, NOT_BOUND], r)
    # The exporter's resolution: bind sets its LEAN_PATH and LEAN_SYSROOT itself.
    r, t0 = case("bind-env"); log_text = open(f"{r}/{blog}", encoding="utf-8").read()
    env_line = f"stub lean4export: LEAN_PATH={lean_path(r)} LEAN_SYSROOT={r}/toolchain\n"
    n = log_text.count(env_line)
    check("bind-env", 0 if n == len(bind_pairs()) else 1,
          f"the bind log has {n} lines `{env_line.strip()}`, one per export of the {len(bind_pairs())} pairs\n", 0,
          [r"^the bind log has 6 lines `stub lean4export: LEAN_PATH=.*/lake:.*/toolchain/lib/lean:.*/certify/lean:"
           r".*/certify/compose/lit LEAN_SYSROOT=.*/toolchain`, one per export of the 6 pairs$"], r)
    r, t0 = case("bind-env-set"); rc, out = bind_step(r, cmd=("env", f"LEAN_PATH={r}/elsewhere")); rc2, out2 = run(r)
    check("bind-env-set", rc + 10 * rc2, out + out2, 11,
          [r"^bind certify: FAILED: the export command sets LEAN_PATH or LEAN_SYSROOT \(bind sets them itself: "
           r"--lean-path, --sysroot\)$", NO_BLOCK, NOT_BOUND], r)
    # a same-named .olean earlier in the exporter's search path (lit first): bind refuses before
    # the export; the Lean run (certify before lit) is unaffected and still checked.
    r, t0 = case("bind-shadow"); d = lean_dirs(r)
    write_bytes(f"{d['lit']}/BridgeCertify/M_A.olean", module_olean("BridgeCertify.M_A", "a shadow of M_A\n"), t0 - 25)
    def shadow_path(r):
        d = lean_dirs(r)
        return ":".join([d["lit"], d["lake"], d["toolchain"], d["certify"]])
    rc, out = bind_step(r, search=shadow_path(r)); rc2, out2 = run(r)
    check("bind-shadow", rc + 10 * rc2, out + out2, 11,
          [r"^bind certify: FAILED: the exporter's search path resolves BridgeCertify\.M_A to .*/certify/compose/lit/"
           r"BridgeCertify/M_A\.olean, not to .*/certify/lean/BridgeCertify/M_A\.olean \(a shadowed module\)",
           NO_BLOCK, r"Lean run theorem checked: 3 of 3: #1 #2 #3; ", NOT_BOUND], r)
    # the modules of the pairs resolve to their --olean, a module of their closure does not (lit's
    # LeanCodegen first): the exporter would load another file than the Lean run's.
    r, t0 = case("bind-closure"); d = lean_dirs(r)
    write_bytes(f"{d['lit']}/LeanCodegen/EndToEnd/Entry.olean", module_olean("LeanCodegen.EndToEnd.Entry", "another\n"), t0 - 25)
    rc, out = bind_step(r, search=shadow_path(r)); rc2, out2 = run(r)
    check("bind-closure", rc + 10 * rc2, out + out2, 11,
          [r"^bind certify: FAILED: the exporter loads 1 modules from files other than the Lean run's: LeanCodegen\.EndToEnd\."
           r"Entry from .*/certify/compose/lit/LeanCodegen/EndToEnd/Entry\.olean \(the Lean run: .*/lake/LeanCodegen/"
           r"EndToEnd/Entry\.olean\)$", NO_BLOCK, r"Lean run theorem checked: 3 of 3: #1 #2 #3; ", NOT_BOUND], r)
    # bound over lit-first (no shadow then), the shadow placed after the bind: release.py
    # recomputes the exporter's resolution now and does not count the binding.
    r, t0 = case("bind-shadow-later"); d = lean_dirs(r); rc, out = bind_step(r, search=shadow_path(r))
    write_bytes(f"{d['lit']}/BridgeCertify/M_A.olean", module_olean("BridgeCertify.M_A", "a shadow of M_A\n"), t0 - 25)
    rc2, out2 = run(r)
    check("bind-shadow-later", rc + 10 * rc2, out + out2, 10,
          [r"^release row 1 .*; Rocq run premise not bound: stale bind evidence: the exporter's search path resolves "
           r"BridgeCertify\.M_A to .*/certify/compose/lit/BridgeCertify/M_A\.olean, not to .*/certify/lean/BridgeCertify/"
           r"M_A\.olean \(a shadowed module\)", r"^bind certify: ok, 6 \(theorem, statement\) pairs bound",
           r"Lean run theorem checked: 3 of 3: #1 #2 #3; ", NOT_BOUND], r)

    # the release application
    R1, R2, R3 = (f"Release{e}" for e in (E1, E2, E3))
    r, t0 = case("generate"); error_in(r, 2, "tags"); rc, out = generate(r)
    gp = generated_problems(r, (1, 3))
    check("generate", rc, out + ("generated files: 2, rows.txt and each theorem as stated\n" if not gp else f"{gp}\n"), 0,
          [r"^# release generate \(.*/release\): 2 of 3 rows generated: #1 #3; not generated \(the five Rocq checks not "
           r"kernel-checked\): #2$",
           r"^release generate row 1: .*/release/ReleaseCertify1_fWrap_M_A_f\.v \(Release\.ReleaseCertify1_fWrap_M_A_f\."
           r"certify1_fWrap_M_A_f_release\)$",
           r"^release generate row 3: .*/release/ReleaseCertify3_hWrap_M_B_h\.v ",
           r"^generated files: 2, rows.txt and each theorem as stated$"], r)
    compile_release(r, (1, 3)); rc, out = apply(r)
    check("apply-unchecked", rc, out, 1,
          [r"^release row 1 .*: conditional theorem checked; .*; application: Release\.ReleaseCertify1_fWrap_M_A_f\."
           r"certify1_fWrap_M_A_f_release \(FrontendEntry\.entry_compiled at certify1_fWrap_M_A_f_entry_check, "
           r"certify1_fWrap_M_A_f_chain, certify1_fWrap_M_A_f_tags, certify1_fWrap_M_A_f_rn, certify1_fWrap_M_A_f_noext of "
           r"EntryCertify1_fWrap_M_A_f\.v; hypotheses runs \(Box Bridge\.ImportStep\.BridgeCertifyEntry_Certify1_f_Runs, bound "
           r"to BridgeCertifyEntry\.Certify1_f_runs\) and compiles only\) checked: its \.vo not older than its 6 inputs; 3 assumptions recomputed from "
           r".*/release/PA_ReleaseCertify1_fWrap_M_A_f_certify1_fWrap_M_A_f_release\.log, 0 outside the current allow-list "
           r"\(0 import flags under a module alias\); assembly theorem: conditional: open premises: Box Runs, the "
           r"compilation equation$",
           r"^release row 2 .*: first failing premise: tags .*; application: not generated \(the five Rocq checks are not "
           r"kernel-checked\); assembly theorem: not checked",
           r"; release application <tag>_release checked: 2 of 3: #1 #3 \([^)]*\); release application fails: none; .*"
           r"rows with the conditional theorem, the Lean run theorem bound to its premise, the five checks and the release "
           r"application: 2 of 3; "
           r"without them: #2; not reached: none$"], r)
    r, t0 = case("apply"); generate(r); compile_release(r); rc, out = apply(r)
    check("apply", rc, out, 0,
          [r"; release application <tag>_release checked: 3 of 3: #1 #2 #3 \(FrontendEntry\.entry_compiled at the five named "
           r"Rocq checks, hypotheses Box Runs and the compilation equation only, its raw Print Assumptions log rechecked "
           r"against the current allow-list\); release application fails: none; .* the release application: 3 of 3; "
           r"without them: none; not reached: none$",
           r"^release row 2 Certify2_g .*: conditional theorem checked; .*; application: Release\.ReleaseCertify2_gWrap_M_B_g_\."
           r"certify2_gWrap_M_B_g__release \(.*\) checked: its \.vo not older than its 6 inputs; "], r)
    if open(f"{r}/release.txt").read() != out:
        failed += 1; print("FAIL apply: --out is not the output")
    r, t0 = case("apply-error"); generate(r); compile_release(r, (1, 3))
    n = line_of(f"{r}/release/{R2}.v", "    compiles).")
    write(f"{r}/release/{R2}.out", f'File "./{R2}.v", line {n}, characters 4-12:\nError: The term "compiles" has type '
          f'"transf_clight_program E = OK tp" while it is expected to have type "False".\n', t0 + 30)
    rc, out = apply(r)
    check("apply-error", rc, out, 3,
          [r"^release row 2 .*: release application fails; .*; application: Release\.ReleaseCertify2_gWrap_M_B_g_\."
           r"certify2_gWrap_M_B_g__release \(.*\) fails: ReleaseCertify2_gWrap_M_B_g_\.v does not compile "
           rf"\(ReleaseCertify2_gWrap_M_B_g_\.v:{n}: The term \"compiles\" has type ",
           r"; release application <tag>_release checked: 2 of 3: #1 #3 \([^)]*\); release application fails: #2; "], r)
    r, t0 = case("apply-outside"); generate(r); compile_release(r, (1, 2))
    compile_release(r, (3,), axioms=ALLOWED + COMPILER + "evil_axiom : False\n"); rc, out = apply(r)
    check("apply-outside", rc, out, 3,
          [r"^release row 3 .*: release application fails; .*; application: .* fails: .*/release/PA_ReleaseCertify3_hWrap_M_B_h_"
           r"certify3_hWrap_M_B_h_release\.log rechecked: 1 of its 4 assumptions outside the current allow-list: evil_axiom;",
           r"release application fails: #3; "], r)
    r, t0 = case("apply-edited"); generate(r); compile_release(r)
    st = os.stat(f"{r}/release/{R1}.v")
    with open(f"{r}/release/{R1}.v", "a", encoding="utf-8") as fh:
        fh.write("Axiom release_extra : False.\n")
    os.utime(f"{r}/release/{R1}.v", (st.st_atime, st.st_mtime))
    rc, out = apply(r)
    check("apply-edited", rc, out, 3,
          [r"^release row 1 .*: release application fails; .*; application: Release\.ReleaseCertify1_fWrap_M_A_f\."
           r"certify1_fWrap_M_A_f_release fails: .*/release/ReleaseCertify1_fWrap_M_A_f\.v is not the text that release\.py "
           r"generates for the row;",
           r"release application fails: #1; "], r)
    r, t0 = case("apply-missing"); generate(r); compile_release(r, (2, 3)); os.remove(f"{r}/release/{R1}.v"); rc, out = apply(r)
    check("apply-missing", rc, out, 3,
          [r"^release row 1 .*: release application fails; .*; application: .* fails: no .*/release/ReleaseCertify1_fWrap_M_A_f\.v "
           r"\(run\.sh release generates and compiles it\);"], r)
    r, t0 = case("apply-uncompiled"); generate(r); compile_release(r, (2, 3)); rc, out = apply(r)
    check("apply-uncompiled", rc, out, 3,
          [r"^release row 1 .*: release application fails; .*; application: .* fails: ReleaseCertify1_fWrap_M_A_f\.v not "
           r"compiled \(.*/release/ReleaseCertify1_fWrap_M_A_f\.out missing or older than "], r)
    r, t0 = case("apply-stale"); generate(r); compile_release(r, (1, 3)); compile_release(r, (2,), t=t0); rc, out = apply(r)
    check("apply-stale", rc, out, 3,
          [r"^release row 2 .*: release application fails; .*; application: .* fails: .*/release/ReleaseCertify2_gWrap_M_B_g_\.vo "
           r"is older than its input .*/c4/EntryCertify2_gWrap_M_B_g_\.vo",
           r"five Rocq checks kernel-checked: 3 of 3: #1 #2 #3; "], r)

    rc, out, r = stage(work, "stage", {})
    check("stage", rc, out, 0,
          [r"^# release \(audit/bridge/certify/entries\.txt, build/frontend/c4, build/bridge/certify, allow-list "
           r"build/bridge/certify/release/trusted-compiled\.txt\): 3 certify rows; .*; release application <tag>_release "
           r"checked: 3 of 3: #1 #2 #3 \(.*\); release application fails: none; .*: 3 of 3; without them: none; not reached: none$",
           r"^# release generate \(build/bridge/certify/release\): 3 of 3 rows generated: #1 #2 #3; ",
           r"^release: ReleaseCertify2_gWrap_M_B_g_\.v and its Print Assumptions compiled$",
           r"^stub calls: 6, the files and PA_ files of the generated rows$"], r)
    rc, out, r = stage(work, "stage-error", {"STUB_FAIL": E2})
    check("stage-error", rc, out, 3,
          [r"^release row 2 .*: release application fails; .*; application: .* fails: ReleaseCertify2_gWrap_M_B_g_\.v does not "
           r"compile \(ReleaseCertify2_gWrap_M_B_g_\.v:3: stub failure\.\);",
           r"^release: ReleaseCertify2_gWrap_M_B_g_\.v does not compile \(see build/bridge/certify/release/"
           r"ReleaseCertify2_gWrap_M_B_g_\.out\)$",
           r"release application <tag>_release checked: 2 of 3: #1 #3 \(.*\); release application fails: #2; ",
           r"^stub calls: 5, "], r)
    rc, out, r = stage(work, "stage-outside", {"STUB_EVIL": E3})
    check("stage-outside", rc, out, 3,
          [r"^release row 3 .*: release application fails; .* rechecked: 1 of its 4 assumptions outside the current "
           r"allow-list: evil_axiom;",
           r"release application fails: #3; "], r)

    # labels: the output of every case, then forged lines that the check must find.
    rows = sum(1 for _, out, _ in outputs for line in out.splitlines() if line.startswith("release row "))
    found = [f"{name}: {p}" for name, out, root in outputs for p in label_problems(out, root)]
    ok_root = f"{work}/discharge"
    good = next((l for l in dict((n, o) for n, o, _ in outputs)["discharge"].splitlines() if l.startswith("release row 1 ")), "")
    named = re.search(PROOF + r" \(.*?\); assembly", good)
    forged = {
        "no name": good.replace(named.group(0), "discharged (by c5.sh); assembly") if named else good,
        "not a Qed theorem": good.replace("certify1_fWrap_M_A_f_compiles (", "certify1_fWrap_M_A_f_other ("),
        "open premise": good.replace("assembly theorem: conditional: open premises: Box Runs",
                                     "assembly theorem: every premise discharged (Box Runs by Lean, the compilation equation by "
                                     "CompilesCertify1_fWrap_M_A_f.certify1_fWrap_M_A_f_compiles)"),
        "runs discharged": good.replace("the premise itself remains a hypothesis of the Rocq theorem", "the premise discharged"),
        "bound, no hypothesis": good.replace("; the premise itself remains a hypothesis of the Rocq theorem", ""),
        "application discharged": good.replace("application: not run (no --apply", "application: discharged (no --apply"),
    }
    missed = [k for k, line in forged.items() if line == good or not label_problems(line, ok_root)]
    if found or missed or rows < 40 or not named:
        failed += 1
        print(f"FAIL labels: {len(found)} bad labels in {rows} row lines: {found[:5]}; forged lines not found: {missed}"
              f"{'' if named else '; the discharge case prints no discharged-by column'}")
    else:
        passed += 1
        print(f"PASS labels: {rows} row lines of {len(outputs)} cases, every discharged premise with the name of a Qed "
              f"theorem; {len(forged)} forged lines found")
    print(f"release record regressions: {passed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
