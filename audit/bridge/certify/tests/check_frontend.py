#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regression of generate.py --frontend, the row compose on through the front-end phase
(ROWS; no Lean, no Rocq):

    python3 audit/bridge/certify/tests/check_frontend.py <work directory>

generate.py --frontend <work> <helpers> writes <work>/frontend.sh, which compiles
compose/FrontendTable.v and the part of its Require closure that compose/run.sh compiles after
its files loop into the row compose (so a Sat<rowid>.v of release.py loads the row's
Frontend.Entry<rowid> and Bridge.FrontendTable at one Bridge.ImportStep).  This check:

- requires(): the libraries of the Require sentences (From <prefix> Require, Import and Export,
  several names in one sentence and over lines), none inside a comment (nested ones included) and
  none of a word that only ends in Require;
- run_seds(): compose/run.sh's own `sed -i '<expr>' <name>.v` edits of that file only;
- at this tree (compose/run.sh and its sources; the HelperExports sources, which helper_exports.sh
  generates, fabricated with the Require sentences of the generated files): FrontendTable last,
  every file after each file of the closure that it requires, none of compose/run.sh's files loop,
  each Bridge file named in compose/run.sh after the files loop, NamesWrapOfWrap after
  HelperExports.ExportWrapOfWrap, FrontendTable.v's Frontend libraries among the checked ones, and
  frontend.sh's text: the order line, pa_check of big_nat_satisfiable in fail mode, the paths of
  pa_check from the root, `sh -n`;
- on a fabricated tree (a copy of generate.py, a small compose/run.sh and sources): the exact order,
  the cp and sed lines, each helper's sha256; the refusals: a <work> other than
  build/bridge/certify, a missing helper source, a name with two sources, a compose/run.sh with no
  files= list or no pa_check();
- frontend.sh itself on the fabricated tree with a stub rocq: ok, its last line naming the
  ImportStep.vo's sha256 and big_nat_satisfiable's assumption line, each file compiled once in the
  closure's order with run.sh's sed applied; refused when a helper source is not the file that
  generate.py read (sha256), with no ImportStep.vo, with a Frontend library missing, when a file or
  the Print Assumptions does not compile;
- run.sh frontend (the stage of certify/run.sh that rows.sh runs as its stage frontend, between
  c5 and release) on the fabricated tree with the stub rocq: `frontend: not run` and no
  frontend.sh when no Entry<id>.v of build/frontend/c4 defines `adm`; with one, generate.py
  --frontend and frontend.sh run, FRONTEND_HELPERS relative to the root, ending with frontend.sh's
  ok line; refused with a FRONTEND_HELPERS that is no directory; and rows.sh's text: the stage
  frontend between the stages c5 and release, with FRONTEND_HELPERS made absolute before rows.sh
  enters the copy.

Exit 1 with the failures.
"""

import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
import generate as g  # noqa: E402

failures = []


def ok(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + ("" if cond else f": {detail}"))
    if not cond:
        failures.append(name)


def write(path, text):
    path = pathlib.Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def names(order):
    return [f"{k}.{n}" for k, n, *_ in order]


def topological(order):
    """The first file of `order` that comes before a file of the closure it requires, or None."""
    pos = {(k, n): i for i, (k, n, *_) in enumerate(order)}
    for i, (k, n, _, _, _, deps) in enumerate(order):
        for d in deps:
            if d in pos and pos[d] > i:
                return f"{k}.{n} before {d[0]}.{d[1]}"
    return None


# The Require sentences of helper_exports.sh's generated sources (the files of build/helper-exports).
REAL_HELPERS = {
    "HelperExports": "From compcert Require Import Coqlib Maps Integers Values Memory Events Globalenvs Smallstep "
                     "Ctypes Cop Clight Clightdefs SimplLocals.\nRequire Import Bridge.HelperBodies.\n",
    "ExportWrapOfWrap": "From Coq Require Import String List ZArith.\nFrom compcert Require Import Coqlib Integers "
                        "Floats AST Ctypes Cop Clight Clightdefs.\n",
    "CheckWrapOfWrap": "From compcert Require Import Coqlib Maps Errors Integers AST Ctypes Clight Clightdefs "
                       "SimplLocals.\nRequire Import Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperAlloc "
                       "Bridge.HelperArith.\nRequire Import HelperExports.ExportWrapOfWrap.\n",
    "CtorWrapOfWrap": "From compcert Require Import Coqlib Maps Errors AST Values Memory Globalenvs Events Ctypes "
                      "Clight.\nFrom compcert Require Import Clightdefs SimplLocals.\nRequire Import Bridge.Internalize "
                      "Bridge.HelperBodies Bridge.HelperCtor.\nRequire Bridge.LeanRuntimeContracts "
                      "Bridge.LeanRuntimeHelpers.\nRequire Import HelperExports.HelperExports "
                      "HelperExports.ExportWrapOfWrap HelperExports.CheckWrapOfWrap.\n",
    "AdmWrapOfWrap": "From compcert Require Import Coqlib Maps Errors AST Values Memory Globalenvs Events Smallstep "
                     "Ctypes Clight.\nFrom compcert Require SimplLocals Asm Compiler.\nRequire Import Bridge.Internalize.\n"
                     "Require Bridge.HelperCtor Bridge.CallsAdmitted Bridge.LeanRuntimeContracts "
                     "Bridge.LeanRuntimeHelpers.\nRequire Import HelperExports.ExportWrapOfWrap.\n"
                     "Require HelperExports.CtorWrapOfWrap.\n",
}

FAB_RUN = """#!/bin/sh
files="ImportStep Looped"
for f in $files; do :; done
pa_check() {
  key=$4
  printf 'Require Bridge.%s.\\nPrint Assumptions %s.\\n' "$2" "$3" > "PA_$key.v"
  # shellcheck disable=SC2086
  rocq compile $includes "PA_$key.v" > "log/PA_$key.log" 2>&1 || return 1
  sh ../../audit/bridge/scripts/pa.sh "log/PA_$key.log" > "log/assumptions-$key.txt" || return 1
}
cp ../../audit/compcert/Mid.v .
sed -i 's/OLD_NAME/NEW_NAME/' Mid.v
sed -i 's/OTHER/X/' Other.v
"""

FAB_TOP = """(* Require Bridge.Ghost. (* nested: Require Bridge.Ghost2. *) still a comment *)
From Stdlib Require Import String List.
From compcert Require Import AST.
Require Import Bridge.Mid
  Bridge.Looped.
Require Bridge.NamesWrapOfWrap.
Require HelperExports.AdmH.
From Frontend Require Tags Globals.
Definition NotRequire := 0.
Theorem big_nat_satisfiable : True. Proof. exact I. Qed.
"""

STUB_ROCQ = """#!/bin/sh
# stub rocq: `rocq compile <options> <F>.v`: refuses a file with STUB_FAIL, else writes <F>.vo
for a; do f=$a; done
echo "$(pwd)/$f" >> "$STUB_CALLS"
if grep -q STUB_FAIL "$f"; then echo "Error: stub refusal"; exit 1; fi
echo "stub: $f" > "${f%.v}.vo"
"""


def fabricate(t):
    """A tree with a copy of generate.py, a small compose/run.sh and sources; (root, helpers)."""
    shutil.rmtree(t, ignore_errors=True)
    root = pathlib.Path(t) / "root"
    write(root / "audit/bridge/certify/generate.py", (HERE.parent / "generate.py").read_text())
    write(root / "audit/bridge/compose/run.sh", FAB_RUN)
    write(root / "audit/bridge/compose/FrontendTable.v", FAB_TOP)
    write(root / "audit/compcert/Mid.v", "Require Import Short.\nDefinition OLD_NAME := 0.\n")
    write(root / "audit/bridge/compose/Short.v", "From compcert Require Import Coqlib.\nDefinition s := 1.\n")
    write(root / "audit/bridge/frontend/typedef_names.py", "print('Definition names := 0.')\n")
    write(root / "audit/bridge/scripts/pa.sh", 'echo "$1: 6 assumptions, 0 not in the list"\n')
    helpers = pathlib.Path(t) / "helpers"
    write(helpers / "AdmH.v", "Require Import Bridge.Short.\nRequire HelperExports.ExportWrapOfWrap.\n")
    write(helpers / "ExportWrapOfWrap.v", "From compcert Require Import AST.\nDefinition e := 0.\n")
    write(helpers / "include/lean/lean.h", "/* lean.h */\n")
    return root, helpers


def gen(root, helpers, work=None):
    work = root / "build/bridge/certify" if work is None else work
    work.mkdir(parents=True, exist_ok=True)
    p = subprocess.run([sys.executable, str(root / "audit/bridge/certify/generate.py"), "--frontend", str(work),
                        str(helpers)], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def run_frontend(root, helpers, t):
    """frontend.sh on the fabricated tree with the stub rocq: (exit, output, the compiled files)."""
    bin_ = pathlib.Path(t) / "bin"
    write(bin_ / "rocq", STUB_ROCQ).chmod(0o755)
    calls = pathlib.Path(t) / "calls.txt"
    calls.write_text("")
    env = dict(os.environ, PATH=f"{bin_}:{os.environ['PATH']}", LEAN_IMPORT=str(pathlib.Path(t) / "plugin"),
               COMPCERT_TREE=str(pathlib.Path(t) / "compcert"), FRONTEND_HELPERS=str(helpers), STUB_CALLS=str(calls))
    p = subprocess.run(["sh", str(root / "build/bridge/certify/frontend.sh")], capture_output=True, text=True, env=env)
    return p.returncode, p.stdout + p.stderr, [ln for ln in calls.read_text().splitlines() if ln]


def check_requires():
    text = ("(* Require Bridge.A. (* Require Bridge.B. *) Require Bridge.C. *)\n"
            "From compcert Require Import Coqlib\n  AST.\nRequire Export Bridge.D Bridge.E.\n"
            "Require HelperExports.F.\nDefinition xRequire := 0.\nFrom Frontend Require Tags.\n")
    got = g.requires(text)
    want = [("compcert", "Coqlib"), ("compcert", "AST"), (None, "Bridge.D"), (None, "Bridge.E"),
            (None, "HelperExports.F"), ("Frontend", "Tags")]
    ok("requires(): From/Import/Export, several names over lines, no comment, no word ending in Require",
       got == want, f"{got}")
    run_text = "sed -i 's/a/b/' X.v\n  sed -i 's/c/d/' X.v\nsed -i 's/a/z/' Y.v\nsed -i 's/a/q/' X.v.bak\n"
    ok("run_seds(): compose/run.sh's sed -i edits of that file only, in order",
       g.run_seds(run_text, "X", "a c a\n") == "b d a\n", repr(g.run_seds(run_text, "X", "a c a\n")))


def check_real(t):
    helpers = pathlib.Path(t) / "real-helpers"
    for n, text in REAL_HELPERS.items():
        write(helpers / f"{n}.v", text)
    write(helpers / "include/lean/lean.h", "/* lean.h */\n")
    order, fe_libs, run_text = g.frontend_closure(ROOT, helpers)
    ns = names(order)
    ok("this tree: FrontendTable last", ns[-1] == "Bridge.FrontendTable", ns[-3:])
    ok("this tree: each file after every file of the closure that it requires", topological(order) is None,
       topological(order))
    ok("this tree: each file once", len(ns) == len(set(ns)))
    looped = set(re.search(r'\nfiles="([^"]*)"', run_text).group(1).split())
    ok("this tree: none of compose/run.sh's files loop",
       not [n for n in ns if n.startswith("Bridge.") and n[7:] in looped], [n for n in ns if n[7:] in looped])
    after = run_text[run_text.index('\nfiles="'):]
    after = after[after.index('\nfor f in $files; do'):]
    missing = [n for k, n, *_ in order if k == "Bridge" and not re.search(r"(?<![\w.])" + re.escape(n) + r"\b", after)]
    ok("this tree: each Bridge file named in compose/run.sh after its files loop", not missing, missing)
    ok("this tree: NamesWrapOfWrap (typedef_names.py) after HelperExports.ExportWrapOfWrap",
       "Bridge.NamesWrapOfWrap" in ns and ns.index("HelperExports.ExportWrapOfWrap") < ns.index("Bridge.NamesWrapOfWrap"))
    ok("this tree: every HelperExports source in the closure",
       sorted(n[14:] for n in ns if n.startswith("HelperExports.")) == sorted(REAL_HELPERS), ns)
    top = (ROOT / "audit/bridge/compose/FrontendTable.v").read_text()
    want_fe = set()
    for prefix, lib in g.requires(top):
        if prefix == "Frontend":
            want_fe.add(lib)
    ok("this tree: FrontendTable.v's Frontend libraries among frontend.sh's checked ones",
       want_fe and want_fe <= set(fe_libs), f"{sorted(want_fe)} vs {fe_libs}")
    sh = g.frontend(ROOT, helpers)
    edited = [(n, e) for k, n, path, digest, text, deps in order if k == "Bridge" and path is not None
              for e in re.findall(r"^\s*sed -i '([^']*)' " + re.escape(n) + r"\.v\s*$", run_text, re.M)]
    ok(f"this tree: compose/run.sh's sed -i edits of the closure's files ({len(edited)}) in frontend.sh",
       all(f"sed -i '{e}' {n}.v\n" in sh for n, e in edited), edited)
    ok("this tree: frontend.sh names its order",
       "# (run.sh's pa_check).  Its order: " + " ".join(ns) + "." in sh)
    ok("this tree: frontend.sh checks big_nat_satisfiable in fail mode",
       sh.count("pa_check fail FrontendTable big_nat_satisfiable FrontendTable_big_nat_satisfiable 1 || exit 1") == 1)
    pa = sh[sh.index("pa_check() {"):]
    pa = pa[:pa.index("\n}\n")]
    ok("this tree: pa_check's paths from the root", "../../audit/" not in pa and "$root/audit/" in pa, pa[:300])
    p = write(pathlib.Path(t) / "real-frontend.sh", sh)
    r = subprocess.run(["sh", "-n", str(p)], capture_output=True, text=True)
    ok("this tree: frontend.sh parses (sh -n)", r.returncode == 0, r.stderr)


def check_fabricated(t):
    root, helpers = fabricate(t)
    rc, out = gen(root, helpers)
    ok("fabricated: generate.py --frontend exit 0", rc == 0, out)
    sh = (root / "build/bridge/certify/frontend.sh").read_text() if rc == 0 else ""
    order, fe_libs, _ = g.frontend_closure(root, helpers)
    want = ["Bridge.Short", "Bridge.Mid", "HelperExports.ExportWrapOfWrap", "Bridge.NamesWrapOfWrap",
            "HelperExports.AdmH", "Bridge.FrontendTable"]
    ok("fabricated: the closure's order (no commented Require, no looped file, short names of -R . Bridge)",
       names(order) == want, names(order))
    ok("fabricated: the Frontend libraries", fe_libs == ["Globals", "Tags"], fe_libs)
    ok("fabricated: the cp and sed of Mid.v from compose/run.sh, not Other.v's",
       'cp "$root/audit/compcert/Mid.v" Mid.v\n' in sh and "sed -i 's/OLD_NAME/NEW_NAME/' Mid.v\n" in sh
       and "Other.v" not in sh)
    for n in ("AdmH", "ExportWrapOfWrap"):
        d = hashlib.sha256((helpers / f"{n}.v").read_bytes()).hexdigest()
        ok(f"fabricated: HelperExports.{n} bound by its sha256", f'cut -d\' \' -f1)" = {d} ]' in sh)
    ok("fabricated: NamesWrapOfWrap.v from typedef_names.py", '/typedef_names.py" "$he_abs/ExportWrapOfWrap.v"' in sh)

    rc, out, calls = run_frontend(root, helpers, t)
    ok("fabricated frontend.sh: no ImportStep.vo, refused", rc != 0 and "no build/bridge/certify/compose/ImportStep.vo" in out,
       out[-400:])
    write(root / "build/bridge/certify/compose/ImportStep.vo", "importstep\n")
    istep = hashlib.sha256(b"importstep\n").hexdigest()[:16]
    write(root / "build/frontend/c4/Tags.vo", "tags\n")
    rc, out, calls = run_frontend(root, helpers, t)
    ok("fabricated frontend.sh: a Frontend library missing, refused",
       rc != 0 and "no build/frontend/c4/Globals.vo" in out, out[-400:])
    write(root / "build/frontend/c4/Globals.vo", "globals\n")
    rc, out, calls = run_frontend(root, helpers, t)
    last = out.strip().splitlines()[-1] if out.strip() else ""
    ok("fabricated frontend.sh: ok, its last line", rc == 0 and last ==
       f"frontend: ok, Bridge.FrontendTable at the row compose's Bridge.ImportStep ({istep}), big_nat_satisfiable "
       "in fail mode: log/PA_FrontendTable_big_nat_satisfiable.log: 6 assumptions, 0 not in the list", out[-600:])
    compiled = [os.path.basename(c)[:-2] for c in calls]
    want_c = ["Short", "Mid", "ExportWrapOfWrap", "NamesWrapOfWrap", "AdmH", "FrontendTable",
              "PA_FrontendTable_big_nat_satisfiable"]
    ok("fabricated frontend.sh: each file compiled once, in the closure's order, then the Print Assumptions",
       compiled == want_c, compiled)
    he = [c for c in calls if "/helper-exports/" in c]
    ok("fabricated frontend.sh: HelperExports compiled in build/bridge/certify/helper-exports",
       [os.path.basename(c) for c in he] == ["ExportWrapOfWrap.v", "AdmH.v"], he)
    mid = (root / "build/bridge/certify/compose/Mid.v").read_text()
    ok("fabricated frontend.sh: run.sh's sed applied to the copy", "NEW_NAME" in mid and "OLD_NAME" not in mid, mid)

    with open(helpers / "AdmH.v", "a", encoding="utf-8") as fh:
        fh.write("(* edited after generate.py read it *)\n")
    rc, out, calls = run_frontend(root, helpers, t)
    ok("fabricated frontend.sh: a helper source edited after generate.py read it, refused",
       rc != 0 and "AdmH.v is not the file generate.py --frontend read" in out and "frontend: ok" not in out, out[-400:])
    rc, out = gen(root, helpers)
    write(root / "audit/compcert/Mid.v", "Require Import Short.\nDefinition OLD_NAME := 0.\n(* STUB_FAIL *)\n")
    rc, out, calls = run_frontend(root, helpers, t)
    ok("fabricated frontend.sh: a file that does not compile, refused",
       rc != 0 and "rocq Mid: FAILED" in out and "frontend: ok" not in out, out[-400:])
    write(root / "audit/compcert/Mid.v", "Require Import Short.\nDefinition OLD_NAME := 0.\n")
    stub = (pathlib.Path(t) / "bin/rocq").read_text()
    write(pathlib.Path(t) / "bin/rocq", stub.replace('if grep -q STUB_FAIL "$f"',
                                                     'case "$f" in PA_*) echo "Error: stub PA"; exit 1;; esac\n'
                                                     'if grep -q STUB_FAIL "$f"'))
    env_stub = (pathlib.Path(t) / "bin/rocq")
    rc, out, calls = run_frontend_keep(root, helpers, t, env_stub)
    ok("fabricated frontend.sh: a Print Assumptions that does not compile, refused",
       rc != 0 and "rocq FrontendTable: ok" in out and "frontend: ok" not in out, out[-400:])

    # the refusals of generate.py --frontend
    other = root / "build/other"
    rc, out = gen(root, helpers, other)
    ok("fabricated: a <work> other than build/bridge/certify, refused",
       rc != 0 and "not " + str(root) + "/build/bridge/certify" in out, out)
    (helpers / "AdmH.v").rename(helpers / "AdmH.v.off")
    rc, out = gen(root, helpers)
    ok("fabricated: a missing helper source, refused", rc != 0 and "AdmH.v (helper_exports.sh's HelperExports.AdmH)" in out,
       out)
    (helpers / "AdmH.v.off").rename(helpers / "AdmH.v")
    write(root / "audit/compcert/Short.v", "Definition s := 2.\n")
    rc, out = gen(root, helpers)
    ok("fabricated: a name with two sources, refused", rc != 0 and "Bridge.Short has 2 sources" in out, out)
    (root / "audit/compcert/Short.v").unlink()
    write(root / "audit/bridge/compose/run.sh", FAB_RUN.replace('files="ImportStep Looped"\n', ""))
    rc, out = gen(root, helpers)
    ok("fabricated: compose/run.sh with no files= list, refused", rc != 0 and "no files= list" in out, out)
    write(root / "audit/bridge/compose/run.sh", FAB_RUN.replace("pa_check() {", "pa_chek() {"))
    rc, out = gen(root, helpers)
    ok("fabricated: compose/run.sh with no pa_check(), refused", rc != 0 and "no pa_check() function" in out, out)


def check_stage(t):
    """run.sh frontend (certify/run.sh's stage) on a fabricated tree, and rows.sh's stage frontend."""
    root, helpers = fabricate(t)
    write(root / "audit/bridge/certify/run.sh", (HERE.parent / "run.sh").read_text())
    write(root / "build/bridge/certify/compose/ImportStep.vo", "importstep\n")
    istep = hashlib.sha256(b"importstep\n").hexdigest()[:16]
    write(root / "build/frontend/c4/Tags.vo", "tags\n")
    write(root / "build/frontend/c4/Globals.vo", "globals\n")
    write(root / "build/frontend/c4/EntryCertify1_plainWrap_M_plain.v", "Definition plain := 0.\n")
    shutil.copytree(helpers, root / "build/rel-helpers")
    bin_ = pathlib.Path(t) / "bin"
    write(bin_ / "rocq", STUB_ROCQ).chmod(0o755)
    calls = pathlib.Path(t) / "calls.txt"

    def stage(helpers_env):
        calls.write_text("")
        env = dict(os.environ, PATH=f"{bin_}:{os.environ['PATH']}", LEAN_IMPORT=str(pathlib.Path(t) / "plugin"),
                   COMPCERT_TREE=str(pathlib.Path(t) / "compcert"), STUB_CALLS=str(calls))
        env.pop("FRONTEND_HELPERS", None)
        if helpers_env is not None:
            env["FRONTEND_HELPERS"] = helpers_env
        p = subprocess.run(["sh", str(root / "audit/bridge/certify/run.sh"), "frontend"], capture_output=True,
                           text=True, env=env, cwd=str(pathlib.Path(t)))
        return p.returncode, p.stdout + p.stderr, [ln for ln in calls.read_text().splitlines() if ln]

    fe_sh = root / "build/bridge/certify/frontend.sh"
    write(fe_sh, "stale\n")
    rc, out, called = stage("build/rel-helpers")
    ok("run.sh frontend: no row of the admitted-call form, not run, nothing compiled, no frontend.sh",
       rc == 0 and out.strip() == "frontend: not run (no row of the admitted-call form in build/frontend/c4)"
       and called == [] and not fe_sh.exists(), out[-400:])
    write(root / "build/frontend/c4/EntryCertify2_pickWrap_M_pick.v",
          "Definition adm : list AST.external_function := Eval vm_compute in X.\n")
    rc, out, called = stage("build/rel-helpers")
    last = out.strip().splitlines()[-1] if out.strip() else ""
    ok("run.sh frontend: a row of the admitted-call form, generate.py --frontend and frontend.sh run (FRONTEND_HELPERS "
       "relative to the root)",
       rc == 0 and f"frontend: 1 rows of the admitted-call form in build/frontend/c4; HelperExports sources from "
       f"{root}/build/rel-helpers" in out and "generated " in out and last ==
       f"frontend: ok, Bridge.FrontendTable at the row compose's Bridge.ImportStep ({istep}), big_nat_satisfiable "
       "in fail mode: log/PA_FrontendTable_big_nat_satisfiable.log: 6 assumptions, 0 not in the list", out[-600:])
    ok("run.sh frontend: the closure compiled, then the Print Assumptions",
       [os.path.basename(c)[:-2] for c in called] == ["Short", "Mid", "ExportWrapOfWrap", "NamesWrapOfWrap", "AdmH",
                                                       "FrontendTable", "PA_FrontendTable_big_nat_satisfiable"],
       called)
    rc, out, called = stage("build/no-such-helpers")
    ok("run.sh frontend: FRONTEND_HELPERS not a directory, refused before generate.py",
       rc == 1 and "frontend: no directory build/no-such-helpers" in out and called == [] and not fe_sh.exists(),
       out[-400:])
    rows = (HERE.parent / "rows.sh").read_text()
    at = [rows.find(x) for x in ("\nstage c5 Rocq c5", "\nstage frontend Rocq frontend", "\nstage release ")]
    ok("rows.sh: the stage frontend between the stages c5 and release", -1 not in at and at == sorted(at), at)
    ok("rows.sh: run.sh frontend at FRONTEND_HELPERS made absolute before rows.sh enters the copy",
       "frontend() { FRONTEND_HELPERS=$fe_helpers sh audit/bridge/certify/run.sh frontend; }" in rows
       and 0 <= rows.find("case $fe_helpers in /*)") < rows.find('cd "$copy"\n'))


def run_frontend_keep(root, helpers, t, stub):
    """run_frontend with the stub rocq as it is now in <t>/bin (not rewritten)."""
    calls = pathlib.Path(t) / "calls.txt"
    calls.write_text("")
    env = dict(os.environ, PATH=f"{stub.parent}:{os.environ['PATH']}", LEAN_IMPORT=str(pathlib.Path(t) / "plugin"),
               COMPCERT_TREE=str(pathlib.Path(t) / "compcert"), FRONTEND_HELPERS=str(helpers), STUB_CALLS=str(calls))
    p = subprocess.run(["sh", str(root / "build/bridge/certify/frontend.sh")], capture_output=True, text=True, env=env)
    return p.returncode, p.stdout + p.stderr, [ln for ln in calls.read_text().splitlines() if ln]


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    work = os.path.abspath(sys.argv[1])
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    check_requires()
    check_real(work)
    check_fabricated(os.path.join(work, "fab"))
    check_stage(os.path.join(work, "stage"))
    shutil.rmtree(work, ignore_errors=True)
    print(f"check_frontend: {'ok' if not failures else 'FAILED'} ({len(failures)} failed)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
