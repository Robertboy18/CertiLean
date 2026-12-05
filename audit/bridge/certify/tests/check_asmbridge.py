#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regressions of the gate stage audit/bridge/certify/params/check-asmbridge.sh:

    python3 audit/bridge/certify/tests/check_asmbridge.py

No Rocq and no CompCert file: the stage's assumption check alone (check-asmbridge.sh logs WORK),
on synthetic Print Assumptions logs written here, with trusted-compiled.txt the cat of
compose/trusted-assumptions.txt and frontend/compiler-statement.txt, as the stage writes it. Cases:
  good: every name's log is closed or uses only trusted names (Archi.win64, a computational
    Parameter in a log that may use one): exit 0, one "PA ok" line per name;
  extra: the same logs with one extra axiom line in the log of AsmBridge.stock_correct_at_stock:
    exit 1, the extra name printed;
  extra-wrapped: the extra name with its type wrapped on an indented line: exit 1;
  noparam: a computational Parameter of compiler-statement.txt (trusted) in the log of
    EndpointProof_<M>.row_endpoint_holds, a NOPARAM name: exit 1;
  missing-log: one log removed: exit 1;
  missing-name: a must name not in pa-list.txt: exit 1;
  two-blocks: a log with two Print Assumptions blocks: exit 1;
  usage: the full mode with two arguments exits 2;
  compose: compose/run.sh calls the stage with its four arguments (and HELPER_EXPORTS) and fails
    the gate (exit 1) when it fails;
  compose-at: run.sh sources params/check-at.sh after compose/wrapof-bridge.sh and before
    compose/semk-at.sh, and
    params/c4link-block.sh, which runs params/check-c4link.sh, after the front-end block's c5.sh
    --table (which writes the rows' Entry<rowid>.vo), and no longer calls check-c4link.sh itself;
  release-check: rowgen.py release-check exits 0 at params/release/, and 1 at a copy
    with one changed byte, at a copy without the file and at a copy with an extra ReleaseRow_*.v;
  release-row: the release application's statement, at every file of params/release/: Box Runs
    and Archi.win64 = false its only hypotheses, Asm.semantics RowVal_<M>.asm13 its assembly,
    proved by the row's instance RA := ReleaseMake.ReleaseAt Endpoint_<M>.Row
    Endpoint_<M>.RowAB's release_at at R := eq_refl, with clight_asm_eq at E by compare_eq_<M>; and
 the row's <tag>_release_checked, link 3's premises (Certificate, check, check_sound,
    c, h) and W its only hypotheses, by RA.release_checked at the same arguments; no axiom;
  release-make: params/release/ReleaseMake.v states entry_compiled_by
    (entry_compiled's premises with a compiler's equation and its simulation for CompCert's),
    ReleaseMake(P).entry_compiled_make (at AsmBridge(P)'s Make(P) under Archi.win64 = P.win64) and
    entry_compiled_make_at_stock (the functor at P = Stock, W by eq_refl), the functor
    ReleaseAt(P, AB)'s link2_at and release_at and release_checked (release_at with its
    Box built by Bridge.EvalExpr.box from check_sound e c h), instantiated at Stock; no axiom
    (Parameter only inside its Module Types, the functor's signatures);
  names: each must name of the script is a theorem of params/AsmBridge.v or params/rows/*.v (the
    script's list and the files agree);
  regen-check: rowgen.py regen-check (regenerate every generated file of
    params/, diff -r) prints 0 lines and exits 0 at params/, and exits 1 with diff lines at a copy
    with one changed byte in rows/, at a copy with an extra rows/*.v, at a copy without
    release/Witness.v and at a table with one new line (ROWGEN_TABLE); after `rowgen.py regen` of
    that copy at that table (the new row is ONE table line) it exits 0 again; rowgen.py check
    exits 1 at the copy with the extra rows/*.v; check-c4link.sh runs regen-check.
  release-box (the exact shape):
    params/release/BoxProbe.lean (rowgen.py's) closes over Lean's
    BridgeGeneralEntry.Entry.check_sound and every box row's entry certificate and declares only
    `box`; every ReleaseBox_<M>.v states <tag>_release with W its only hypothesis, h by rowgen.py's
    BOX_REDUCTION at the row's imported certificate, from ReleaseRow_<M>'s release_checked at the
    imported BridgeGeneralEntry_Entry_check and _check_sound (no Rocq definition between, no
    ReleaseImported.v); release-check fails at a probe without one row's certificate; box-export.sh
    exports the probe over the step in fail mode; check-c4link.sh compiles the rows at BoxImport.vo;
    a row whose certificate is in the calls form (box-rows `M FILE calls`,
    EntryCheck.Calls) is a box row too: its ReleaseBox_<M>.v (ReleaseBoxCalls.v.in) is the same
    release_checked at the imported EntryCheck.Calls.Certificate, `fun e c =>` the imported Calls.check
    at e's fields and `fun e c h =>` the imported Calls.check_sound at e's fields (temp included) and h;
    BoxProbe.lean imports its certificate and closes over EntryCheck.Calls.check_sound, and
    release-check fails at a probe without the calls part; box-export.sh checks each form's names and
    the names of the ReleaseBox files against the delta and the step.
  t4-set, once for each t4 row set S of
    rowgen.py (T4_SETS: t4 = the quarter t4q2, t4q1 = the quarter t4q1; the composed rows of the
    quarter in measure/t4.txt with an entry certificate) from the same generator and templates:
    regen-check at params/ counts params/S/rows/ (12 files a row) and params/S/release/ (a
    ReleaseRow_<M>.v and a ReleaseBox_<M>.v a row, Witness.v and the set's own
    BoxProbe.lean) with 0 lines, and exits 1 at a copy with one changed byte in S/release/; each
    ReleaseBox_<M>.v of S states <tag>_release with W its only hypothesis from
    S's ReleaseRow_<M>'s release_checked at CertBox.BoxImport's check, check_sound and certificate, and
    names S's file and table, not certify's table or ../entry's certificate file; S's BoxProbe.lean
    imports each row's certificate module, declares only `box`, and is not the certify set's; ROWGEN_SET=S rowgen.py rows prints the rows of rowgen/S/entries.txt,
    each a row of measure/t4.txt in S's quarter composed (yes), c4 ok, c5 covered, frontend ok,
    release application checked, with an entry certificate (not "not in the fragment" of the quarter's
    line, or both consumers of its line of measure/t4-entry.txt at exit 0 with 0 errors); each
    ReleaseRow_<M>.v of S states <tag>_release_checked as the certify rows do (link 3's premises and W
    its only hypotheses, by RA.release_checked) and names S's tables, not certify's; rowgen.py exits 1
    at an S entry table with a row without an entry certificate (a row its quarter's line puts out of
    the fragment, else at a copy of measure/t4-entry.txt (ROWGEN_SOURCE_ENTRY) with the first row's
    entry consumer at exit 1), with a row that measure/t4.txt does not give, with a row of another
    set's quarter, and at a copy of measure/t4.txt (ROWGEN_SOURCE) with the first row's c5 column
    changed, and regen-check notes (exit 0) a qualifying row of S's quarter the set lacks;
    check-t4.sh's overlay and step 1 (CHECK_T4_STOP=1, ROWGEN_SET=S) pass and fail at a copy of the
    tree with one changed byte in params/S/rows/.  At a set whose
    certificate files are in the repository (T4_REPO: t4q1's in audit/bridge/certify/t4/t4q1),
    `rowgen.py cert-dir` prints that directory, S's BoxProbe.lean and every ReleaseBox_<M>.v name the
    row's file there and its provenance (commit 3c807a421, "validates nothing against the
    current pipeline") and do not say the files are not in the repository, box-export.sh takes the
    directory as its default BOX_CERT_DIR, and box-rows and regen-check pass at a copy of the
    directory (ROWGEN_SET_CERTS) and exit 1 at a copy with one changed byte (DIFFERS), without one
    file (MISSING) and with an extra file that is no line of the set's run (EXTRA); at a set whose files are not in the repository
    (t4), cert-dir exits 1, the texts say they are not, and box-export.sh asks for BOX_CERT_DIR.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
PARAMS = os.path.join(ROOT, "audit/bridge/certify/params")
SCRIPT = os.path.join(PARAMS, "check-asmbridge.sh")
M = "Certify2_classify"
MUST = ["AsmBridge.StockBridge.asm_step_eq", "AsmBridge.StockBridge.stock_correct",
        "AsmBridge.asm_step_eq_at_stock", "AsmBridge.stock_correct_at_stock",
        f"EndpointProof_{M}.stock_endpoint_at_row_holds", f"Endpoint_{M}.RowAB.asm_step_eq",
        f"Endpoint_{M}.RowAB.stock_correct"]
NOPARAM = [f"EndpointProof_{M}.row_endpoint_holds", f"Endpoint_{M}.RowAgree_self_consistent"]
CLOSED = "Closed under the global context\n"
WIN64 = "Axioms:\nArchi.win64 : bool\n"
REGALLOC = "Axioms:\nAllocation.regalloc : RTL.function -> res LTL.function\nArchi.win64 : bool\n"

passed = failed = 0


def check(name, ok, info=""):
    global passed, failed
    if ok:
        passed += 1
        print(f"ok {name}")
    else:
        failed += 1
        print(f"FAIL {name}: {info}")


def work(tmp, name, logs, must=MUST, noparam=NOPARAM):
    w = os.path.join(tmp, name)
    os.makedirs(os.path.join(w, "log"))
    with open(os.path.join(w, "trusted-compiled.txt"), "w") as out:
        for f in ("audit/bridge/compose/trusted-assumptions.txt", "audit/bridge/frontend/compiler-statement.txt"):
            out.write(open(os.path.join(ROOT, f)).read())
    with open(os.path.join(w, "must.txt"), "w") as out:
        out.write("".join(n + "\n" for n in must))
    with open(os.path.join(w, "pa-list.txt"), "w") as out:
        out.write("".join(f"{n} {1 if n in noparam else 0}\n" for n in logs))
    for n, text in logs.items():
        if text is not None:
            with open(os.path.join(w, "log", "PA_" + n.replace(".", "_") + ".log"), "w") as out:
                out.write(text)
    return w


def logs_mode(w):
    r = subprocess.run(["bash", SCRIPT, "logs", w], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def main():
    base = {n: WIN64 for n in MUST}
    base.update({n: CLOSED for n in NOPARAM})
    base["AsmBridge.StockBridge.stock_correct"] = REGALLOC
    tmp = tempfile.mkdtemp(prefix="check_asmbridge.")
    try:
        c, o = logs_mode(work(tmp, "good", base))
        check("good", c == 0 and o.count("asmbridge: PA ok ") == len(base) and "9 names, 0 failures" in o, (c, o))
        extra = dict(base, **{"AsmBridge.stock_correct_at_stock": WIN64 + "test_extra : True\n"})
        c, o = logs_mode(work(tmp, "extra", extra))
        check("extra", c == 1 and "test_extra" in o and "FAIL PA AsmBridge.stock_correct_at_stock" in o, (c, o))
        wrapped = dict(base, **{"AsmBridge.stock_correct_at_stock": WIN64 + "test_extra :\n  forall n : nat, n = n\n"})
        c, o = logs_mode(work(tmp, "extra-wrapped", wrapped))
        check("extra-wrapped", c == 1 and "test_extra" in o, (c, o))
        noparam = dict(base, **{f"EndpointProof_{M}.row_endpoint_holds": REGALLOC})
        c, o = logs_mode(work(tmp, "noparam", noparam))
        check("noparam", c == 1 and f"FAIL PA EndpointProof_{M}.row_endpoint_holds: a CompCert computational Parameter" in o, (c, o))
        c, o = logs_mode(work(tmp, "missing-log", dict(base, **{f"Endpoint_{M}.RowAB.stock_correct": None})))
        check("missing-log", c == 1 and f"FAIL PA Endpoint_{M}.RowAB.stock_correct: no log" in o, (c, o))
        less = {n: t for n, t in base.items() if n != "AsmBridge.asm_step_eq_at_stock"}
        c, o = logs_mode(work(tmp, "missing-name", less))
        check("missing-name", c == 1 and "FAIL AsmBridge.asm_step_eq_at_stock: not in the Print Assumptions list" in o, (c, o))
        c, o = logs_mode(work(tmp, "two-blocks", dict(base, **{"AsmBridge.asm_step_eq_at_stock": CLOSED + WIN64})))
        check("two-blocks", c == 1 and "not one Print Assumptions block" in o, (c, o))
        r = subprocess.run(["bash", SCRIPT, tmp, os.path.join(tmp, "w")], capture_output=True, text=True)
        check("usage", r.returncode == 2 and "usage:" in r.stderr, (r.returncode, r.stderr))
    finally:
        shutil.rmtree(tmp)
    compose = open(os.path.join(ROOT, "audit/bridge/compose/run.sh")).read()
    m = re.search(r'^HELPER_EXPORTS="\$root/build/helper-exports" bash audit/bridge/certify/params/check-asmbridge\.sh "\$tree" "[^"]+" \\\n\s+(\S+) (\S+) > (\S+) 2>&1 \|\|\n\s+\{[^}]*exit 1; \}', compose, re.M)
    check("compose", m is not None and m.group(1) == "build/frontend/asm/pinned" and m.group(2) == "build/frontend/include"
          and compose.index("C0 wrappers: ok") < m.start(), m and m.groups())
    # check-at.sh after wrapof-bridge.sh (it loads WrapOfBridge.vo); before semk-at.sh (semk-rowc.sh loads its WrapOfRowC.vo)
    wb, at = compose.find("\n. audit/bridge/compose/wrapof-bridge.sh\n"), compose.find("\n. audit/bridge/certify/params/check-at.sh\n")
    sk = compose.find("\n. audit/bridge/compose/semk-at.sh\n")
    # params/c4link-block.sh after c5.sh --table, the one caller of check-c4link.sh
    c5, ln = compose.find("\nBRIDGE_BUILD=$c45_bridge sh audit/bridge/frontend/c5.sh --table "), compose.find("\n. audit/bridge/certify/params/c4link-block.sh\n")
    block = open(os.path.join(PARAMS, "c4link-block.sh")).read()
    check("compose-at", m is not None and m.start() < wb < at < sk and 0 <= c5 < ln and "check-c4link.sh" not in compose
          and re.search(r'^C4_BRIDGE=\$c45_bridge LEAN_IMPORT=\$plugin bash audit/bridge/certify/params/check-c4link\.sh ', block, re.M),
          (m and m.start(), wb, at, sk, c5, ln))
    gen, rel = os.path.join(PARAMS, "rowgen.py"), os.path.join(PARAMS, "release")
    r = subprocess.run([sys.executable, gen, "release-check"], capture_output=True, text=True)
    ok = r.returncode == 0 and ": 0 differ, 0 extra" in r.stdout
    tmp = tempfile.mkdtemp()
    try:
        files = sorted(f for f in os.listdir(rel) if f.startswith("ReleaseRow_"))
        for case in ("byte", "missing", "extra"):
            d = os.path.join(tmp, case)
            shutil.copytree(rel, d)
            f = os.path.join(d, files[0])
            if case == "byte":
                t = open(f).read()
                open(f, "w").write(t.replace("Qed.", "Qed. ", 1))
            elif case == "missing":
                os.remove(f)
            else:
                shutil.copy(f, os.path.join(d, "ReleaseRow_NoSuchRow.v"))
            r2 = subprocess.run([sys.executable, gen, "release-check", d], capture_output=True, text=True)
            want = {"byte": "differs from the generator", "missing": "missing", "extra": "no row of the table generates it"}[case]
            ok = ok and r2.returncode == 1 and want in r2.stdout
    finally:
        shutil.rmtree(tmp)
    check("release-check", ok and files, (r.returncode, r.stdout[-300:]))
    bad = []
    for f in files:
        t = " ".join(open(os.path.join(rel, f)).read().split())
        mm = f[len("ReleaseRow_"):-2]
        want = [f"(runs : Bridge.EvalExpr.Box Bridge.ImportStep.BridgeCertifyEntry_{mm}_Runs) (W : Archi.win64 = false) :",
                f"program_behaves (Asm.semantics RowVal_{mm}.asm13) (Terminates Events.E0 (Integers.Int.repr ",
                f"Module RA := ReleaseMake.ReleaseAt Endpoint_{mm}.Row Endpoint_{mm}.RowAB.",
                f"exact (RA.release_at (eq_refl : Endpoint_{mm}.Row.win64 = false) W Entry",
                f"RowVal_{mm}.asm13 runs Entry",
                f"RowCClight_{mm}.clight_asm_eq _ CompareEq_{mm}.compare_eq_{mm})). Qed.",
                # The composed theorem at the row, link 3's premises and W its only hypotheses
                "_release_checked (Certificate : Type) (check : Bridge.ImportStep.BridgeGeneralEntry_Entry -> Certificate -> Bridge.ImportStep.Bool)"
                " (check_sound : forall (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate),"
                " LeanImport.Lean.eq (check e c) Bridge.ImportStep.Bool_true -> Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e)"
                " (c : Certificate) (h : LeanImport.Lean.eq (check Entry",
                f".entry c) Bridge.ImportStep.Bool_true) (W : Archi.win64 = false) : program_behaves (Asm.semantics RowVal_{mm}.asm13) (Terminates Events.E0 (Integers.Int.repr ",
                f"exact (RA.release_checked (eq_refl : Endpoint_{mm}.Row.win64 = false) W Certificate check check_sound Entry"]
        code = re.sub(r"\(\*.*?\*\)", " ", t)
        if [w for w in want if w not in t] or re.search(r"\b(Admitted|admit|Axiom|Parameter|Hypothesis)\b", code):
            bad.append(f)
    check("release-row", files and not bad, bad)
    # params/release/ReleaseMake.v, the release theorem at a compiler with a
    # simulation proof and over Make(P), with its instance at P = Stock (NON-VACUITY)
    mk = re.sub(r"\(\*.*?\*\)", " ", open(os.path.join(rel, "ReleaseMake.v")).read(), flags=re.S)
    mk1 = " ".join(mk.split())
    want = ["Theorem entry_compiled_by (comp : Clight.program -> Errors.res Asm.program) (correct : forall p tp, comp p = Errors.OK tp -> forward_simulation (Clight.semantics1 p) (Asm.semantics tp))",
            "comp E = Errors.OK tp -> program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e))",
            "Module ReleaseMake (P : CompCertP7.Params7). Module AB := AsmBridge.AsmBridge P. Corollary entry_compiled_make (W : Archi.win64 = P.win64)",
            "AB.CA.M.Compiler.transf_clight_program E = Errors.OK tp ->",
            "Module ReleaseMakeStock := ReleaseMake Stock.", "Corollary entry_compiled_make_at_stock",
            "exact (ReleaseMakeStock.entry_compiled_make eq_refl e Eall Ern E mt m tp). Qed.",
            # The functor ReleaseAt(P, AB) over every recorded P; release_checked
            "Module ReleaseAt (P : CompCertP7.Params7) (AB : AsmBridgeS P).",
            "Theorem release_at (R : P.win64 = false) (W : Archi.win64 = false)",
            "Theorem release_checked (R : P.win64 = false) (W : Archi.win64 = false) (Certificate : Type)"
            " (check : Bridge.ImportStep.BridgeGeneralEntry_Entry -> Certificate -> Bridge.ImportStep.Bool)"
            " (check_sound : forall (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate),"
            " LeanImport.Lean.eq (check e c) Bridge.ImportStep.Bool_true -> Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e)"
            " (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate)"
            " (h : LeanImport.Lean.eq (check e c) Bridge.ImportStep.Bool_true)",
            "exact (release_at R W e Eall Ern E mt m asm13 (Bridge.EvalExpr.box _ (check_sound e c h))). Qed. End ReleaseAt.",
            "Module ReleaseAtStock := ReleaseAt Stock AsmBridge.StockBridge."]
    # a Parameter is a functor signature's field only inside a Module Type (CompilerS, AsmBridgeS)
    mkc = re.sub(r"^Module Type (\w+)\b.*?^End \1\.", " ", mk, flags=re.S | re.M)
    check("release-make", not [w for w in want if w not in mk1] and "Module Type AsmBridgeS" in mk
          and not re.search(r"\b(Admitted|admit|Axiom|Parameter|Hypothesis|Variable)\b", mkc), [w for w in want if w not in mk1])
    script = open(SCRIPT).read()
    files = {"AsmBridge": open(os.path.join(PARAMS, "AsmBridge.v")).read()}
    for f in os.listdir(os.path.join(PARAMS, "rows")):
        files[f[:-2]] = open(os.path.join(PARAMS, "rows", f)).read()
    bad = []
    for n in MUST:
        mod, last = n.split(".")[0], n.split(".")[-1]
        src = files["AsmBridge"] if ".RowAB." in n else files.get(mod, "")
        if n not in script.replace("_$M", f"_{M}") or not re.search(rf"^(Theorem|Lemma|Corollary) {last}\b", src, re.M):
            bad.append(n)
    check("names", not bad, bad)
    # Every generated file of params/ is the generator's output (regenerate, diff -r, 0 lines)
    def regen_check(d=None, env=None):
        r = subprocess.run([sys.executable, gen, "regen-check"] + ([d] if d else []), capture_output=True,
                           text=True, env=dict(os.environ, **(env or {})))
        n = re.search(r"^rowgen: regenerate, diff: (\d+) lines", r.stdout, re.M)
        return r.returncode, int(n.group(1)) if n else None, r.stdout
    c, n, o = regen_check()
    res = {"tree": c == 0 and n == 0}
    tmp = tempfile.mkdtemp()
    try:
        def copy(name):
            d = os.path.join(tmp, name)
            for sub in ("rows", "release", "at") + tuple(T4_SETS):  # rowgen.py's t4 row sets
                shutil.copytree(os.path.join(PARAMS, sub), os.path.join(d, sub))
            return d
        d = copy("byte")
        f = os.path.join(d, "rows", sorted(os.listdir(os.path.join(d, "rows")))[0])
        open(f, "w").write(open(f).read().replace("Qed.", "Qed. ", 1))
        c, n, o = regen_check(d)
        res["byte"] = c == 1 and n and n > 0
        d = copy("extra")
        shutil.copy(os.path.join(d, "rows", f"Endpoint_{M}.v"), os.path.join(d, "rows", "Endpoint_NoSuchRow.v"))
        c, n, o = regen_check(d)
        r = subprocess.run([sys.executable, gen, "check", os.path.join(d, "rows")], capture_output=True, text=True)
        res["extra"] = c == 1 and n and "Endpoint_NoSuchRow.v" in o and r.returncode == 1 and "no row of the table generates it" in r.stdout
        d = copy("missing")
        os.remove(os.path.join(d, "release", "Witness.v"))
        c, n, o = regen_check(d)
        res["missing"] = c == 1 and n and "Witness.v" in o
        d = copy("newrow")
        tab = os.path.join(tmp, "rows.txt")
        lines = open(os.path.join(PARAMS, "rowgen", "rows.txt")).read()
        one = [ln for ln in lines.splitlines() if ln.startswith(M + " ")][0]
        open(tab, "w").write(lines + one.replace(M, "NewRow", 1) + "\n")
        c, n, o = regen_check(d, {"ROWGEN_TABLE": tab})
        res["newrow"] = c == 1 and n and "NewRow" in o
        r = subprocess.run([sys.executable, gen, "regen", d], capture_output=True, text=True, env=dict(os.environ, ROWGEN_TABLE=tab))
        c, n, o = regen_check(d, {"ROWGEN_TABLE": tab})
        res["newrow-regen"] = r.returncode == 0 and c == 0 and n == 0 and os.path.exists(os.path.join(d, "rows", "Endpoint_NewRow.v"))
    finally:
        shutil.rmtree(tmp)
    c4l = open(os.path.join(PARAMS, "check-c4link.sh")).read()
    res["c4link"] = '"$here/rowgen.py" regen-check --work "$work/regen"' in c4l
    check("regen-check", all(res.values()), res)
    # Link 3 at
    # the imported check, ONE export for every row.  release/BoxProbe.lean (rowgen.py's) closes over Lean's
    # BridgeGeneralEntry.Entry.check_sound and every box row's certificate, nothing else; each
    # ReleaseBox_<M>.v (a row with an entry certificate) states <tag>_release with W its only hypothesis,
    # h by rowgen.py's BOX_REDUCTION at the row's imported certificate, from ReleaseRow_<M>'s
    # release_checked at the imported BridgeGeneralEntry_Entry_check and _check_sound themselves (no Rocq
    # definition between: no ReleaseImported.v, nothing hand-written); release-check fails at a probe
    # without one row's certificate; box-export.sh exports the probe's theorem over the step in fail mode
    # and check-c4link.sh compiles the rows at its BoxImport.vo
    gtext = open(gen).read()
    red = re.search(r'^BOX_REDUCTION = "([^"]*)"$', gtext, re.M)
    rows_out = subprocess.run([sys.executable, gen, "box-rows"], capture_output=True, text=True).stdout.split("\n")
    brows = [ln.split() for ln in rows_out if ln.strip()]
    # `M FILE FORM` at a row with an entry certificate of either form, `M none`
    # at a row without one; a calls-form row (ROWS c1's Certify4_addOne, EntryCheck.Calls) is a box row
    certs = [x[1] for x in brows if len(x) == 3]
    form = {x[0]: x[2] for x in brows if len(x) == 3}
    calls = [m for m, f in form.items() if f == "calls"]
    probe = open(os.path.join(rel, "BoxProbe.lean")).read()
    pcode = re.sub(r"/-.*?-/", " ", probe, flags=re.S)
    # One box-rows line per row of certify's table (14 rows until row 15,
    # Certify15_usePick), not a fixed count
    table = [ln for ln in open(os.path.join(ROOT, "audit/bridge/certify/entries.txt")) if ln.strip() and not ln.startswith("#")]
    res = {"rows": (len(brows) == len(table) >= 14 and len(certs) >= 1 and set(form.values()) <= {"fragment", "calls"}
                    and all(len(x) == 3 or x[1:] == ["none"] for x in brows)),
           "probe": ("import BridgeGeneralEntry\n" in pcode
                     and all(f"import LeanCodegenEntryCertificate.{t}\n" in pcode for t in certs)
                     and pcode.count(".certificate") == len(certs)
                     and ("@BridgeGeneralEntry.Entry.check_sound" in pcode) == ("fragment" in form.values())
                     and ("@LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound" in pcode) == bool(calls)
                     and re.findall(r"^(?:theorem|def|lemma|axiom|noncomputable def|abbrev|instance|opaque) (\S+)", pcode, re.M) == ["box"]
                     and not re.search(r"\b(sorry|axiom|admit|native_decide)\b", pcode)),
           "noimported": not os.path.exists(os.path.join(rel, "ReleaseImported.v")) and red is not None}
    bad = []
    boxes = sorted(f for f in os.listdir(rel) if f.startswith("ReleaseBox_"))
    fld = lambda f, x: (f"(CertBox.BoxImport.BridgeGeneralEntry_Entry_{f} {x})" if f == "result"
                        else f"(Bridge.ImportStep.BridgeGeneralEntry_Entry_{f} {x})")
    ckf = ["input", "callee", "entry", "fn", "arguments", "result", "word"]
    skf = ["input", "callee", "entry", "temp", "fn", "arguments", "result", "word"]
    for f in boxes:
        mm = f[len("ReleaseBox_"):-2]
        t = " ".join(open(os.path.join(rel, f)).read().split())
        code = re.sub(r"\(\*.*?\*\)", " ", t)
        want = ["From CertBox Require BoxImport.", f"From CertLink Require ReleaseRow_{mm}.",
                f"_certificate) Bridge.ImportStep.Bool_true. Proof. {red.group(1) if red else '?'} Qed.",
                f"_release (W : Archi.win64 = false) : program_behaves (Asm.semantics RowVal_{mm}.asm13) (Terminates Events.E0 (Integers.Int.repr ",
                f"exact (ReleaseRow_{mm}."]
        if form.get(mm) == "calls":
            ent = re.search(r"From Frontend Require (Entry\S+)\.", code)
            e = (ent.group(1) + ".entry") if ent else "?"
            want += ["_checked : LeanImport.Lean.eq (CertBox.BoxImport.LeanCodegen_EndToEnd_EntryCheck_Calls_check "
                     + " ".join(fld(x, e) for x in ckf) + " CertBox.BoxImport.LeanCodegenEntryCertificate_",
                     "_release_checked CertBox.BoxImport.LeanCodegen_EndToEnd_EntryCheck_Calls_Certificate "
                     "(fun e c => CertBox.BoxImport.LeanCodegen_EndToEnd_EntryCheck_Calls_check "
                     + " ".join(fld(x, "e") for x in ckf) + " c) "
                     "(fun e c h => CertBox.BoxImport.LeanCodegen_EndToEnd_EntryCheck_Calls_check_sound "
                     + " ".join(fld(x, "e") for x in skf) + " c h) CertBox.BoxImport.LeanCodegenEntryCertificate_"]
        else:
            want += ["_checked : LeanImport.Lean.eq (CertBox.BoxImport.BridgeGeneralEntry_Entry_check Entry",
                     ".entry CertBox.BoxImport.LeanCodegenEntryCertificate_",
                     "_release_checked _ CertBox.BoxImport.BridgeGeneralEntry_Entry_check CertBox.BoxImport.BridgeGeneralEntry_Entry_check_sound CertBox.BoxImport.LeanCodegenEntryCertificate_"]
        if (mm not in form or [w for w in want if w not in code]
                or re.search(r"\b(Admitted|admit|Axiom|Parameter|Hypothesis|Definition)\b", code)
                or "ReleaseImported" in code):
            bad.append(f)
    res["statements"] = not bad and len(boxes) == len(certs)
    cdir = os.path.join(PARAMS, "..", "entry", "LeanCodegenEntryCertificate")
    cfiles = {f[:-5] for f in os.listdir(cdir) if f.endswith(".lean")}
    calls_files = {f for f in cfiles
                   if "\nimport LeanCodegen.EndToEnd.EntryCheck.Calls\n" in "\n" + open(os.path.join(cdir, f + ".lean")).read()}
    res["calls"] = (len(calls) == len(calls_files) >= 1
                    and all(os.path.exists(os.path.join(rel, f"ReleaseBox_{m}.v")) for m in calls)
                    and all(f"import LeanCodegenEntryCertificate.{f}\n" in pcode for f in calls_files)
                    and {x[1] for x in brows if len(x) == 3 and x[2] == "calls"} == calls_files
                    and set(certs) == cfiles)
    tmp = tempfile.mkdtemp()
    try:
        d = os.path.join(tmp, "probe")
        shutil.copytree(rel, d)
        pf = os.path.join(d, "BoxProbe.lean")
        lines = open(pf).read().split("\n")
        drop = [i for i, ln in enumerate(lines) if ln.rstrip().endswith(".certificate,")][:1]
        open(pf, "w").write("\n".join(ln for i, ln in enumerate(lines) if i not in drop))
        r = subprocess.run([sys.executable, gen, "release-check", d], capture_output=True, text=True)
        res["probe-check"] = bool(drop) and r.returncode == 1 and "BoxProbe.lean: differs from the generator" in r.stdout
        # A probe whose calls part closes over the fragment form's soundness theorem
        shutil.rmtree(d)
        shutil.copytree(rel, d)
        ptext = open(pf).read()
        open(pf, "w").write(ptext.replace("_ @LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound", "_ @BridgeGeneralEntry.Entry.check_sound"))
        r = subprocess.run([sys.executable, gen, "release-check", d], capture_output=True, text=True)
        res["probe-calls-check"] = ("_ @LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound" in ptext and r.returncode == 1
                                    and "BoxProbe.lean: differs from the generator" in r.stdout)
    finally:
        shutil.rmtree(tmp)
    res["hand"] = gtext.split("HAND = ", 1)[1].split("\n", 1)[0] == ('{"release": ["ReleaseMake.v", "ReleaseH_Certify5_identity.v"], '
                                                                     '"at": ["WrapOfRow.v", "WrapOfRowC.v"]}')
    res["c4link"] = ('for f in "$here"/release/ReleaseBox_*.v; do' in c4l and '-R "$box_dir" CertBox' in c4l
                     and '[ -s "$box_dir/BoxImport.vo" ]' in c4l and "ReleaseImported" not in c4l
                     # Every ReleaseBox file has its own report line
                     and 'else why="BoxImport absent (no $box_dir/BoxImport.vo)"; fi' in c4l
                     and c4l.count('echo "c4link: Box row $M ($(boxform "$M") form): skipped: ') == 2)
    bx = open(os.path.join(PARAMS, "box-export.sh")).read()
    res["export"] = ('cp "$rel/BoxProbe.lean" "$out/lean/BridgeReleaseBox.lean"' in bx
                     # BOX_SET=S exports set S's probe (params/S/release) from
                     # BOX_CERT_DIR's certificate files at BOX_LEAN_PATH; without it the certify set's
                     and bx.count("  rel=$here/release\n") == 1 and bx.count("  rel=$here/$set_name/release\n") == 1
                     and 'ROWGEN_SET=$set_name python3 "$here/rowgen.py" box-rows' in bx
                     and "export ENTRY_CERT_DIR=$BOX_CERT_DIR ENTRY_LEAN_PATH=$BOX_LEAN_PATH" in bx
                     and '  lean_path=$BOX_LEAN_PATH:$C4_BRIDGE/lit:$out/lean' in bx
                     and 'src=${ENTRY_CERT_DIR:-$here}' in open(os.path.join(os.path.dirname(PARAMS), "entry", "check.sh")).read()
                     and 'thm=BridgeReleaseBox.box' in bx
                     and 'delta.py "$out/out/box.ndjson" "$C4_BRIDGE/out/step.ndjson" "$thm" True' in bx
                     and 'split.py "$out/out/delta-box.ndjson" "$out/rocq/BoxImport.v" Fail - $pairs' in bx
                     and "LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound" in bx and '"$out/log/box-names.txt"' in bx)
    check("release-box", all(res.values()), (res, bad))
    for name, q in T4_SETS.items():
        t4_set(gen, name, q)
    print(f"asmbridge regressions: {passed} passed, {failed} failed")
    return 1 if failed else 0


# rowgen.py's t4 row sets and their quarters of measure/t4.txt (see the usage)
T4_SETS = {"t4": "t4q2", "t4q1": "t4q1"}
# the sets whose certificate files are in the repository, each directory (holding LeanCodegenEntryCertificate/)
# under audit/bridge/certify (commit 3c807a421 for t4q1)
T4_REPO = {"t4q1": "t4/t4q1"}


def t4_set(gen, name, q):
    """The case t4-set at the t4 row set name of quarter q (see the usage)."""
    res, info = {}, {}
    t4p = os.path.join(PARAMS, name)
    ent = os.path.join(PARAMS, "rowgen", name, "entries.txt")
    src = os.path.join(os.path.dirname(PARAMS), "measure", "t4.txt")
    esrc = os.path.join(os.path.dirname(PARAMS), "measure", "t4-entry.txt")

    def run(args, env=None):
        r = subprocess.run([sys.executable, gen] + args, capture_output=True, text=True,
                           env=dict(os.environ, **dict({"ROWGEN_SET": name} if args[:1] == ["rows"] else {}, **(env or {}))))
        return r.returncode, r.stdout + r.stderr

    lines = [ln for ln in open(ent) if ln.strip() and not ln.startswith("#")]
    ms = [ln.split()[2].split(".")[-1] for ln in lines]
    c, o = run(["rows"])
    res["rows"] = c == 0 and o.split() == ms and len(ms) >= 12
    info["rows"] = o[-300:]
    # each row a composed row of measure/t4.txt in quarter q with an entry certificate, read here on its own
    qline = re.search(rf"^# {q}: .*entry certificates \(job [^)]*\): \d+ of \d+(?:, (.*?) not in the fragment)?", open(src).read(), re.M)
    nocert = set(re.split(r",? and |, ", qline.group(1))) if qline and qline.group(1) else set()
    eok = {e[1] for e in (ln.rstrip("\n").split("\t") for ln in (open(esrc) if os.path.exists(esrc) else ()))
           if len(e) == 8 and e[0] == q and e[3].startswith("0/0/") and e[6].startswith("0/0/")}
    good = {f[2] for f in (ln.rstrip("\n").split("\t") for ln in open(src))
            if len(f) == 14 and f[0] == q and (f[5], f[6], f[7], f[8], f[9]) == ("yes", "ok", "covered", "ok", "checked")}
    res["source"] = all(ln.split()[1].split(".")[-1] in good and (ln.split()[1] in eok or qline and ln.split()[1].split(".")[-1] not in nocert)
                        for ln in lines)
    c, o = run(["regen-check"])
    n = re.search(r"^rowgen: regenerate, diff: (\d+) lines", o, re.M)
    res["regen"] = (c == 0 and n is not None and n.group(1) == "0"
                    and f"{name}/rows/ {12 * len(ms)} generated files, {name}/release/ {2 * len(ms) + 2} generated files" in o
                    and f"set {name}: {len(ms)} rows of rowgen/{name}/rows.txt, {len(ms)} of rowgen/{name}/entries.txt" in o)
    info["regen"] = o[-400:]
    rel = sorted(os.listdir(os.path.join(t4p, "release")))
    rws = os.listdir(os.path.join(t4p, "rows"))
    res["files"] = (rel == sorted([f"ReleaseRow_{m}.v" for m in ms] + [f"ReleaseBox_{m}.v" for m in ms] + ["Witness.v", "BoxProbe.lean"])
                    and len(rws) == 12 * len(ms)
                    and all(sum(f.endswith(f"_{m}.v") for f in rws) == 12 for m in ms))
    bad = []
    for m in ms:
        t = " ".join(open(os.path.join(t4p, "release", f"ReleaseRow_{m}.v")).read().split())
        code = re.sub(r"\(\*.*?\*\)", " ", t)
        want = ["_release_checked (Certificate : Type) (check : Bridge.ImportStep.BridgeGeneralEntry_Entry -> Certificate -> Bridge.ImportStep.Bool) "
                "(check_sound : forall (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate), LeanImport.Lean.eq (check e c) "
                "Bridge.ImportStep.Bool_true -> Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) (c : Certificate) (h : LeanImport.Lean.eq (check Entry",
                "(W : Archi.win64 = false) : program_behaves (Asm.semantics RowVal_" + m + ".asm13)",
                "RA.release_checked", f"audit/bridge/certify/params/{name}/release/ReleaseRow_{m}.v",
                f"at the row {m} of rowgen/{name}/rows.txt and its line of the {name} table rowgen/{name}/entries.txt"]
        if ([w for w in want if w not in (code if w.startswith(("_", "(W", "RA")) else t)]
                or re.search(r"\b(Admitted|admit|Axiom|Parameter|Hypothesis)\b", code)
                or "audit/bridge/certify/entries.txt" in t or "rowgen/rows.txt" in t.replace(f"rowgen/{name}/rows.txt", "")):
            bad.append(m)
    res["statements"] = not bad
    info["statements"] = bad
    # The set's Box files, from the same templates, and its own probe
    bad = []
    probe = open(os.path.join(t4p, "release", "BoxProbe.lean")).read()
    for ln, m in zip(lines, ms):
        t = open(os.path.join(t4p, "release", f"ReleaseBox_{m}.v")).read()
        code = re.sub(r"\(\*.*?\*\)", " ", " ".join(t.split()))
        fn = ln.split()[1]
        cert = "_".join(["LeanCodegenEntryCertificate"] + fn.split(".")) + "_certificate"
        want = ["From CertBox Require BoxImport.", f"From CertLink Require ReleaseRow_{m}.",
                "_release (W : Archi.win64 = false) :", f"_release_checked _ CertBox.BoxImport.BridgeGeneralEntry_Entry_check",
                f"CertBox.BoxImport.BridgeGeneralEntry_Entry_check_sound CertBox.BoxImport.{cert}"]
        if ([w for w in want if w not in code] or re.search(r"\b(Admitted|admit|Axiom|Parameter|Hypothesis)\b", code)
                or not re.sub(r"\A\(\* SPDX-License-Identifier: [^*]*\*\)\n", "", t).startswith(
                    f"(* audit/bridge/certify/params/{name}/release/ReleaseBox_{m}.v ")
                or f"the {name} table rowgen/{name}/entries.txt" not in " ".join(t.split())
                or "audit/bridge/certify/entries.txt" in t or "audit/bridge/certify/entry/" in t
                or f"import LeanCodegenEntryCertificate.{fn.replace('.', '_2e_')}\n" not in probe):
            bad.append(m)
    pcode = probe.split("namespace BridgeReleaseBox", 1)[-1]
    res["box"] = (not bad and probe != open(os.path.join(PARAMS, "release", "BoxProbe.lean")).read()
                  and f"row set {name}" in probe and re.findall(r"^theorem (\S+)", pcode, re.M) == ["box"])
    info["box"] = bad
    # The location and provenance of the set's certificate files
    rdir = T4_REPO.get(name)
    c, o = run(["cert-dir"], {"ROWGEN_SET": name})
    pdoc = " ".join(probe.split("namespace BridgeReleaseBox", 1)[0].split())
    bad = []
    for ln, m in zip(lines, ms):
        t = " ".join(open(os.path.join(t4p, "release", f"ReleaseBox_{m}.v")).read().split())
        f = ln.split()[1].replace(".", "_2e_") + ".lean"
        if rdir and (f"certificate audit/bridge/certify/{rdir}/LeanCodegenEntryCertificate/{f} is in the" not in t
                     or "commit 3c807a421" not in t or "Restoring it validates nothing against the current pipeline" not in t
                     or "not in the repository:" in t):
            bad.append(m)
        if not rdir and f"(not in the repository: " not in t:
            bad.append(m)
    bx = os.path.join(PARAMS, "box-export.sh")
    fake = tempfile.mkdtemp(prefix="check_asmbridge_bx.")
    try:
        for p in ("out/step.ndjson", "lit/BridgeGeneralEntry.olean"):
            os.makedirs(os.path.dirname(os.path.join(fake, p)), exist_ok=True)
            open(os.path.join(fake, p), "w").write("x\n")
        env = {k: v for k, v in os.environ.items() if k not in ("BOX_CERT_DIR", "BOX_LEAN_PATH", "OUT")}
        r = subprocess.run(["bash", bx], capture_output=True, text=True,
                           env=dict(env, BOX_SET=name, C4_BRIDGE=fake, LEAN4EXPORT="/nonexistent"))
    finally:
        shutil.rmtree(fake)
    if rdir:
        res["certs-text"] = (c == 0 and o.strip() == os.path.join(ROOT, "audit/bridge/certify", rdir) and not bad
                             and f"are in the repository, at audit/bridge/certify/{rdir}/LeanCodegenEntryCertificate/<F>.lean" in pdoc
                             and "Restoring them validates nothing against the current pipeline" in pdoc
                             and "not in the repository" not in pdoc
                             # box-export.sh's default BOX_CERT_DIR is the directory: it stops at BOX_LEAN_PATH next
                             and r.returncode != 0 and "set BOX_LEAN_PATH" in r.stderr and "set BOX_CERT_DIR" not in r.stdout + r.stderr)
    else:
        res["certs-text"] = (c == 1 and "its certificate files are not in the repository" in o and not bad
                             and "are not in the repository" in pdoc
                             and r.returncode == 1 and "set BOX_CERT_DIR (rowgen.py cert-dir: none in the repository)" in r.stdout)
    info["certs-text"] = (c, o[-200:], bad, r.stdout[-200:], r.stderr[-200:])
    tmp = tempfile.mkdtemp(prefix="check_asmbridge_t4.")
    try:
        if rdir:
            # the files of the directory are checked at every generation: a copy with one changed byte, without
            # one file, with an extra file
            src_certs = os.path.join(ROOT, "audit/bridge/certify", rdir)
            outs = {}
            for key in ("same", "byte", "missing", "extra"):
                cd = os.path.join(tmp, f"certs-{key}")
                shutil.copytree(src_certs, cd)
                lc = os.path.join(cd, "LeanCodegenEntryCertificate")
                first = sorted(os.listdir(lc))[0]
                if key == "byte":
                    open(os.path.join(lc, first), "a").write(" ")
                elif key == "missing":
                    os.remove(os.path.join(lc, first))
                elif key == "extra":
                    shutil.copy(os.path.join(lc, first), os.path.join(lc, "LeanCodegenTest_2e_NoSuchRow.lean"))
                cenv = {"ROWGEN_SET": name, "ROWGEN_SET_CERTS": cd}
                outs[key] = (run(["box-rows"], cenv), run(["regen-check", "--work", os.path.join(tmp, f"w-{key}")], cenv), first)
            word = {"byte": "DIFFERS", "missing": "MISSING", "extra": "EXTRA"}
            res["certs-check"] = (outs["same"][0][0] == 0 and outs["same"][1][0] == 0
                                  and all(outs[k][0][0] == 1 and outs[k][1][0] == 1
                                          and f"rowgen: set {name}: the certificate files of " in outs[k][0][1]
                                          and (f"LeanCodegenTest_2e_NoSuchRow.lean: EXTRA" if k == "extra" else f"{outs[k][2]}: {word[k]}") in outs[k][0][1]
                                          and word[k] in outs[k][1][1] for k in word))
            info["certs-check"] = {k: (v[0][0], v[1][0], v[0][1][-200:]) for k, v in outs.items()}
        d = os.path.join(tmp, "byte")
        for sub in ("rows", "release", "at") + tuple(T4_SETS):
            shutil.copytree(os.path.join(PARAMS, sub), os.path.join(d, sub))
        f = os.path.join(d, name, "release", f"ReleaseRow_{ms[0]}.v")
        open(f, "w").write(open(f).read().replace("Qed.", "Qed. ", 1))
        c, o = run(["regen-check", d])
        res["byte"] = c == 1 and f"{name}/release/ReleaseRow_{ms[0]}.v" in o
        # a row without an entry certificate (its quarter's line, else measure/t4-entry.txt), a row measure/t4.txt
        # does not give, a row of another set's quarter
        nc = sorted(nocert)[0] if nocert else None
        tags = {f[2]: f[13] for f in (ln.rstrip("\n").split("\t") for ln in open(src)) if len(f) == 14 and f[0] == q}
        mod = lines[0].split()[0]
        oq = [(n2, q2) for n2, q2 in T4_SETS.items() if q2 != q][0]
        other = [ln for ln in open(os.path.join(PARAMS, "rowgen", oq[0], "entries.txt")) if ln.strip() and not ln.startswith("#")][0]
        for key, fn in (("nocert", nc), ("nosource", "sampleNoSuch"), ("quarter", None)):
            e = os.path.join(tmp, f"{key}.txt")
            if fn is None and key == "nocert":  # no line of the quarter puts a row out of the fragment: t4-entry.txt
                fn, k = lines[0].split()[1], 0
                xs = os.path.join(tmp, "entry.txt")
                out = []
                for ln in open(esrc):
                    x = ln.rstrip("\n").split("\t")
                    if len(x) == 8 and x[0] == q and x[1] == fn:
                        x[6], k = "1/" + x[6].split("/", 1)[1], k + 1
                        ln = "\t".join(x) + "\n"
                    out.append(ln)
                open(xs, "w").write("".join(out))
                c, o = run(["rows"], {"ROWGEN_SOURCE_ENTRY": xs})
                res[key] = (k == 1 and c == 1 and f"row {ms[0]} of " in o and "is not a composed row of" in o
                            and f"no line of it with both consumers at exit 0" in o)
                info[key] = o[-300:]
                continue
            if key == "quarter":
                open(e, "w").write("".join(lines) + other)
            else:
                sx = tags.get(fn, "certify99_sampleNoSuchWrap").split("Wrap_")[0].split("Wrap")[0]
                open(e, "w").write("".join(lines) + f"{mod} {mod}.{fn} BridgeCertifyEntry.{sx[0].upper() + sx[1:]} call() 0\n")
            env = {"ROWGEN_ENTRIES": e}
            if key == "nocert" and any(x.rsplit(".", 1)[-1] == fn for x in eok):
                # measure/t4-entry.txt gives the row an entry certificate (each of the quarter's rows not in
                # the fragment has one of the calls form): without its lines there, the quarter's line puts it out
                xs = os.path.join(tmp, "entry-without.txt")
                open(xs, "w").write("".join(ln for ln in open(esrc) if not (
                    len(ln.split("\t")) == 8 and ln.split("\t")[0] == q and ln.split("\t")[1].rsplit(".", 1)[-1] == fn)))
                env["ROWGEN_SOURCE_ENTRY"] = xs
            c, o = run(["rows"], env)
            res[key] = (c == 1 and "is not a composed row of" in o
                        and (f"no entry certificate ({fn} is not in the fragment)" in o if key == "nocert" else
                             f"its quarter is {oq[1]}, not the set's {q}" in o if key == "quarter" else "no row of it has the tag" in o))
            info[key] = o[-300:]
        # a set t4 row whose line of measure/t4.txt has one status column changed (c5 not covered)
        sm = os.path.join(tmp, "status.txt")
        mt = lines[0].split()[1].rsplit(".", 1)[-1]
        out, k = [], 0
        for ln in open(src):
            f = ln.rstrip("\n").split("\t")
            if len(f) == 14 and f[0] == q and f[2] == mt and f[7] == "covered":
                f[7], k = "-", k + 1
                ln = "\t".join(f) + "\n"
            out.append(ln)
        open(sm, "w").write("".join(out))
        c, o = run(["rows"], {"ROWGEN_SOURCE": sm})
        res["status"] = k >= 1 and c == 1 and f"row {ms[0]} of " in o and "c5 -, frontend ok" in o
        info["status"] = (k, o[-300:])
        # a qualifying row of measure/t4.txt that the set lacks: a note, exit 0
        e, t = os.path.join(tmp, "less.txt"), os.path.join(tmp, "lessrows.txt")
        open(e, "w").write("".join(lines[1:]))
        open(t, "w").write("".join(ln for ln in open(os.path.join(PARAMS, "rowgen", name, "rows.txt")) if not ln.startswith(ms[0] + " ")))
        lenv = {"ROWGEN_SET": name, "ROWGEN_ENTRIES": e, "ROWGEN_TABLE": t}
        c0, o0 = run(["regen", os.path.join(tmp, "less")], lenv)
        c, o = run(["regen-check", "--work", os.path.join(tmp, "lw"), os.path.join(tmp, "less")], lenv)
        res["note"] = (c0 == 0 and c == 0 and "composed with an entry certificate, not in the set (no recorded line yet): certify" in o
                       and ms[0].split("_", 1)[1] in o)
        info["note"] = o[-300:]
        # check-t4.sh: the overlay and step 1, then at a copy of the tree with one changed byte
        sh = os.path.join(PARAMS, "check-t4.sh")
        snap = os.path.join(tmp, "snap")
        for sub in ("pinned", "include", "c4", "compose"):
            os.makedirs(os.path.join(snap, sub))
        r = subprocess.run(["bash", sh, "/nonexistent", os.path.join(tmp, "ct"), snap, "ab"], capture_output=True, text=True,
                           env=dict(os.environ, CHECK_T4_STOP="1", ROWGEN_SET=name))
        res["check-t4"] = (r.returncode == 0 and f"check-t4: overlay: params/rows/ and params/release/ (but ReleaseMake.v) = params/{name}/rows/, params/{name}/release/ (diff -r: 0 lines)" in r.stdout
                           and "check-t4: ok, step 1 only (CHECK_T4_STOP)" in r.stdout and re.search(r"^check-t4: rowgen: regenerate, diff: 0 lines", r.stdout, re.M))
        info["check-t4"] = r.stdout[-400:]
        cp = os.path.join(tmp, "copy")
        os.makedirs(cp)
        # the tree's audit/ as check-t4.sh copies it (tracked and untracked, not ignored files), no git
        top = subprocess.run(["git", "-C", ROOT, "rev-parse", "--show-toplevel"], capture_output=True, text=True).stdout.strip()
        fl = subprocess.run(["git", "-C", ROOT, "ls-files", "-z", "--cached", "--others", "--exclude-standard", "audit"],
                            capture_output=True)
        if top and os.path.realpath(top) == os.path.realpath(ROOT) and fl.returncode == 0 and fl.stdout:
            subprocess.run(f"tar --null -T - -cf - | tar -xf - -C '{cp}'", shell=True, input=fl.stdout, cwd=ROOT, check=True)
        else:
            shutil.copytree(os.path.join(ROOT, "audit"), os.path.join(cp, "audit"), symlinks=True)
        f = os.path.join(cp, f"audit/bridge/certify/params/{name}/rows", sorted(os.listdir(os.path.join(t4p, "rows")))[0])
        open(f, "w").write(open(f).read().replace("Qed.", "Qed. ", 1))
        r = subprocess.run(["bash", os.path.join(cp, "audit/bridge/certify/params/check-t4.sh"), "/nonexistent", os.path.join(tmp, "ct2"), snap, "ab"],
                           capture_output=True, text=True, env=dict(os.environ, CHECK_T4_STOP="1", ROWGEN_SET=name))
        res["check-t4-byte"] = r.returncode == 1 and f"check-t4: FAIL rowgen.py regen-check (set {name})" in r.stdout
        info["check-t4-byte"] = r.stdout[-300:]
    finally:
        shutil.rmtree(tmp)
    check(f"t4-set {name}", all(res.values()), {k: (v, info.get(k)) for k, v in res.items() if not v})


if __name__ == "__main__":
    sys.exit(main())
