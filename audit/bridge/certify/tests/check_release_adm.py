#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regression of the release record's admitted-call form (release.py;
no Lean, no Rocq):

    python3 audit/bridge/certify/tests/check_release_adm.py <work directory>

A row whose E_rn reaches an external function takes c5.sh's C5_ADM=1 form (its table adm of
admitted externals and FrontendEntry.entry_compiled_at).  This check runs c5.sh's own text for
such a row (the Entry heredoc as tests/check_c5chain.py runs it, with compile_row and c4.py
stubbed, then the admitted-call Compiled heredoc) at the first row of tests/check_release.py's
scratch tree, puts the two files in that tree in place of the plain ones (fabricated .vo, .glob
and Print Assumptions logs, check_release.py's fixtures), and checks that:

- release.py's expected statements of the admitted-call form (expected_statement_adm) are the
  statements of c5.sh's Entry file, at no numeral and at the general numeral form (2^63 and the
  maximal UInt64), and the plain ones those of c5.sh's plain file; c5.sh's Entry file defines adm
  as ADM_DEF;
- the record reads the row as the admitted-call form: its Rocq checks kernel-checked in that
  form, its conditional theorem FrontendEntry.entry_compiled_at at EntryX.adm checked, the three
  premises rows_ok, adm_rows and adm_rename among the open premises of the assembly theorem
  ("every premise discharged" never), and the other two rows of the tree in the plain form;
- --generate writes Release<rowid>.v (release_text_adm: entry_compiled_at applied at adm, the
  five lemmas and the six hypotheses runs, rows_ok, adm_rows, adm_rename, compiles) and the
  satisfiability Sat<rowid>.v (`<tag>_adm_big : EntryX.adm = BIG_A`, and `<tag>_adm_sat`:
  the statement of big_nat_satisfiable at EntryX.adm, proved by rewriting with <tag>_adm_big
  and FrontendTable.big_nat_satisfiable, one kernel check), each with its line in rows.txt (the
  Sat line names <tag>_adm_sat);
- --apply with both compiled (fabricated) checks the application and reads the three premises
  as satisfiable by <tag>_adm_sat at the compiled FrontendTable.big_nat_satisfiable of the row
  compose itself (--witness = --bridge; witness_dir at the row tree: the real
  compose/FrontendTable.v with its .vo, .glob and Print Assumptions log compiled into the row
  compose, Frontend.<P> in c4, as generate.py --frontend's frontend.sh leaves it);
  with Sat<rowid>.v not compiled (its .out an error), the row stays checked and the
  three premises have no witness; with --witness another compose work directory than the row's
  (a fresh witness, but not the Bridge.FrontendTable that the Sat file loads), no witness either;
  at a copy of FrontendTable.v whose big_A differs or whose big_nat_satisfiable is Admitted, the
  textual check adm_witness_text refuses (the refusals of the compiled witness:
  tests/check_release_witness.py);
- BIG_A is the literal that FrontendTable.v's sig_big_nat, big_nat_ef and big_A unfold to;
- refusals: a Compiled file without the adm_rows premise (not checked), an Entry file with
  another adm definition and one with the plain noext statement under ADM_DEF (INCONSISTENT,
  exit 2), the plain release text in place of the admitted-call one (application fails, exit 3);
- rows.py's APPLICATION reads the admitted-call application as checked;
- the global PREMISES.md.in anchors of release.py (`(compiles : Compiler.transf_clight_program`,
  `tp runs`) each still name one line.

The Rocq side (Release<rowid>.v and Sat<rowid>.v compiled at a row of that form) is a separate
Rocq run, not this check.  Exit 1 with the failures.
"""

import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_c5chain as cc  # noqa: E402
import check_release as cr  # noqa: E402

spec = importlib.util.spec_from_file_location("release_adm_test", cr.RELEASE)
rel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rel)

failures = []


def ok(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + ("" if cond else f": {detail}"))
    if not cond:
        failures.append(name)


def compiled_block(c5):
    """c5.sh's admitted-call Compiled heredoc: from its `if [ -n "$adm_form" ]` to the `fi`."""
    lines = c5.split("\n")
    heads = [i for i, l in enumerate(lines) if l == 'if [ -n "$adm_form" ]; then'
             and i + 1 < len(lines) and lines[i + 1] == 'cat > "$work/Compiled$rowid.v" <<EOV']
    if len(heads) != 1:
        raise SystemExit(f"c5.sh has {len(heads)} admitted-call Compiled heredocs, not one")
    ends = [i for i, l in enumerate(lines) if i > heads[0] and l == "fi"]
    return "\n".join(lines[heads[0]:ends[0] + 1]) + "\n"


def render(row, adm, values):
    """c5.sh's Entry and Compiled files for `row` (x, f, const, word): (Entry text, Compiled text)."""
    c5 = open(cc.C5, encoding="utf-8").read()
    x, f = row["x"], row["f"]
    fid = re.sub(r"[^A-Za-z0-9_]", "_", f)
    rowid = x + "_" + fid
    with tempfile.TemporaryDirectory() as work:
        env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "x": x, "f": f, "fid": fid, "rowid": rowid,
               "lower": x[0].lower() + x[1:], "const": row["const"], "entry": row["const"].replace(".", "_"),
               "word": row["word"], "work": work, "table": "audit/bridge/certify/entries.txt", "p": "c5 " + x + " " + f}
        if adm:
            env["C5_ADM"] = "1"
            with open(os.path.join(work, "Num" + rowid + ".out"), "w") as h:
                h.write(cc.num_out(values, "one"))
        script = ("set -eu\nfail=0\ncompile_row() { return 0; }\npython3() { return 2; }\n"
                  + cc.generator(c5) + (compiled_block(c5) if adm else ""))
        r = subprocess.run(["sh", "-c", script], env=env, cwd=work, capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"c5.sh's text fails ({r.returncode}): {(r.stdout + r.stderr)[-600:]}")
        texts = []
        for kind in ("Entry", "Compiled"):
            p = os.path.join(work, kind + rowid + ".v")
            texts.append(open(p, encoding="utf-8").read() if os.path.isfile(p) else None)
        return texts


def adm_ids():
    """Row 1 of check_release.py's scratch tree, the admitted-call row: (row, x, rowid, tag)."""
    m, f, const, _, word = cr.ROWS[0]
    x, rowid, tag = cr.ids(f, const)
    return {"module": m, "function": f, "const": const, "word": word, "value": int(word)}, x, rowid, tag


def adm_files():
    """c5.sh's C5_ADM=1 Entry and Compiled files of row 1: (Entry text, Compiled text)."""
    row1, x, _, _ = adm_ids()
    return render({"x": x, "f": row1["function"], "const": row1["const"], "word": row1["word"]}, True, [])


def adm_tree(work, name, entry=None, compiled=None):
    """check_release.py's scratch tree work/name with row 1 in the admitted-call form (fabricated
    .vo, .glob and Print Assumptions logs)."""
    _, x, rowid, tag = adm_ids()
    if entry is None or compiled is None:
        e1, c1 = adm_files()
        entry, compiled = entry if entry is not None else e1, compiled if compiled is not None else c1
    r = f"{work}/{name}"
    t0 = cr.tree(r)
    c4 = f"{r}/c4"
    cr.rocq(f"{c4}/Entry{rowid}.v", f"Frontend.Entry{rowid}",
            ["Stdlib.Strings.String", "Frontend.FrontendEntry", f"Frontend.Compare{x}", "Bridge.ImportStep"], entry, t0 + 1)
    cr.rocq(f"{c4}/Compiled{rowid}.v", f"Frontend.Compiled{rowid}",
            ["compcert.driver.Compiler", "Bridge.EvalExpr", "Frontend.FrontendEntry", f"Frontend.Compare{x}",
             f"Frontend.Entry{rowid}"], compiled, t0 + 3)
    cr.pa(c4, f"Compiled{rowid}", f"{tag}_entry_compiled", t0 + 3, cr.ALLOWED + cr.COMPILER)
    return r


def compile_sat(where, t=1_800_000_020, out_text="", axioms=cr.ALLOWED):
    """What run.sh release does for Sat<rowid>.v of row 1 in `where`, fabricated: the .vo and .glob (the
    libraries it loads: Frontend.Entry<rowid> and, Bridge.Satisfiable and Bridge.FrontendTable),
    and the PA_ files of <tag>_adm_sat (`axioms`: big_nat_satisfiable's, from the allow-list)."""
    _, _, rowid, tag = adm_ids()
    v = f"{where}/Sat{rowid}.v"
    cr.rocq(v, f"Release.Sat{rowid}", ["Stdlib.Strings.String", "compcert.common.Errors", f"Frontend.Entry{rowid}",
                                       "Bridge.Satisfiable", "Bridge.FrontendTable"], open(v).read(), t)
    cr.write(f"{where}/Sat{rowid}.out", out_text, t)
    key = f"Sat{rowid}_{tag}_adm_sat"
    cr.write(f"{where}/PA_{key}.v", f"Require Release.Sat{rowid}.\nCheck Release.Sat{rowid}.{tag}_adm_sat.\n"
             f"Print Assumptions Release.Sat{rowid}.{tag}_adm_sat.\n", t)
    cr.write(f"{where}/PA_{key}.log", f"Sat{rowid}.{tag}_adm_sat\n     : forall inits : list string,\n"
             "       exists ES : string -> AST.signature -> Events.extcall_sem, goal\n\nAxioms:\n" + axioms, t + 1)
    cr.write(f"{where}/LOC_{key}.log", "", t + 1)


WITNESS_KEY = "FrontendTable_big_nat_satisfiable"


def witness_dir(base, t=1_799_999_950, axioms=cr.ALLOWED, source=None, row=None):
    """A fabricated compose work directory with FrontendTable.v compiled, as
    generate.py --frontend's frontend.sh leaves the row compose: FrontendTable.v (the real
    compose/FrontendTable.v, or `source`) with its .vo and .glob (DIGEST, module Bridge.FrontendTable, its
    libraries), the libraries it loads (Bridge.Satisfiable and Bridge.ImportStep in the directory;
    Frontend.Transport in the Frontend directory; HelperExports.ExportWrapOfWrap in ../helper-exports; the
    toolchain's of check_release.py's tree), pa_check's PA_FrontendTable_big_nat_satisfiable.v and its
    log/PA_ and log/LOC_ logs (`axioms`), and the allow-list base/witness-trusted.txt (check_release.py's
    ALLOWED): (directory, allow-list).  With `row` None the directory is base/build/compose, its own
    Bridge.ImportStep (whose Lean Import reads out/step.ndjson) in it and Frontend in base/build/c4;
    at a row tree `row` (check_release.py's tree) it is that tree's row compose row/certify/compose, at
    its Bridge.ImportStep, with Frontend in row/c4."""
    if row is None:
        up, fe = f"{base}/build", f"{base}/build/c4"
        w = f"{up}/compose"
        shutil.rmtree(up, ignore_errors=True)
        cr.write(f"{w}/out/step.ndjson", "{}\n", t - 20)
        cr.rocq(f"{w}/ImportStep.v", "Bridge.ImportStep", ["LeanImport.Lean"],
                'From LeanImport Require Import Lean.\n\nLean Import "out/step.ndjson" 1 5.\n', t - 15)
    else:
        up, fe = f"{row}/certify", f"{row}/c4"
        w = f"{up}/compose"
    cr.rocq(f"{w}/Satisfiable.v", "Bridge.Satisfiable", ["compcert.common.Errors", "Bridge.ImportStep"],
            "Definition row_at := 0.\n", t - 14)
    cr.rocq(f"{fe}/Transport.v", "Frontend.Transport", ["Bridge.ImportStep", "compcert.lib.Coqlib"],
            "Definition row_ok := 0.\n", t - 13)
    cr.rocq(f"{up}/helper-exports/ExportWrapOfWrap.v", "HelperExports.ExportWrapOfWrap", ["compcert.common.Errors"],
            "Definition prog := 0.\n", t - 13)
    text = source if source is not None else open(rel.FRONTEND_TABLE, encoding="utf-8").read()
    cr.rocq(f"{w}/FrontendTable.v", "Bridge.FrontendTable",
            ["Stdlib.Strings.String", "compcert.driver.Compiler", "Bridge.Satisfiable", "Frontend.Transport",
             "HelperExports.ExportWrapOfWrap"], text, t)
    q = "Bridge.FrontendTable.big_nat_satisfiable"
    cr.write(f"{w}/PA_{WITNESS_KEY}.v", f"Require Bridge.FrontendTable.\nCheck {q}.\nPrint Assumptions {q}.\n", t + 1)
    cr.write(f"{w}/log/PA_{WITNESS_KEY}.log", "FrontendTable.big_nat_satisfiable\n     : forall inits : list string,\n"
             "       exists ES : string -> signature -> extcall_sem, goal\n\nAxioms:\n" + axioms, t + 2)
    cr.write(f"{w}/log/LOC_{WITNESS_KEY}.log", "", t + 2)
    allow = f"{base}/witness-trusted.txt"
    cr.write(allow, "# the compose list\n" + cr.ALLOWED, t - 100)
    return w, allow


def apply_witness(r, wdir=None, allow=None):
    """release.py --apply on the tree r, with --witness wdir (and --witness-trusted allow) when given."""
    return cr.run(r, extra=["--apply", f"{r}/release"] + (["--witness", wdir] if wdir else [])
                  + (["--witness-trusted", allow] if allow else []))


def statements(name, text, row, adm):
    _, x, rowid, tag = rel.row_ids(row)
    lem = rel.lemmas_of(text)
    bad = []
    for p in rel.PREMISES + ["word"]:
        want = (f"FrontendEntry.entry_word entry = Integers.Int.repr {rel.rocq_int(row['value'])}" if p == "word" else
                (rel.expected_statement_adm if adm else rel.expected_statement)(p, x))
        got = lem.get(f"{tag}_{p}")
        if not got or got[1] != want or got[2] != "Qed":
            bad.append(f"{tag}_{p}: {got and got[1]!r}, want {want!r}")
    ok(f"{name}: release.py's expected statements are c5.sh's", not bad, "; ".join(bad))
    ok(f"{name}: adm_form is {adm}", rel.adm_form(text, x, "Entry.v") is adm)


def main():
    work = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "build/bridge/certify/tests/release-adm")
    os.makedirs(work, exist_ok=True)

    # 1. statements at c5.sh's own text (check_c5chain's row: Random.sample00)
    row0 = {"module": "LeanCodegenTest.Corpus.Random", "function": cc.ROW["f"], "const": cc.ROW["const"],
            "word": cc.ROW["word"], "value": int(cc.ROW["word"])}
    for name, adm, values in (("plain", False, None), ("C5_ADM=1, no numeral", True, []),
                              ("C5_ADM=1, 2^63 and the maximal numeral", True, [cc.P63, cc.MAX])):
        entry, compiled = render(cc.ROW, adm, values)
        statements(name, entry, row0, adm)
        if adm:
            flat = rel.squash(compiled)
            ok(f"{name}: c5.sh's Compiled file states adm_statement", rel.adm_statement(row0) in flat, flat[:400])

    # 2. the record on check_release.py's scratch tree, its row 1 in the admitted-call form
    row1, x, rowid, tag = adm_ids()
    entry1, compiled1 = adm_files()

    def line1(out):
        got = [ln for ln in out.splitlines() if ln.startswith("release row 1 ")]
        return got[0] if got else ""

    def summary(out):
        got = [ln for ln in out.splitlines() if ln.startswith("# release (")]
        return got[0] if got else ""

    r = adm_tree(work, "adm", entry1, compiled1)
    rc, out = cr.run(r)
    l1 = line1(out)
    ok("adm: exit 0", rc == 0, out[-800:])
    ok("adm: row 1 checked in the admitted-call form",
       l1.startswith("release row 1 Certify1_f (M.A M.A.f, 20): conditional theorem checked; ")
       and f"kernel-checked in the admitted-call form at Entry{rowid}.adm (" in l1
       and f"conditional theorem: Compiled{rowid}.{tag}_entry_compiled (FrontendEntry.entry_compiled_at at Entry{rowid}.adm and "
           f"the five Rocq checks; premises Box Runs, rows_ok, adm_rows, adm_rename and the compilation equation) checked" in l1, l1)
    ok("adm: the three premises on rows are open premises of the assembly theorem",
       l1.endswith("assembly theorem: conditional: open premises: Box Runs, the compilation equation, rows_ok, adm_rows "
                   "and adm_rename (satisfiability not checked: no --apply)"), l1[-300:])
    ok("adm: rows 2 and 3 in the plain form",
       all("(FrontendEntry.entry_compiled at the five Rocq checks) checked" in ln and "admitted-call" not in ln
           for ln in out.splitlines() if ln.startswith(("release row 2 ", "release row 3 "))), out[-1200:])
    s = summary(out)
    ok("adm: the summary names the admitted-call row", "assembly theorem with every premise discharged: 0 of 3" in s
       and s.endswith("; admitted-call form (FrontendEntry.entry_compiled_at at Entry<rowid>.adm; its premises rows_ok, "
                      "adm_rows and adm_rename on the list rows stay hypotheses as well): 1 of 3: #1; their satisfiability "
                      "(Sat<rowid>.<tag>_adm_sat: the compiled FrontendTable.big_nat_satisfiable of --witness, the row compose, "
                      "applied at Entry<rowid>.adm in one kernel-checked theorem): not checked (no --apply)"), s[-500:])
    rc_p, out_p = cr.run(cr.tree(f"{work}/plain") and f"{work}/plain")
    ok("plain tree: no admitted-call clause", rc_p == 0 and "admitted-call" not in out_p and "adm_" not in out_p, out_p[-600:])

    rc, out = cr.generate(r)
    d = f"{r}/release"
    names = open(f"{d}/rows.txt").read() if os.path.exists(f"{d}/rows.txt") else ""
    ok("adm --generate: Release and Sat files with their rows.txt lines",
       rc == 0 and names.splitlines()[:2] == [f"Release{rowid} {tag}_release", f"Sat{rowid} {tag}_adm_sat"]
       and len(names.splitlines()) == 4, out + names)
    rtext = open(f"{d}/Release{rowid}.v").read() if os.path.exists(f"{d}/Release{rowid}.v") else ""
    flat = rel.squash(rtext)
    five = " ".join(f"Entry{rowid}.{tag}_{p}" for p in rel.PREMISES)
    ok("adm --generate: the release text is entry_compiled_at at adm, the five lemmas and the six hypotheses",
       rtext == rel.release_text_adm(row1)
       and f"FrontendEntry.entry_compiled_at Entry{rowid}.entry Compare{x}.E_all Compare{x}.E_rn Compare{x}.E "
           f"Compare{x}.rn_pairs Compare{x}.rn_pairs tp Entry{rowid}.adm rows runs {five} rows_ok adm_rows adm_rename compiles)" in flat
       and f"(adm_rows : incl Entry{rowid}.adm (map fst rows))" in flat
       and "(rows_ok : forall p q, Forall (Frontend.Transport.row_ok p q) rows)" in flat
       and f"(adm_rename : Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build Compare{x}.rn_pairs nil)) "
           f"(fun ef => In ef Entry{rowid}.adm))" in flat
       and not re.search(rel.NOT_PROVED, rel.uncommented(rtext)), rtext)
    stext = open(f"{d}/Sat{rowid}.v").read() if os.path.exists(f"{d}/Sat{rowid}.v") else ""
    ok("adm --generate: the satisfiability link states Entry.adm = BIG_A",
       stext == rel.sat_text(row1)
       and "From Stdlib Require Import String List.\n" in stext
       and f"Lemma {tag}_adm_big : Entry{rowid}.adm = {rel.BIG_A}. Proof. vm_compute. reflexivity. Qed." in rel.squash(stext), stext)
    # <tag>_adm_sat states big_nat_satisfiable (BIG_SAT, the reviewed statement) at Entry.adm, the
    # names qualified, and is proved by big_nat_satisfiable through <tag>_adm_big, in the same file
    joined = rel.BIG_SAT
    for a, b in ((r"\bextcall_properties\b", "Events.extcall_properties"), (r"\bextcall_sem\b", "Events.extcall_sem"),
                 (r"\bsignature\b", "AST.signature"), (r"\bbig_rows\b", "Bridge.FrontendTable.big_rows"),
                 (r"\bbig_A\b", f"Entry{rowid}.adm")):
        joined = re.sub(a, b, joined)
    got = rel.lemmas_of(stext).get(f"{tag}_adm_sat")
    ok("adm --generate: <tag>_adm_sat is big_nat_satisfiable's statement at Entry.adm, Qed",
       got is not None and got[1] == joined and got[2] == "Qed"
       and "Require Bridge.Satisfiable Bridge.FrontendTable.\n" in stext
       and f"Proof. rewrite {tag}_adm_big. exact Bridge.FrontendTable.big_nat_satisfiable. Qed." in rel.squash(stext)
       and not re.search(rel.NOT_PROVED, rel.uncommented(stext)), f"{got!r} want {joined!r}")

    cr.compile_release(r)
    wdir, allow = witness_dir(r, row=r)
    compile_sat(d)
    rc, out = apply_witness(r, wdir, allow)
    l1 = line1(out)
    ok("adm --apply: exit 0, the application checked", rc == 0 and
       f"application: Release.Release{rowid}.{tag}_release (FrontendEntry.entry_compiled_at at Entry{rowid}.adm and "
       f"{', '.join(f'{tag}_{p}' for p in rel.PREMISES)} of Entry{rowid}.v; hypotheses runs (Box Bridge.ImportStep."
       f"BridgeCertifyEntry_Certify1_f_Runs, bound to BridgeCertifyEntry.Certify1_f_runs), rows_ok, adm_rows, adm_rename "
       f"and compiles only) checked" in l1, out[-1500:])
    ok("adm --apply: the three premises satisfiable at the compiled big_nat_satisfiable",
       re.search(r"assembly theorem: conditional: open premises: Box Runs, the compilation equation, rows_ok, adm_rows and "
                 r"adm_rename \(satisfiable: Release\.Sat\S+_adm_sat \(Qed: FrontendTable\.big_nat_satisfiable rewritten by "
                 r"\S+_adm_big, Entry\S+\.adm = big_A, in one kernel-checked theorem at the row compose's one "
                 r"Bridge\.ImportStep; its \.vo not older than its \d+ inputs, Bridge\.FrontendTable of --witness among them; "
                 r"2 assumptions recomputed from \S+/PA_Sat\S+_adm_sat\.log, 0 outside the current allow-list .*\) at the "
                 r"compiled witness \(compiled: Bridge\.FrontendTable\.big_nat_satisfiable of \S+/certify/compose/FrontendTable\.v "
                 r"\(sha256 [0-9a-f]{16}, the reviewed source\), its \.vo not older than its \d+ inputs; 2 assumptions recomputed "
                 r"from \S+/log/PA_FrontendTable_big_nat_satisfiable\.log, 0 outside the current allow-list .*; textual: "
                 r"audit/bridge/compose/FrontendTable\.v:\d+, :\d+, :\d+ \(sig_big_nat, big_nat_ef, big_A\), "
                 r"big_nat_satisfiable :\d+\): one semantics ES .* meets rows_ok, adm_rows and adm_rename at Entry\S+\.adm, "
                 r"each stated over it \(Satisfiable\.row_at, rename_at\), at big_rows\)$", l1) is not None, l1[-900:])
    ok("adm --apply: the summary counts the witness and names it",
       re.search(r": 1 of 3: #1 \(the witness: compiled: Bridge\.FrontendTable\.big_nat_satisfiable of .*; textual: .*\)$",
                 summary(out)) is not None, summary(out)[-600:])
    rows_spec = importlib.util.spec_from_file_location("rows_adm_test", os.path.join(HERE, "..", "rows.py"))
    rows = importlib.util.module_from_spec(rows_spec)
    rows_spec.loader.exec_module(rows)
    app = re.search(r"; application: (.*?); assembly theorem: ", l1)
    m_ = rows.APPLICATION.match(app.group(1)) if app else None
    ok("adm --apply: rows.py reads the admitted-call application as checked", m_ is not None and m_.group(1) == "checked",
       app.group(1)[:300] if app else l1[:300])

    # --witness another compose work directory (a fresh witness, not the row compose whose
    # Bridge.FrontendTable the Sat file loads): no witness at the row
    other, other_allow = witness_dir(f"{work}/witness-other")
    rc, out = apply_witness(r, other, other_allow)
    l1 = line1(out)
    ok("adm --apply, --witness not the row compose: the row checked, no witness", rc == 0
       and "conditional theorem checked;" in l1 and f"(no satisfiability witness: --witness {other} is not the row compose " in l1
       and re.search(r": 0 of 3 \(the witness: compiled: ", summary(out)) is not None, l1[-400:] + summary(out)[-200:])

    r2 = adm_tree(work, "adm-nosat", entry1, compiled1)
    cr.generate(r2)
    cr.compile_release(r2)
    wdir, allow = witness_dir(r2, row=r2)
    sat = f"{r2}/release/Sat{rowid}.v"
    os.utime(sat, (1_800_000_030, 1_800_000_030))
    cr.write(f"{r2}/release/Sat{rowid}.out", f'File "./Sat{rowid}.v", line 14, characters 20-31:\nError: Unable to unify\n',
             1_800_000_031)
    rc, out = apply_witness(r2, wdir, allow)
    l1 = line1(out)
    ok("adm, Sat not compiled: the row checked, no witness", rc == 0 and "conditional theorem checked;" in l1 and
       l1.endswith(f"(no satisfiability witness at this table: Release.Sat{rowid}.{tag}_adm_sat does not compile "
                   f"(Entry{rowid}.adm is not FrontendTable.big_A, or Bridge.FrontendTable is not at the row's "
                   f"Bridge.ImportStep; Sat{rowid}.v:14: Unable to unify))")
       and re.search(r": 0 of 3 \(the witness: compiled: ", summary(out)) is not None, l1[-400:] + summary(out)[-200:])

    # 3. the witness: BIG_A unfolds from FrontendTable.v's definitions; the textual check refuses other texts
    defs = {m_.group(1): m_.group(2) for m_ in (re.match(r"Definition (\w+) : [^:]+ := (.*)\.$", d_) for d_ in rel.BIG_DEFS)}
    lit = defs["big_A"].replace("big_nat_ef", defs["big_nat_ef"]).replace("sig_big_nat", "(" + defs["sig_big_nat"] + ")")
    lit = re.sub(r"\b(EF_external|mksignature|Xlong|Xptr|cc_default)\b", r"AST.\1", lit)
    ok("BIG_A is the unfolding of sig_big_nat, big_nat_ef and big_A", lit == rel.BIG_A, f"{lit!r} != {rel.BIG_A!r}")
    w_ok, w_text = rel.adm_witness_text()
    ok("adm_witness_text (textual) at compose/FrontendTable.v", w_ok, w_text)
    table = open(rel.FRONTEND_TABLE, encoding="utf-8").read()
    with tempfile.TemporaryDirectory() as t:
        p = os.path.join(t, "FrontendTable.v")
        for what, a, b in (("big_A of two entries", rel.BIG_DEFS[2], rel.BIG_DEFS[2].replace(":: nil.", ":: big_nat_ef :: nil.")),
                           ("big_nat_satisfiable Admitted", None, None),
                           ("another statement", "/\\ big_A <> nil /\\", "/\\")):
            if a is None:
                i = table.index("Theorem big_nat_satisfiable")
                j = table.index("Qed.", i)
                text = table[:j] + "Admitted." + table[j + 4:]
            else:
                if a not in table:
                    ok(f"adm_witness_text refuses {what}", False, f"{a!r} not in FrontendTable.v")
                    continue
                text = table.replace(a, b, 1)
            open(p, "w", encoding="utf-8").write(text)
            ok(f"adm_witness_text refuses {what}", not rel.adm_witness_text(p)[0], rel.adm_witness_text(p)[1])

    # 4. refusals
    no_inc = compiled1.replace(f"  incl Entry{rowid}.adm (map fst rows) ->\n", "")
    r3 = adm_tree(work, "adm-noinc", entry1, no_inc)
    rc, out = cr.run(r3)
    ok("adm, no adm_rows premise: the conditional theorem not checked", rc == 1 and
       "does not state c5.sh's admitted-call theorem" in line1(out), line1(out)[:600])
    other = entry1.replace("Eval vm_compute in TransportCheck.reach_ext", "Eval lazy in TransportCheck.reach_ext")
    rc, out = cr.run(adm_tree(work, "adm-other", other, compiled1))
    ok("adm, another adm definition: INCONSISTENT", rc == 2 and "INCONSISTENT" in out and "defines adm otherwise" in out, out[-400:])
    plain_noext = re.sub(r"TransportCheck\.adm_ext_b adm (Compare\S+\.E_rn) = true", r"TransportCheck.noext_b \1 = true", entry1)
    rc, out = cr.run(adm_tree(work, "adm-noext", plain_noext, compiled1))
    ok("adm, the plain noext statement under ADM_DEF: INCONSISTENT", rc == 2 and plain_noext != entry1
       and re.search(r"INCONSISTENT: .*_noext states `.*noext_b.*`, not `.*adm_ext_b adm", out) is not None, out[-400:])
    r4 = adm_tree(work, "adm-plaintext", entry1, compiled1)
    cr.generate(r4)
    cr.write(f"{r4}/release/Release{rowid}.v", rel.release_text(row1), 1_800_000_015)
    cr.compile_release(r4)
    compile_sat(f"{r4}/release")
    rc, out = cr.apply(r4)
    ok("adm, the plain release text: the application fails", rc == 3 and
       "is not the text that release.py generates for the row" in line1(out), line1(out)[:500])

    # 5. release.py's global anchors of PREMISES.md.in
    src = open(cr.RELEASE, encoding="utf-8").read().splitlines()
    for needle in ("(compiles : Compiler.transf_clight_program", "tp runs"):
        n = sum(needle in ln for ln in src)
        ok(f"release.py has one line with {needle!r}", n == 1, f"{n} lines")

    shutil.rmtree(work, ignore_errors=True)
    print(f"check_release_adm: {'ok' if not failures else 'FAILED'} ({len(failures)} failed)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
