#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regression of the release record's satisfiability witness from compiled evidence
(release.py adm_witness and --witness, ROWS; no Lean, no Rocq):

    python3 audit/bridge/certify/tests/check_release_witness.py <work directory>

A row of the admitted-call form (release.py, ADM) has three premises on its list of external
functions; their satisfiability witness is compose/FrontendTable.v's big_nat_satisfiable, and
release.py reads it from the compose work directory of --witness only.  On fabricated compose
work directories (tests/check_release_adm.py's witness_dir: the real compose/FrontendTable.v
with a .vo, a .glob and the libraries it loads, compose/run.sh's PA_ file and log/ logs) this
check runs adm_witness and the record and checks that:

- a fresh compiled witness is accepted: the source is the reviewed compose/FrontendTable.v by
  sha256, the .vo's inputs (Bridge in the directory, Frontend in the given Frontend directory,
  ../c4 here and --c4 at a row, HelperExports in ../helper-exports, the toolchain's) are fresh,
  its Print Assumptions log is rechecked against the allow-list; the output names the textual
  check as "textual"; with no Frontend directory it is refused;
- a missing witness artifact is refused ("missing witness artifact"): no --witness, no
  directory, no FrontendTable.v, no FrontendTable.vo, no PA_ log, no PA_ file;
- a stale one is refused ("stale witness"): the reviewed source edited after the compose ran
  (its sha256 differs), the directory's FrontendTable.v edited, a .vo older than its .v, a .glob
  of another source (its DIGEST), a library newer than the .vo, a library's own .v edited after
  its .vo (recursive), a library missing, a PA_ log older than the .vo;
- a disallowed assumption is refused ("witness refused"): an axiom outside the list, a log with no
  Check output, a reviewed source whose big_nat_satisfiable is Admitted (the textual check fails);
- the record binds the row by its theorem Release.Sat<rowid>.<tag>_adm_sat (one kernel
  check of big_nat_satisfiable at the row's adm), and no refusal reports the premises satisfiable:
  at the row (tests/check_release_adm.py's tree, its row 1 of the admitted-call form, with its
  Release and Sat files compiled and FrontendTable.v compiled into its row compose, as
  generate.py --frontend's frontend.sh does) --apply counts "1 of 3: #1" with the fresh witness at
  the row compose and "0 of 3" without --witness, at a stale witness, at a witness with an outside
  axiom, at a fresh witness in another compose work directory than the row's (not the
  Bridge.FrontendTable that the Sat file loads), at a Sat file whose .glob does not record
  Bridge.FrontendTable, at a Sat file whose <tag>_adm_sat log has an outside axiom and at one with
  a stale Bridge.FrontendTable input, each with the reason in the row's assembly column and the
  summary; the row stays "conditional theorem checked" (exit 0) at every one;
- release.py refuses a missing --witness-trusted file (INCONSISTENT, exit 2);
- Inputs (the freshness walk) counts each problem once however many paths reach it (a diamond);
- run.sh release passes --witness "${RELEASE_WITNESS:-$work/compose}" (the row compose)
  and HelperExports from $work/helper-exports to the Sat files, and its stage (stub rocq,
  check_release.py's stage, plain rows) still exits 0 with RELEASE_WITNESS at no directory.

Exit 1 with the failures.
"""

import os
import re
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_release as cr  # noqa: E402
import check_release_adm as cra  # noqa: E402

rel = cra.rel
failures = []


def ok(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + ("" if cond else f": {detail}"))
    if not cond:
        failures.append(name)


def edit(path, a, b, t=None):
    text = open(path, encoding="utf-8").read()
    if a not in text:
        raise SystemExit(f"{a!r} not in {path}")
    st = os.stat(path)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text.replace(a, b, 1))
    m = st.st_mtime if t is None else t
    os.utime(path, (m, m))


def main():
    work = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "build/bridge/certify/tests/release-witness")
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    # the toolchain of check_release.py's tree, for the calls of adm_witness in this process
    tc = f"{work}/tc-tree"
    cr.tree(tc)
    for k, v in cr.TOOLCHAIN.items():
        os.environ[k] = f"{tc}/tc/{v}"
    reviewed = rel.FRONTEND_TABLE
    key = cra.WITNESS_KEY
    n = [0]

    def wdir(**kw):
        n[0] += 1
        return cra.witness_dir(f"{work}/w{n[0]}", **kw)

    def witness(w, allow, path=reviewed):
        return rel.adm_witness(w, [allow], w and os.path.join(os.path.dirname(w), "c4"), path)

    # 1. a fresh compiled witness
    w, allow = wdir()
    got, text = witness(w, allow)
    ok("fresh: accepted", got and re.match(
        r"compiled: Bridge\.FrontendTable\.big_nat_satisfiable of \S+/FrontendTable\.v \(sha256 [0-9a-f]{16}, the reviewed "
        r"source\), its \.vo not older than its 5 inputs; 2 assumptions recomputed from \S+/log/PA_" + key + r"\.log, 0 outside "
        r"the current allow-list \(0 import flags under a module alias\) \(against \S+/witness-trusted\.txt\); textual: "
        r"audit/bridge/compose/FrontendTable\.v:\d+, :\d+, :\d+ \(sig_big_nat, big_nat_ef, big_A\), big_nat_satisfiable :\d+$",
        text) is not None, text)
    got, text = rel.adm_witness(w, [allow], None)
    ok("no Frontend directory: refused (missing witness artifact)", not got
       and text.startswith("missing witness artifact: no Frontend directory (--c4)"), text[:300])

    def refused(name, kind, got_text, more=""):
        got, text = got_text
        ok(f"{name}: refused ({kind})", not got and text.startswith(kind + ": ") and more in text
           and (" textual: " in text and text.endswith(" only") if kind != "witness refused" or "textual check" not in text else True),
           text[:600])

    # 2. a missing witness artifact
    refused("no --witness", "missing witness artifact", witness(None, allow), "no --witness")
    refused("no directory", "missing witness artifact", witness(f"{work}/none/build/compose", allow), "no compose work directory")
    w, allow = wdir()
    os.remove(f"{w}/FrontendTable.v")
    refused("no FrontendTable.v", "missing witness artifact", witness(w, allow), "FrontendTable.v;")
    w, allow = wdir()
    os.remove(f"{w}/FrontendTable.vo")
    refused("no FrontendTable.vo", "missing witness artifact", witness(w, allow), "FrontendTable.vo;")
    w, allow = wdir()
    os.remove(f"{w}/log/PA_{key}.log")
    refused("no PA_ log", "missing witness artifact", witness(w, allow), "no raw Print Assumptions log")
    w, allow = wdir()
    os.remove(f"{w}/PA_{key}.v")
    refused("no PA_ file", "missing witness artifact", witness(w, allow), "is missing or not the Check and Print Assumptions")

    # 3. a stale witness
    w, allow = wdir()
    later = f"{work}/reviewed-later/FrontendTable.v"
    os.makedirs(os.path.dirname(later))
    shutil.copy2(reviewed, later)
    edit(later, "Theorem big_nat_satisfiable", "(* edited after the compose ran *)\nTheorem big_nat_satisfiable")
    ok("the edited reviewed source passes the textual check", rel.adm_witness_text(later)[0], rel.adm_witness_text(later)[1])
    refused("the reviewed source edited after the compose ran (sha256)", "stale witness", witness(w, allow, later),
            "is not the reviewed")
    w, allow = wdir()
    edit(f"{w}/FrontendTable.v", "Theorem big_nat_satisfiable", "(* edited *)\nTheorem big_nat_satisfiable")
    refused("the directory's FrontendTable.v edited", "stale witness", witness(w, allow), "is not the reviewed")
    w, allow = wdir()
    os.utime(f"{w}/FrontendTable.v", (1_799_999_990, 1_799_999_990))
    refused("FrontendTable.vo older than its .v", "stale witness", witness(w, allow), "FrontendTable.vo is missing or older than its .v")
    w, allow = wdir()
    edit(f"{w}/FrontendTable.glob", "DIGEST ", "DIGEST 0", 1_799_999_950)
    refused("a .glob of another source", "stale witness", witness(w, allow), "its DIGEST is not the MD5")
    w, allow = wdir()
    os.utime(f"{w}/Satisfiable.vo", (1_799_999_960, 1_799_999_960))
    refused("a library newer than the .vo", "stale witness", witness(w, allow), "is older than its input")
    w, allow = wdir()
    edit(f"{w}/../c4/Transport.v", "row_ok := 0", "row_ok := 1", 1_799_999_937)
    refused("a library's .v edited after its .vo (Frontend.Transport)", "stale witness", witness(w, allow), "Transport.glob: its DIGEST")
    w, allow = wdir()
    os.remove(f"{w}/../helper-exports/ExportWrapOfWrap.vo")
    refused("a library missing (HelperExports)", "stale witness", witness(w, allow), "ExportWrapOfWrap")
    w, allow = wdir()
    os.utime(f"{w}/log/PA_{key}.log", (1_799_999_940, 1_799_999_940))
    refused("a PA_ log older than the .vo", "stale witness", witness(w, allow), "is older than")

    # 4. a disallowed assumption
    w, allow = wdir(axioms=cr.ALLOWED + "evil_axiom : False\n")
    refused("an axiom outside the list", "witness refused", witness(w, allow), "1 of its 3 assumptions outside the current allow-list: evil_axiom")
    w, allow = wdir()
    edit(f"{w}/log/PA_{key}.log", "FrontendTable.big_nat_satisfiable\n", "FrontendTable.other\n")
    refused("a log with no Check output", "witness refused", witness(w, allow), "has no Check output of big_nat_satisfiable")
    admitted = f"{work}/reviewed-admitted/FrontendTable.v"
    os.makedirs(os.path.dirname(admitted))
    table = open(reviewed, encoding="utf-8").read()
    i = table.index("Theorem big_nat_satisfiable")
    j = table.index("Qed.", i)
    cr.write(admitted, table[:j] + "Admitted." + table[j + 4:], 1_799_999_000)
    w, allow = wdir(source=open(admitted, encoding="utf-8").read())
    got, text = witness(w, allow, admitted)
    ok("a reviewed source with big_nat_satisfiable Admitted: refused (the textual check)", not got and
       text.startswith("witness refused: the reviewed source fails the textual check: "), text[:400])

    # 5. the record at the admitted-call row: satisfiable only by <tag>_adm_sat at the fresh compiled witness
    # of the row compose itself
    row1, x, rowid, tag = cra.adm_ids()
    entry1, compiled1 = cra.adm_files()
    rows_made = [0]

    def row_tree(sat_axioms=cr.ALLOWED, **kw):
        """A row tree (tests/check_release_adm.py's adm_tree, generated, its Release file compiled), FrontendTable.v
        compiled into its row compose (witness_dir at the row, `kw`), then its Sat file: (tree, witness, allow-list)."""
        rows_made[0] += 1
        r_ = cra.adm_tree(work, f"row{rows_made[0]}", entry1, compiled1)
        cr.generate(r_)
        cr.compile_release(r_)
        w_, allow_ = cra.witness_dir(r_, row=r_, **kw)
        cra.compile_sat(f"{r_}/release", axioms=sat_axioms)
        return r_, w_, allow_

    def at_row(name, r_, w_allow, want, reason, witness_text):
        rc, out = cra.apply_witness(r_, *w_allow)
        l1 = [ln for ln in out.splitlines() if ln.startswith("release row 1 ")]
        s = [ln for ln in out.splitlines() if ln.startswith("# release (")]
        l1, s = (l1[0] if l1 else ""), (s[0] if s else "")
        sat = re.search(r"; their satisfiability \(.*?\): (\d) of 3", s)
        ok(f"row, {name}: {want} of 3 satisfiable, the row checked, exit 0", rc == 0 and sat is not None and sat.group(1) == want
           and "conditional theorem checked;" in l1 and reason in l1 and f"(the witness: {witness_text}" in s,
           f"rc {rc}; {l1[-500:]} || {s[-500:]}")

    r, w, allow = row_tree()
    at_row("the fresh witness at the row compose", r, (w, allow), "1",
           f"(satisfiable: Release.Sat{rowid}.{tag}_adm_sat (Qed: FrontendTable.big_nat_satisfiable rewritten by {tag}_adm_big",
           "compiled: ")
    at_row("no --witness", r, (None, None), "0", "(no satisfiability witness: missing witness artifact: no --witness",
           "missing witness artifact: no --witness")
    other, other_allow = wdir()
    at_row("a fresh witness in another compose work directory", r, (other, other_allow), "0",
           f"(no satisfiability witness: --witness {other} is not the row compose ", "compiled: ")
    r2, w2, allow2 = row_tree()
    edit(f"{w2}/FrontendTable.v", "Theorem big_nat_satisfiable", "(* edited *)\nTheorem big_nat_satisfiable")
    at_row("a stale witness", r2, (w2, allow2), "0", "(no satisfiability witness: stale witness: ", "stale witness: ")
    r3, w3, allow3 = row_tree(axioms=cr.ALLOWED + "evil_axiom : False\n")
    at_row("an axiom outside the list", r3, (w3, allow3), "0", "(no satisfiability witness: witness refused: ",
           "witness refused: ")
    r4, w4, allow4 = row_tree()
    sat_glob = f"{r4}/release/Sat{rowid}.glob"
    edit(sat_glob, " Bridge.FrontendTable <> <> lib\n", " Bridge.Other <> <> lib\n")
    at_row("a Sat file whose .glob does not record Bridge.FrontendTable", r4, (w4, allow4), "0",
           f"does not record Bridge.FrontendTable among the libraries Sat{rowid}.v loaded", "compiled: ")
    r5, w5, allow5 = row_tree(sat_axioms=cr.ALLOWED + "evil_axiom : False\n")
    at_row("<tag>_adm_sat with an axiom outside the list", r5, (w5, allow5), "0",
           f"(no satisfiability witness: Release.Sat{rowid}.{tag}_adm_sat: {r5}/release/PA_Sat{rowid}_{tag}_adm_sat.log "
           f"rechecked: 1 of its 3 assumptions outside the current allow-list: evil_axiom", "compiled: ")
    r6, w6, allow6 = row_tree()
    # FrontendTable.vo recompiled after the Sat file (its PA_ files with it, so the witness itself is fresh)
    for f_, m_ in (("FrontendTable.vo", 1_800_000_030), ("FrontendTable.glob", 1_800_000_030), (f"PA_{key}.v", 1_800_000_031),
                   (f"log/PA_{key}.log", 1_800_000_032), (f"log/LOC_{key}.log", 1_800_000_032)):
        os.utime(f"{w6}/{f_}", (m_, m_))
    at_row("a Sat .vo older than its input Bridge.FrontendTable.vo", r6, (w6, allow6), "0",
           f"(no satisfiability witness: Release.Sat{rowid}.{tag}_adm_sat: {r6}/release/Sat{rowid}.vo is older than its "
           f"input {w6}/FrontendTable.vo", "compiled: ")
    rc, out = cra.apply_witness(r, w, f"{work}/no-such-list.txt")
    ok("a missing --witness-trusted file: INCONSISTENT", rc == 2 and "INCONSISTENT: no allow-list file" in out
       and "no-such-list.txt" in out, out[-300:])
    rc, out = cr.run(r)
    ok("no --apply: the witness is not read", rc == 0 and "not checked (no --apply)" in out and "(the witness:" not in out, out[-300:])

    # 6. Inputs counts a problem once, however many paths reach it (a diamond of depth 24: 2^24 paths to its leaf)
    class Diamond(rel.Inputs):
        def _check(self, v, logical):
            k = int(os.path.basename(v))
            if k == 24:
                return [f"{v}o: its library Leaf does not resolve"], 0
            problems = []
            for _ in ("left", "right"):
                problems += self.check(f"{os.path.dirname(v)}/{k + 1}", logical)[0]
            return problems, 2
    got = Diamond(f"{work}/c4", f"{work}/bridge").check(f"{work}/d/0", "Bridge.D")[0]
    ok("Inputs: a problem reached by 2^24 paths is counted once", got == [f"{work}/d/24o: its library Leaf does not resolve"],
       f"{len(got)} problems")

    # 7. run.sh release
    sh = open(os.path.join(HERE, "..", "run.sh"), encoding="utf-8").read()
    ok("run.sh release passes --witness \"${RELEASE_WITNESS:-$work/compose}\"",
       sh.count('--trusted "$rel_list" --witness "${RELEASE_WITNESS:-$work/compose}"') == 1)
    ok("run.sh release loads HelperExports from $work/helper-exports",
       sh.count('includes="$includes -R $(cd "$work/helper-exports" && pwd) HelperExports"') == 1)
    rc, out, _ = cr.stage(work, "stage", {"RELEASE_WITNESS": f"{work}/none/build/compose"})
    ok("run.sh release with RELEASE_WITNESS at no directory, plain rows: exit 0", rc == 0
       and "stub calls: 6, the files and PA_ files of the generated rows" in out, out[-800:])

    shutil.rmtree(work, ignore_errors=True)
    print(f"check_release_witness: {'ok' if not failures else 'FAILED'} ({len(failures)} failed)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
