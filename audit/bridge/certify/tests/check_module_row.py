#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The record of the module-form certify row (module/certs.txt), in fail
mode (no Lean, no Rocq):

    check_module_row.py
    check_module_row.py --normalize LOG FUNCTION   print LOG's normalized lines of FUNCTION (the pin's form)

  record: module/certs.txt has one line per row (`TAG SHA256 LINES FUNCTION POINT MEMBERS DEPTH`) and
    module/LeanCodegenEntryCertificate/ holds exactly those rows' files TAG.lean; each file's sha256 and
    line count are the line's columns 2 and 3, and each row has its pin TAG.expected (certify's lines of
    the row, normalized: the directory of --emit-certificate as <E>, the staging directory as
    .staging/<run> and the milliseconds as <ms>);
  form: each file is an entry certificate of the module form of `EntryCheck.check`: it imports
    LeanCodegen.Tactic.Codegen.Certify, LeanCodegen.EndToEnd.EntryCheck and the function's module (no
    EntryCheck.Calls), its certificate takes the route EntryCheck.Route.module at an
    EntryCheck.ModuleCertificate.mk whose fuel is DEPTH (followed by its list of links, the names of the
    lean.h functions that the bodies call), `checked_eq` is decided by `decide +kernel` and
    `runs` is EntryCheck.check_sound at it, and it has no sorry, admit or native_decide; the pin's staged
    line says "module form, MEMBERS functions, fuel DEPTH" (and ", K lean.h links" when it has K > 0);
  log: the copy of the certify run's log (the file named by `log=` in certs.txt) has the recorded sha256
    (log_sha256=) and its lines of each row, normalized, are the row's pin;
  refusals: the check reports a problem at a copy whose certificate or log copy has one changed byte, at a
    copy with an extra file, at a copy whose certs.txt lacks the row and at a copy whose certificate takes
    the calls form's check.
tests/run.sh runs it (block module-row); tests/check_certificate.sh's case module regenerates the row's
file with certify and compares it with the committed one and its lines with the pin.
"""
import hashlib
import os
import re
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CERTIFY = os.path.normpath(os.path.join(HERE, ".."))
ROW = os.path.join(CERTIFY, "module")
fails = []


def H(b):
    return hashlib.sha256(b).hexdigest()


def records(d):
    """The rows of d/certs.txt, and the log file's name and sha256 (its `log=` and `log_sha256=`)."""
    text = open(os.path.join(d, "certs.txt")).read()
    rows = [ln.split() for ln in text.split("\n") if ln.strip() and not ln.startswith("#")]
    log = re.findall(r"\blog=([^ \n]+)", text)
    digest = re.findall(r"log_sha256=([0-9a-f]{64})", text)
    return rows, (log[0] if len(log) == 1 else None), (digest[0] if len(digest) == 1 else None)


def normalize(lines, function):
    """The entry certificate lines of `function` in a certify log, with the directory of
    --emit-certificate as <E> (the directory before /.staging/ of the first staged line), the staging
    directory of the run as .staging/<run> and the milliseconds as <ms>."""
    head = "entry certificate " + function + ": "
    rows = [ln for ln in lines if ln.startswith(head)]
    emit = None
    for ln in rows:
        m = re.search(r" staged ((?:/|\$TREE/)[^ ]*?)/\.staging/", ln)
        if m:
            emit = m.group(1)
            break
    out = []
    for ln in rows:
        if emit:
            ln = ln.replace(emit + "/", "<E>/")
        ln = re.sub(r"/\.staging/[^/ ]+/", "/.staging/<run>/", ln)
        out.append(re.sub(r"\b[0-9]+ ms\b", "<ms> ms", ln))
    return out


def problems(d):
    out = []
    rows, log, digest = records(d)
    files = sorted(os.listdir(os.path.join(d, "LeanCodegenEntryCertificate")))
    if files != sorted(r[0] + ".lean" for r in rows):
        out.append(f"LeanCodegenEntryCertificate/ holds {files}, certs.txt rows {[r[0] for r in rows]}")
    loglines = []
    if log is None or digest is None or not os.path.exists(os.path.join(d, log)):
        out.append(f"no log copy {log} or no log_sha256")
    else:
        c = open(os.path.join(d, log), "rb").read()
        if H(c) != digest:
            out.append(f"log copy {log}: sha256 {H(c)[:16]}, recorded {digest[:16]}")
        loglines = c.decode("utf-8", "replace").split("\n")
    for r in rows:
        if len(r) != 7:
            out.append(f"record {r} has not 7 columns")
            continue
        tag, sha, lines, function, point, members, depth = r
        p = os.path.join(d, "LeanCodegenEntryCertificate", tag + ".lean")
        e = os.path.join(d, tag + ".expected")
        if not os.path.exists(p) or not os.path.exists(e):
            out.append(f"{tag}: file or pin missing")
            continue
        b = open(p, "rb").read()
        n = b.count(b"\n")
        if H(b) != sha or str(n) != lines:
            out.append(f"{tag}: sha256 {H(b)[:16]}, {n} lines; recorded {sha[:16]}, {lines}")
        t = b.decode("utf-8", "replace")
        module = function.rsplit(".", 1)[0]
        imports = [ln for ln in t.split("\n") if ln.startswith("import ")]
        want = ["import LeanCodegen.Tactic.Codegen.Certify", "import LeanCodegen.EndToEnd.EntryCheck",
                f"import {module}"]
        if imports != want:
            out.append(f"{tag}: imports {imports}")
        q = "_root_.«LeanCodegen».«EndToEnd».«EntryCheck»"
        if (f"{q}.«Route».«module»" not in t or f"{q}.«ModuleCertificate».«mk»" not in t
                or not re.search(r"\) " + re.escape(depth) + r"(\)\)| \(@_root_\.«List»\.«(nil|cons)»)", t)):
            out.append(f"{tag}: no route Route.module at ModuleCertificate.mk with the fuel {depth}")
        if "\n  decide +kernel\n" not in t or f"  {q}.«check_sound» " not in t:
            out.append(f"{tag}: no checked_eq by decide +kernel or no runs by EntryCheck.check_sound")
        if re.search(r"\b(sorry|admit|native_decide)\b", t):
            out.append(f"{tag}: sorry, admit or native_decide")
        pin = open(e).read().rstrip("\n").split("\n")
        staged = re.compile(r"module form, " + re.escape(members) + r" functions, fuel " + re.escape(depth)
                            + r"(, [1-9][0-9]* lean\.h links)?; ")
        if not any(staged.search(x) and " staged " in x for x in pin):
            out.append(f"{tag}: the pin has no staged line of the module form, {members} functions, fuel {depth}")
        if loglines and normalize(loglines, function) != pin:
            out.append(f"{tag}: the log copy's lines are not the pin {tag}.expected")
    return out


def check(name, ok, info=""):
    print(f"check_module_row: {name}: {'ok' if ok else 'FAILED'}" + ("" if ok else f" ({str(info)[:600]})"))
    if not ok:
        fails.append(name)


def main():
    if sys.argv[1:2] == ["--normalize"] and len(sys.argv) == 4:
        lines = open(sys.argv[2], encoding="utf-8", errors="replace").read().split("\n")
        print("\n".join(normalize(lines, sys.argv[3])))
        return 0
    p = problems(ROW)
    check("record", not p, p)
    rows, log, _ = records(ROW)
    tmp = tempfile.mkdtemp(prefix="check_module_row.")
    try:
        tag = rows[0][0]

        def copy():
            c = os.path.join(tmp, "c")
            shutil.rmtree(c, ignore_errors=True)
            shutil.copytree(ROW, c)
            return c, os.path.join(c, "LeanCodegenEntryCertificate", tag + ".lean")

        c, f = copy()
        b = bytearray(open(f, "rb").read()); b[-2] ^= 1; open(f, "wb").write(bytes(b))
        check("refuse-byte", any(tag in x and "sha256" in x for x in problems(c)))
        c, f = copy()
        shutil.copyfile(f, os.path.join(c, "LeanCodegenEntryCertificate", "Extra.lean"))
        check("refuse-extra", any("holds" in x for x in problems(c)))
        c, f = copy()
        g = os.path.join(c, log)
        b = bytearray(open(g, "rb").read()); b[10] ^= 1; open(g, "wb").write(bytes(b))
        check("refuse-log", any("log copy" in x for x in problems(c)))
        c, f = copy()
        t = open(os.path.join(c, "certs.txt")).read().split("\n")
        open(os.path.join(c, "certs.txt"), "w").write("\n".join(x for x in t if not x.startswith(tag + " ")))
        check("refuse-row", any("holds" in x for x in problems(c)))
        c, f = copy()
        s = open(f, "rb").read().replace(b"\nimport LeanCodegen.EndToEnd.EntryCheck\n",
                                         b"\nimport LeanCodegen.EndToEnd.EntryCheck.Calls\n", 1)
        s = s.replace("«EntryCheck».«check_sound»".encode(), "«EntryCheck».«Calls».«check_sound»".encode())
        open(f, "wb").write(s)
        check("refuse-calls", any(tag in x and "imports" in x for x in problems(c)))
    finally:
        shutil.rmtree(tmp)
    print(f"check_module_row: {'all ok' if not fails else 'FAILED: ' + ' '.join(fails)}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
