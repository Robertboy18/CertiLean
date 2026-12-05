#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The compile status of the Box files (params/rowgen.py's ATTEMPTS and box_status),
in fail mode, on copies of params/rowgen/t4q1/attempts (no Lean, no Rocq):

    check_box_status.py

  tree: `rowgen.py regen-check` at params/ (every set) exits 0 with 0 diff lines: every generated file
    of params/ is the generator's output at this tree, the Box files' compile status included;
  attempted: each t4q1 ReleaseBox_<M>.v (one per `ROWGEN_SET=t4q1 rowgen.py box-rows` row) says that
    the recorded attempt (attempts.txt) tried the Rocq compile of the set's export and failed before `check_sound`
    at BoxImport.v:230, LeanCodegen.EndToEnd.lp64Header_eq, after 916.169 s, names the log's copy, and
    does not say that no Rocq compile was tried; the copy is byte for byte the original log when that
    log exists (its record's origin), and `rowgen.py attempt-record` reproduces the record line from
    the log and the export's declared.txt when the saved job files hold it;
  not-attempted: with ROWGEN_ATTEMPTS an empty directory the generated files say that no Rocq compile
    of that import has been tried, and regen-check at params/ exits 1 with diff lines;
  refusals: rowgen.py exits 1 (no file written) at a copy whose log has one changed byte (sha256), at
    a copy with a log that attempts.txt does not record, at a record whose log names another export,
    at a log whose last line is EXIT 0 (an import that passed), and at a log without its stopping
    line;
  after: at a record whose stopping constant comes after check_sound in declared.txt the text says
    that the import failed after it reached `check_sound`, not before.
tests/run.sh runs it (block box-status).
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PARAMS = os.path.normpath(os.path.join(HERE, "..", "params"))
GEN = os.path.join(PARAMS, "rowgen.py")
ATT = os.path.join(PARAMS, "rowgen", "t4q1", "attempts")
EXPORT_FILES = os.environ.get("BOX_STATUS_EXPORT_FILES", "")  # read only when present
DECLARED = "build/t4q1x/box/log/declared.txt"
fails = []


def check(name, ok, info=""):
    print(f"check_box_status: {name}: {'ok' if ok else 'FAILED'}" + ("" if ok else f" ({str(info)[:600]})"))
    if not ok:
        fails.append(name)


def run(args, env=None):
    r = subprocess.run([sys.executable, GEN] + args, capture_output=True, text=True,
                       env=dict(os.environ, **(env or {})))
    return r.returncode, r.stdout + r.stderr


def lines_of(out):
    m = re.search(r"^rowgen: regenerate, diff: (\d+) lines", out, re.M)
    return int(m.group(1)) if m else None


def records(path):
    return [ln for ln in open(path, encoding="utf-8") if not ln.startswith("#") and ln.strip()]


def main():
    for k in ("ROWGEN_ATTEMPTS", "ROWGEN_SET", "ROWGEN_TABLE", "ROWGEN_ENTRIES", "ROWGEN_SOURCE",
              "ROWGEN_SOURCE_ENTRY", "ROWGEN_SET_CERTS"):
        os.environ.pop(k, None)
    c, o = run(["regen-check"])
    check("tree", c == 0 and lines_of(o) == 0, o[-400:])
    c, o = run(["box-rows"], {"ROWGEN_SET": "t4q1"})
    rows = [ln.split()[0] for ln in o.splitlines() if len(ln.split()) == 3]
    files = sorted(f for f in os.listdir(os.path.join(PARAMS, "t4q1", "release")) if f.startswith("ReleaseBox_"))
    want = ["tried the Rocq compile of that import", "failed before `check_sound`", "BoxImport.v:230",
            "LeanCodegen.EndToEnd.lp64Header_eq", "916.169 s",
            "audit/bridge/certify/params/rowgen/t4q1/attempts/t4q1imp.log"]
    bad = []
    for f in files:
        t = re.sub(r"\s+", " ", open(os.path.join(PARAMS, "t4q1", "release", f)).read())
        if any(w not in t for w in want) or re.search(r"[Nn]o Rocq compile of that import has been tried", t):
            bad.append(f)
    check("attempted", c == 0 and len(rows) == 17 and files == sorted(f"ReleaseBox_{m}.v" for m in rows) and not bad,
          (c, len(rows), len(files), bad))
    rec = records(os.path.join(ATT, "attempts.txt"))
    r = dict(x.split("=", 1) for x in rec[0].rstrip("\n").split("\t")) if len(rec) == 1 else {}
    copy = os.path.join(ATT, r.get("log", "?"))
    origin = r.get("origin", "")
    check("origin", len(rec) == 1 and (not os.path.exists(origin) or open(origin, "rb").read() == open(copy, "rb").read()),
          origin)
    tmp = tempfile.mkdtemp(prefix="check_box_status.")
    try:
        if os.path.exists(EXPORT_FILES):
            with tarfile.open(EXPORT_FILES) as tf:
                tf.extract(tf.getmember(DECLARED), tmp)
            c, o = run(["attempt-record", r["job"], copy, os.path.join(tmp, DECLARED)],
                       {"ROWGEN_ATTEMPTS": os.path.join(tmp, "none")})
            rr = dict(x.split("=", 1) for x in o.strip().split("\t")) if c == 0 else {}
            rr["origin"] = origin  # the record's origin is the log's path when it was copied
            check("record", c == 0 and rr == r, o[-300:])
        else:
            print(f"check_box_status: record: not run ({EXPORT_FILES} absent; not counted as a pass)")
        empty = os.path.join(tmp, "empty")
        os.makedirs(empty)
        c, o = run(["regen", os.path.join(tmp, "g0")], {"ROWGEN_SET": "t4q1", "ROWGEN_ATTEMPTS": empty})
        t = re.sub(r"\s+", " ", open(os.path.join(tmp, "g0", "release", files[0])).read()) if c == 0 else ""
        c2, o2 = run(["regen-check"], {"ROWGEN_ATTEMPTS": empty})
        check("not-attempted", c == 0 and "No Rocq compile of that import has been tried." in t
              and "tried the Rocq compile" not in t and c2 == 1 and (lines_of(o2) or 0) > 0, (o[-200:], o2[-200:]))

        def variant(name, edit):
            d = os.path.join(tmp, name)
            shutil.copytree(ATT, d)
            edit(d)
            return run(["regen", os.path.join(tmp, "g-" + name)], {"ROWGEN_SET": "t4q1", "ROWGEN_ATTEMPTS": d})

        def set_log(d, text):
            open(os.path.join(d, r["log"]), "w").write(text)
            sha = hashlib.sha256(text.encode()).hexdigest()
            idx = os.path.join(d, "attempts.txt")
            t = open(idx).read()
            open(idx, "w").write(t.replace(r["log_sha256"], sha))

        log = open(copy).read()
        refusals = {
            "byte": (lambda d: open(os.path.join(d, r["log"]), "w").write(log.replace("916.169", "916.170")), "sha256"),
            "unrecorded": (lambda d: shutil.copy(os.path.join(d, r["log"]), os.path.join(d, "other.log")), "no record"),
            "export": (lambda d: set_log(d, log.replace("BoxImport.v sha256 70b947784cc4c869", "BoxImport.v sha256 0000000000000000")),
                       "the record names"),
            "passed": (lambda d: set_log(d, log.replace("EXIT 1", "EXIT 0")), "EXIT 0"),
            "nostop": (lambda d: set_log(d, log.replace("Error at line 731249", "Error near line 731249")), "no delta_line"),
        }
        for name, (edit, msg) in refusals.items():
            c, o = variant(name, edit)
            check(f"refuse-{name}", c == 1 and msg in o and not os.path.exists(os.path.join(tmp, "g-" + name)), o[-300:])

        def after(d):
            idx = os.path.join(d, "attempts.txt")
            t = open(idx).read()
            open(idx, "w").write(t.replace("pos:LeanCodegen.EndToEnd.lp64Header_eq=4942",
                                           "pos:LeanCodegen.EndToEnd.lp64Header_eq=11670"))
        c, o = variant("after", after)
        t = re.sub(r"\s+", " ", open(os.path.join(tmp, "g-after", "release", files[0])).read()) if c == 0 else ""
        check("after", c == 0 and "failed after the import reached `check_sound`" in t and "failed before" not in t, o[-300:])
    finally:
        shutil.rmtree(tmp)
    print(f"check_box_status: {'ok' if not fails else 'FAILED: ' + ' '.join(fails)}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
