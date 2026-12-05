#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regressions of audit/bridge/certify/params/clightat.py:

    python3 audit/bridge/certify/tests/check_clightat.py

No Rocq. It reads driver/Compiler.v from the CompCert 3.18 tree $COMPCERT_TREE (required);
the altered sources of the refusal cases are made from that
text in memory, so no CompCert text is in this file. Cases:
  same-text: gen's ClightAt.v, after its header comment, has the sha256 of the text of
    params/ClightAt.v at 422ca4902 (lines 10-182), which Rocq checked; so the generated file states the same theorems with the same proofs;
  header: the header records the source's sha256, and that is functorize.py's pin of chunk 7's
    driver/Compiler.v;
  no-tracked-copy: params/ClightAt.v is not in the source tree (the file is generated);
  check-ok: `check` accepts gen's file;
  pin: a source with one byte changed is refused (not the 3.18 file);
  anchor-missing, anchor-twice: with the pin check off, a source without
    `Definition CompCert's_passes :=`, and one with `Theorem transf_c_program_match:` twice, are
    refused, each naming the anchor;
  rule-passes, rule-thm, rule-sim, rule-flags: with the pin check off, a second pass that names
    SimplExpr, a proof without `unfold match_prog; simpl.`, a simulation without the SimplExpr
    step, and a Compopts name that is not a Parameter are refused;
  provenance-sha, provenance-text: `check` refuses a file whose recorded sha256 is another one,
    and a file whose text differs from gen's in one line.
  gen-default: `gen OUT.v` (no TREE) reads $COMPCERT_TREE and writes the same file;
  gitignore: .gitignore names /build (where the users write the file) and
    /audit/bridge/certify/params/ClightAt.v (the old tracked path).
Exit 0 when all pass."""
import hashlib
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PARAMS = os.path.join(HERE, "..", "params")
sys.path.insert(0, PARAMS)
import clightat as ca  # noqa: E402

# sha256 of params/ClightAt.v's lines 10-182 at 422ca4902, the text after the header
SAME_TEXT = "084fd13ef21a4def8b5cba4426424a31c7a0ca2b0f3ae171b6ad4d433cdd6b62"

results = []


def check(name, ok, detail=""):
    results.append(ok)
    print(f"{'PASS' if ok else 'FAIL'} {name}{': ' + detail if detail else ''}")


def refused(name, data, want, pin=False):
    try:
        ca.generate(data, check_pin=pin)
    except ca.Refused as e:
        check(name, want in str(e), str(e))
        return
    check(name, False, "not refused")


def body(text):
    return text[text.index("*)\n") + 3:]


tree = os.environ.get("COMPCERT_TREE") or sys.exit("check_clightat.py: set COMPCERT_TREE to a CompCert 3.18 tree")
src = os.path.join(tree, ca.SOURCE)
if not os.path.isfile(src):
    print(f"FAIL source: no {src} (set COMPCERT_TREE to a CompCert 3.18 tree)")
    sys.exit(1)
data = open(src, "rb").read()
text, digest, report = ca.generate(data)
check("same-text", hashlib.sha256(body(text).encode()).hexdigest() == SAME_TEXT,
      f"sha256 {hashlib.sha256(body(text).encode()).hexdigest()}, want {SAME_TEXT}")
m = ca.RECORDED.match(text)
check("header", bool(m) and m.group(1) == digest == ca.PIN, f"recorded {m.group(1) if m else None}")
check("no-tracked-copy", not os.path.exists(os.path.join(PARAMS, "ClightAt.v")),
      "params/ClightAt.v must not be in the source tree")
with tempfile.TemporaryDirectory() as d:
    out = os.path.join(d, "ClightAt.v")
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(text)
    try:
        check("check-ok", ca.check(tree, out) == ca.PIN)
    except ca.Refused as e:
        check("check-ok", False, str(e))
    other = text.replace(f"   sha256 {digest}\n", "   sha256 " + "0" * 64 + "\n", 1)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(other)
    try:
        ca.check(tree, out)
        check("provenance-sha", False, "not refused")
    except ca.Refused as e:
        check("provenance-sha", "different source" in str(e), str(e))
    edited = text.replace("  intros p tp T.\n", "  intros p tp T0.\n", 1)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(edited)
    try:
        ca.check(tree, out)
        check("provenance-text", False, "not refused")
    except ca.Refused as e:
        check("provenance-text", "is not the text gen writes" in str(e), str(e))
    # gen OUT.v without TREE reads $COMPCERT_TREE (the form the users call)
    out2 = os.path.join(d, "ClightAtDefault.v")
    old = os.environ.get("COMPCERT_TREE")
    os.environ["COMPCERT_TREE"] = tree
    try:
        rc = ca.main(["clightat.py", "gen", out2])
    finally:
        if old is None:
            del os.environ["COMPCERT_TREE"]
        else:
            os.environ["COMPCERT_TREE"] = old
    check("gen-default", rc == 0 and open(out2, encoding="utf-8").read() == text,
          f"exit {rc}, from $COMPCERT_TREE {tree}")
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", ".."))
ignored = open(os.path.join(ROOT, ".gitignore"), encoding="utf-8").read().splitlines()
check("gitignore", "/build" in ignored and "/audit/bridge/certify/params/ClightAt.v" in ignored,
      "the build dir and the old tracked path are gitignored")
s = data.decode("utf-8")
refused("pin", data[:-1] + (b" " if data[-1:] != b" " else b"\n"), "is not the 3.18 file", pin=True)
refused("anchor-missing", s.replace("Definition CompCert's_passes :=\n", "Definition passes :=\n").encode(),
        "anchor passes")
t0 = s.index("Theorem transf_c_program_match:")
refused("anchor-twice", (s + "\n" + s[t0:s.index("Qed.", t0) + 4] + "\n").encode(), "matches 2 times")
a = s.index("Definition CompCert's_passes :=")
second = s.index(":::", a)
refused("rule-passes", (s[:second] + "::: mkpass SimplExprproof.match_prog\n" + s[second:]).encode(),
        "rule passes")
refused("rule-thm", s.replace("  unfold match_prog; simpl.\n", "  simpl.\n", 1).encode(), "rule thm")
f0 = s.index("  assert (F: forward_simulation (Cstrategy.semantics p)")
e0 = s.index("eapply SimplExprproof.transl_program_correct; eassumption.\n", f0)
line = s.rindex("\n", 0, e0) + 1
refused("rule-sim", (s[:line] + s[s.index("\n", e0) + 1:]).encode(), "rule sim")
refused("rule-flags", s.replace("match_if Compopts.optim_CSE", "match_if Compopts.thumb", 1).encode(), "rule flags")
print(f"clightat tests: {sum(results)} of {len(results)} passed ({'; '.join(report)})")
sys.exit(0 if all(results) else 1)
