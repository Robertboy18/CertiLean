#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""Tests of audit/bridge/fragment_census.py on synthetic dumps and corpus reports.

    python3 audit/bridge/census/test_fragment_census.py

Each test writes a corpus directory (reports of one module `Fake.Census`, which has no source
file) and a dump directory into a temporary directory, runs the script's `census` or `show`
on them with --tree at this repository, and checks the exit status and the output:

* every error ends the command with exit status 1: a missing corpus directory
  (FileNotFoundError in the worker thread), a malformed corpus report, a malformed dump line,
  a malformed S-expression, a truncated dump, a NAME line that does not match its request, and
  `show` at a module that was not dumped or at a stale dump;
* a dump with another fingerprint is refused as stale; every requested function absent from a
  dump is listed as not measured and makes the census exit 1;
* the closure: a function whose address the measured function takes is
  reached once an external function is called (runtime callbacks), and every address-taken
  function of the unit at an indirect call (a Clight run), never by the direct calls alone;
* `module_fingerprint` changes with the requested names and with the dumper's hash, not with
  this script's hash, which `census` prints;
* the closure reaches the calls and variables of every case of a `switch` and every argument of
  a `builtin`, the first one included (`uses` reads every item of a list node), and `show` lists the memory accesses there.
"""
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import fragment_census as fc  # noqa: E402

SCRIPT = os.path.join(os.path.dirname(HERE), "fragment_census.py")
MODULE = "Fake.Census"
FINGERPRINT = fc.tree_fingerprint(fc.ROOT)


def ident(name):
    """The source identifier of a C name (the inverse of fc.ident_name)."""
    bits = "".join(format(ord(c), "021b")[::-1] for c in name)
    return str(int("1" + bits, 2) * 2)


VOID = "(fun () (void))"


def var(name):
    return f"(var {ident(name)} {VOID})"


def function(body):
    return f"(function (void) {body})"


INSIDE = function("(return)")
OUTSIDE = function("(builtin external:foo ())")          # Sbuiltin: not in stmt_fragment


class Census(unittest.TestCase):

    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.corpus = os.path.join(self.directory.name, "corpus")
        self.dumps = os.path.join(self.directory.name, "dumps")
        os.makedirs(self.corpus)
        os.makedirs(self.dumps)

    def tearDown(self):
        self.directory.cleanup()

    def report(self, names):
        with open(os.path.join(self.corpus, MODULE + ".json"), "w") as handle:
            json.dump({"module": MODULE, "functions": [
                {"nameComponents": [n], "status": "certified"} for n in names] +
                [{"nameComponents": ["other"], "status": "not certified"}]}, handle)
        with open(os.path.join(self.corpus, MODULE + ".run.json"), "w") as handle:
            json.dump({"report": {"commit": "fakecommit"}}, handle)
        self.names = [[n] for n in names]

    def write_dump(self, lines, digest=None, end=True):
        digest = digest or fc.module_fingerprint(FINGERPRINT, MODULE, None, self.names)
        text = fc.fingerprint_line(digest, FINGERPRINT)
        text += "".join(line + "\n" for line in [f"HDR\t-\t{ident('lean_hdr')}\t{INSIDE}"] + lines)
        if end:
            text += f"END\t{len(self.names)}\n"
        with open(os.path.join(self.dumps, MODULE + ".txt"), "w") as handle:
            handle.write(text)

    def unit(self, k, name, definitions, externals=()):
        lines = [f"NAME\t{k}\tl_{name}\t{name}\t{fc.encode([name])}"]
        lines += [f"FN\t{k}\t{ident(c)}\t{body}" for c, body in definitions]
        lines += [f"EXT\t{k}\t{ident(c)}\texternal:{c}" for c in externals]
        return lines

    def run_script(self, *arguments):
        command = [sys.executable, SCRIPT] + list(arguments[:1]) + [
            "--tree", fc.ROOT, "--corpus", self.corpus, "--dumps", self.dumps] + list(arguments[1:])
        return subprocess.run(command, capture_output=True, text=True)

    def assertFails(self, run, text):
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertIn(text, run.stdout + run.stderr)

    # Every worker exception gives a non-zero exit

    def test_missing_corpus(self):
        for command in (["census"], ["show", MODULE, "f"]):
            run = subprocess.run([sys.executable, SCRIPT] + command[:1] + [
                "--tree", fc.ROOT, "--corpus", os.path.join(self.directory.name, "absent"),
                "--dumps", self.dumps] + command[1:], capture_output=True, text=True)
            self.assertFails(run, "FileNotFoundError")

    def test_malformed_report(self):
        with open(os.path.join(self.corpus, MODULE + ".json"), "w") as handle:
            handle.write("{not json")
        self.assertFails(self.run_script("census"), "is malformed")
        self.assertFails(self.run_script("show", MODULE, "f"), "is malformed")

    def test_show_not_dumped(self):
        self.report(["f"])
        self.assertFails(self.run_script("show", MODULE, "f"), "not dumped at this tree")

    def test_malformed_line(self):
        self.report(["f"])
        self.write_dump(self.unit(1, "f", [("l_f", INSIDE)]) + ["FN\t1\tbroken"])
        self.assertFails(self.run_script("census"), "malformed dump line")
        self.assertFails(self.run_script("show", MODULE, "f"), "malformed dump line")

    def test_malformed_expression(self):
        self.report(["f"])
        self.write_dump(self.unit(1, "f", [("l_f", "(function (void) (return)))")]))
        self.assertFails(self.run_script("census"), "malformed S-expression")
        self.assertFails(self.run_script("show", MODULE, "f"), "malformed S-expression")

    def test_truncated(self):
        self.report(["f"])
        self.write_dump(self.unit(1, "f", [("l_f", INSIDE)]), end=False)
        self.assertFails(self.run_script("census"), "truncated dump")
        self.assertFails(self.run_script("show", MODULE, "f"), "truncated dump")

    def test_name_mismatch(self):
        self.report(["f"])
        self.write_dump([f"NAME\t1\tl_g\tg\t{fc.encode(['g'])}", f"FN\t1\t{ident('l_g')}\t{INSIDE}"])
        self.assertFails(self.run_script("census"), "not the requested")
        self.assertFails(self.run_script("show", MODULE, "f"), "not the requested")

    # Fingerprints and the requested inventory

    def test_stale(self):
        self.report(["f"])
        self.write_dump(self.unit(1, "f", [("l_f", INSIDE)]), digest="0" * 64)
        self.assertFails(self.run_script("census"), "stale dump")
        self.assertFails(self.run_script("show", MODULE, "f"), "stale dump")

    def test_requested_missing(self):
        self.report(["f", "g", "h"])
        self.write_dump(self.unit(1, "f", [("l_f", INSIDE)]) + ["ERR\t2\tevaluate"] +
                        [f"NAME\t3\tl_h\th\t{fc.encode(['h'])}", f"FN\t3\t{ident('l_other')}\t{INSIDE}"])
        run = self.run_script("census")
        self.assertFails(run, "NOT MEASURED  Fake.Census  g: recording or evaluation error: evaluate")
        self.assertIn("NOT MEASURED  Fake.Census  h: C name l_h not defined in the dump", run.stdout)
        self.assertIn("measured: 1 of the 3 requested functions; not measured: 2", run.stdout)

    def test_fingerprint_inputs(self):
        names = [["f"]]
        digest = fc.module_fingerprint(FINGERPRINT, MODULE, None, names)
        self.assertNotEqual(digest, fc.module_fingerprint(FINGERPRINT, MODULE, None, [["f"], ["g"]]))
        self.assertNotEqual(digest, fc.module_fingerprint(dict(FINGERPRINT, dumper="x"), MODULE, None, names))
        self.assertNotEqual(digest, fc.module_fingerprint(dict(FINGERPRINT, sources="x"), MODULE, None, names))
        self.assertNotEqual(digest, fc.module_fingerprint(dict(FINGERPRINT, toolchain="x"), MODULE, None, names))
        self.assertEqual(digest, fc.module_fingerprint(dict(FINGERPRINT, tree="/elsewhere"), MODULE, None, names))
        self.assertEqual(digest, fc.module_fingerprint(dict(FINGERPRINT, script="x"), MODULE, None, names))
        self.assertEqual(FINGERPRINT["script"], fc.file_hash(SCRIPT))
        self.report(["f"])
        self.write_dump(self.unit(1, "f", [("l_f", INSIDE)]))
        run = self.run_script("census")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn(f"census script SHA-256 {fc.file_hash(SCRIPT)[:16]}", run.stdout)

    # Address-taken functions and indirect calls

    def test_closure(self):
        self.report(["f", "g", "h"])
        # f calls an external and takes the address of the outside function l_cb
        alloc = f"(var {ident('lean_alloc_closure')} (fun ((ptr (void))) (void)))"
        f_body = function(f"(seq (call {alloc} ({var('l_cb')})) (return))")
        # g makes an indirect call and calls no external; l_cb's address is taken by l_k
        g_body = function(f"(call (temp 1 (ptr {VOID})) ())")
        k_body = function(f"(set {var('l_cb')})")
        # h calls only an internal function inside the fragment
        h_body = function(f"(call {var('l_leaf')} ())")
        self.write_dump(self.unit(1, "f", [("l_f", f_body), ("l_cb", OUTSIDE)], ["lean_alloc_closure"]) +
                        self.unit(2, "g", [("l_g", g_body), ("l_k", k_body), ("l_cb", OUTSIDE)]) +
                        self.unit(3, "h", [("l_h", h_body), ("l_leaf", INSIDE), ("l_cb", OUTSIDE)]))
        run = self.run_script("census", "--json", os.path.join(self.directory.name, "out.json"))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        with open(os.path.join(self.directory.name, "out.json")) as handle:
            rows = {r["name"]: r for r in json.load(handle)["functions"]}
        self.assertEqual(rows["f"]["direct"]["blockers"], [])
        self.assertEqual(rows["f"]["clight"]["blockers"], [])
        self.assertEqual(rows["f"]["callback"]["blockers"], ["Sbuiltin external:foo"])
        self.assertEqual(rows["g"]["direct"]["blockers"], [])
        self.assertEqual(rows["g"]["clight"]["blockers"], ["Sbuiltin external:foo"])
        self.assertEqual(rows["g"]["clight"]["indirect"], ["l_g"])
        for mode in fc.MODES:
            self.assertEqual(rows["h"][mode]["blockers"], [])
        self.assertIn("own body in stmt_fragment: 3 / 3", run.stdout)
        self.assertIn("by direct calls (its recording and the lean.h header) in stmt_fragment: 3 / 3", run.stdout)
        self.assertIn("unit) in stmt_fragment: 2 / 3", run.stdout)
        self.assertIn("is called) in stmt_fragment: 1 / 3", run.stdout)
        show = self.run_script("show", MODULE, "f")
        self.assertEqual(show.returncode, 0, show.stdout + show.stderr)
        self.assertIn("function l_cb (recording; address taken): outside: Sbuiltin external:foo", show.stdout)
        self.assertFails(self.run_script("show", MODULE, "absent"), "is not a measured certified function")


    # The first case of a switch and the first argument of a builtin

    def test_list_nodes(self):
        direct, taken = set(), set()
        body = fc.parse(f"(switch (temp 1 (int)) ((call {var('l_first')} ()) (seq (call {var('l_second')} ()) "
                        f"(break))))")
        self.assertFalse(fc.uses(body, direct, taken))
        self.assertEqual(direct, {ident("l_first"), ident("l_second")})
        direct, taken = set(), set()
        body = fc.parse(f"(seq (builtin external:foo ({var('l_a')} {var('l_b')})) (switch (temp 1 (int)) "
                        f"((call (temp 2 (ptr {VOID})) ()))))")
        self.assertTrue(fc.uses(body, direct, taken))
        self.assertEqual(taken, {ident("l_a"), ident("l_b")})
        found = []
        fc.accesses(fc.parse("(call (temp 1 (int)) ((deref (temp 2 (int)) (int)) (field (temp 3 (int)) (int))))"),
                    found)
        self.assertEqual([e[0] for e in found], ["deref", "field"])

    def test_switch_closure(self):
        # f's only call is in the first case of its switch; the callee is outside the fragment
        self.report(["f", "g"])
        f_body = function(f"(switch (temp 1 (int)) ((call {var('l_cb')} ()) (return)))")
        # g passes the address of an outside function as the first argument of a builtin
        g_body = function(f"(seq (builtin external:bar ({var('l_cb')})) (call (temp 1 (ptr {VOID})) ()))")
        self.write_dump(self.unit(1, "f", [("l_f", f_body), ("l_cb", OUTSIDE)]) +
                        self.unit(2, "g", [("l_g", g_body), ("l_cb", OUTSIDE)]))
        run = self.run_script("census", "--json", os.path.join(self.directory.name, "out.json"))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        with open(os.path.join(self.directory.name, "out.json")) as handle:
            rows = {r["name"]: r for r in json.load(handle)["functions"]}
        self.assertEqual(rows["f"]["direct"]["blockers"], ["Sbuiltin external:foo"])
        self.assertEqual(rows["g"]["clight"]["indirect"], ["l_g"])
        self.assertIn("Sbuiltin external:foo", rows["g"]["clight"]["blockers"])


if __name__ == "__main__":
    unittest.main(verbosity=1)
