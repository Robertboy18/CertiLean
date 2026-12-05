#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""Tests of the input side of audit/bridge/census/rocq_check.py (no Lean or Rocq run).

    python3 audit/bridge/census/test_rocq_check.py

* `source_identifier` is LeanCodegen.ToClight.LP64.sourceIdentifier: its value at
  `_init_l_boolToProp` is the identifier that ClightDump.lean --rocq printed for the callee of
  Init.Coe's boolToProp (its ROCQ line at 361a6b173), and `source_name` inverts it and
  refuses every value that no printable name without `"` encodes;
* `rewrite` turns positive and string chains into `(I "name")`, `(P n)` and string literals,
  keeps a string with a non-printable character as it is, and `unrewrite` gives the rendered
  text back;
* `Terms` names a repeated subterm only when its text determines its type (a bare `nil` or
  `None` list is never named) and defines every name before its first use;
* `chunked` cuts a list into pieces of at most 100 elements;
* the value pattern reads Rocq's printed tuples (with and without `%nat`);
* the script exits 1 at a module with no certified function in the corpus reports.
"""
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rocq_check as rc  # noqa: E402

# The callee field of the ROCQ line of boolToProp (ClightDump.lean --rocq, Init.Coe, 361a6b173): the
# constant's initializer _init_l_boolToProp.
BOOL_TO_PROP = int("2433766840042451534444845200942009108285231331811074072143518987324781466119177733301856021818619942561031689306112")


def pos(v):
    out = "LeanClight.positive_one"
    for b in bin(v)[3:]:
        out = f"(LeanClight.positive_bit{b} {out})"
    return out


def string(s):
    out = "String.EmptyString"
    for c in reversed(s):
        bits = " ".join("true" if ord(c) >> i & 1 else "false" for i in range(8))
        out = f"(String.String (Ascii.Ascii {bits}) {out})"
    return out


class Identifiers(unittest.TestCase):
    def test_source_identifier_is_lean(self):
        self.assertEqual(rc.source_identifier("_init_l_boolToProp"), BOOL_TO_PROP)

    def test_source_name(self):
        for name in ("l_boolToProp", "lean_ctor_get", "m_cs_sz", "a"):
            self.assertEqual(rc.source_name(rc.source_identifier(name)), name)
        self.assertIsNone(rc.source_name(rc.source_identifier("x") + 1))     # odd: a fresh identifier
        self.assertIsNone(rc.source_name(rc.source_identifier("a\"b")))      # a quote
        self.assertIsNone(rc.source_name(rc.source_identifier("a\x01")))     # not printable
        self.assertIsNone(rc.source_name(2))                                  # the empty name
        self.assertIsNone(rc.source_name(12))                                 # not 21-bit groups


class Rewrite(unittest.TestCase):
    def test_round_trip(self):
        f, box, quoted = pos(rc.source_identifier("f")), string("lean_box"), string('say "hi"')
        text = (f"(LeanClight.make_program_input (cons (pair {f} "
                f"(LeanClight.external_function_runtime {box} {quoted})) "
                f"(cons {pos(7)} nil)) nil {pos(1)})")
        out = rc.rewrite(text)
        self.assertIn('(I "f")', out)
        self.assertIn('"lean_box"%string', out)
        self.assertIn('"say ""hi"""%string', out)
        self.assertIn("(P 7)", out)
        self.assertIn("(P 1)", out)
        self.assertNotIn("positive_bit", out)
        self.assertEqual(rc.unrewrite(out), text)

    def test_non_printable_string_kept(self):
        text = f"(LeanClight.external_function_runtime {string('a' + chr(10))})"
        out = rc.rewrite(text)
        self.assertIn("String.String", out)
        self.assertEqual(rc.unrewrite(out), text)


class Sharing(unittest.TestCase):
    def test_named_once_and_defined_before_use(self):
        terms = rc.Terms()
        attr = "(LeanClight.make_attr false None)"
        long_type = f"(LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.signed {attr})"
        roots = []
        for k in (1, 2):
            roots.append((k, terms.parse(f"(LeanClight.make_program_input (cons {long_type} nil) nil nil (P {k}))")))
        handle = io.StringIO()
        names = rc.emit(terms, roots, handle)
        text = handle.getvalue()
        self.assertEqual(names, ["u1", "u2"])
        self.assertEqual(text.count("LeanClight.intsize_i32"), 1)
        defined = set()
        for line in text.splitlines():
            m = re.match(r"Definition (\w+)", line)
            used = set(re.findall(r"\bt\d+\b", line.split(":=", 1)[1]))
            self.assertTrue(used <= defined, line)
            defined.add(m.group(1))
        self.assertNotIn("Definition t0 := (nil)", text)

    def test_undetermined_not_named(self):
        terms = rc.Terms()
        node = terms.parse("(cons (cons nil nil) (cons (cons nil nil) nil))")
        handle = io.StringIO()
        rc.emit(terms, [(1, node)], handle, threshold=1)
        self.assertEqual(handle.getvalue().count("Definition t"), 0)


class Output(unittest.TestCase):
    def test_chunked(self):
        text = rc.chunked("xs", "list nat", [str(i) for i in range(250)])
        self.assertEqual(text.count("Definition xs_"), 3)
        self.assertIn("Definition xs : list nat := (app xs_1 (app xs_2 (app xs_3 nil))).", text)
        self.assertEqual(max(line.count("(cons") for line in text.splitlines()), 100)

    def test_values(self):
        log = ("     = (true, true, true, true, true, true, 2%nat)\n     : bool * bool * bool * bool * bool * bool * nat\n"
               "     = (false, false, false, false, false, false, 0)\n     : bool * bool * bool * bool * bool * bool * nat\n")
        values = [tuple(x.strip() for x in m.group(1).split(",")) for m in rc.PARTS.finditer(log)]
        self.assertEqual(values, [("true",) * 6 + ("2",), ("false",) * 6 + ("0",)])

    def test_missing_module_exits_1(self):
        with tempfile.TemporaryDirectory() as tmp:
            with open(os.path.join(tmp, "Fake.Census.json"), "w") as handle:
                json.dump({"module": "Fake.Census", "functions": [
                    {"nameComponents": ["f"], "status": "certified"}]}, handle)
            run = subprocess.run([sys.executable, os.path.join(HERE, "rocq_check.py"), "--corpus", tmp,
                                  "--out", os.path.join(tmp, "out"), "Not.There"], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn("no certified function", run.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=1)
