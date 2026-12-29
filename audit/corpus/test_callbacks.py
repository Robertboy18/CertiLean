"""The rule of callbacks.py on small reports."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import callbacks


def entry(name, needs=(), closed="none", member=True, relies=True):
    """A certified function with a claim over every closed set that has the functions `needs`."""
    return {"name": name, "status": "certified",
            "closuresRun": [{"arguments": relies, "reported": True}],
            "worlds": {"member": f"{name}.certified.certified_in" if member else None, "needs": list(needs),
                       "callbacks": "certified" if not needs else "the world has to have " + ", ".join(needs),
                       "callbacksClaim": f"{name}.certified.refines_over_every_world",
                       "callbacksNeeds": list(needs), "closedTerms": closed,
                       "closedTermsText": f"domain: {name} reads a constant" if closed == "domain" else closed}}


def without_claim(name):
    row = entry(name)
    row["worlds"].update(callbacks="lean_apply_n may not call g", callbacksClaim=None, callbacksNeeds=None,
                         closedTerms=None, closedTermsText=None)
    return row


class CallbacksTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)

    def reports(self, *entries, auxiliaries=(), module="M", directory="census"):
        path = self.directory / directory / f"{module}.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        for row in entries:
            row.setdefault("nameComponents", row["name"].split("."))
            row.setdefault("cDigest", "123")
            if world := row.get("worlds"):
                world.setdefault("premises", ["common"])
                world.setdefault("domains", ["complete"])
                world.setdefault("callbacksNeedsComponents", [n.split(".") for n in world["callbacksNeeds"] or []])
        path.write_text(json.dumps({"module": module, "functions": entries, "commit": "a" * 40,
                                    "leanVersion": "4.37.0", "worldPremises": ["common"], "worldDomains": ["complete"],
                                    "auxiliaries": [{"name": name, "nameComponents": name.split(".")} for name in auxiliaries]}))
        return callbacks.Reports([self.directory / "census", self.directory / "needed"])

    def test_no_needs(self):
        reports = self.reports(entry("f"), entry("g", closed="program"), entry("h", closed="domain"))
        self.assertEqual([reports.kind(name)[0] for name in "fgh"], ["certified", "program", "domain"])

    def test_followed_to_the_end(self):
        reports = self.reports(entry("f", ["g"]), entry("g", ["h"]), entry("h"))
        self.assertEqual(reports.kind("f")[0], "certified")
        reports = self.reports(entry("f", ["g"]), entry("g", ["h"]), entry("h", closed="program"))
        self.assertEqual(reports.kind("f"), ("program", "h", ""))
        reports = self.reports(entry("f", ["g"]), entry("g", ["h"]))
        self.assertEqual(reports.kind("f"), ("needs", "h", "no report"))
        self.assertEqual(reports.kind("g"), ("needs", "h", "no report"))

    def test_functions_that_need_each_other(self):
        reports = self.reports(entry("f", ["g"]), entry("g", ["f"], closed="program"), entry("own", ["own"]))
        self.assertEqual(reports.kind("f")[0], "program")
        self.assertEqual(reports.kind("own")[0], "certified")

    def test_worst_closed_term_of_the_chain(self):
        reports = self.reports(entry("f", ["g", "h"], closed="program"), entry("g"), entry("h", closed="domain"))
        self.assertEqual(reports.kind("f"), ("domain", "h", "domain: h reads a constant"))

    def test_needed_function_that_no_set_has(self):
        for bad, why in [(entry("g", member=False), "lean_apply_n may not call it"),
                         (without_claim("g"), "lean_apply_n may not call g"),
                         ({"name": "g", "status": "not certified"}, "not certified"),
                         ({"name": "g", "status": "certified"}, callbacks.NOT_TRIED),
                         ({"name": "g", "status": "certified", "notAdded": [
                             {"step": "local world", "reason": "other"}, {"step": callbacks.STEP, "reason": "limit"}]},
                          "claim over all worlds: limit")]:
            reports = self.reports(entry("f", ["g"]), bad)
            self.assertEqual(reports.kind("f"), ("needs", "g", why))
        # A function that no closure can call has a claim itself.
        self.assertEqual(self.reports(entry("g", member=False)).kind("g")[0], "certified")
        self.assertEqual(self.reports(without_claim("g")).kind("g"), ("none", "g", "lean_apply_n may not call g"))

    def test_premise_on_runs(self):
        self.assertFalse(callbacks.relies({"closuresRun": [{"arguments": True, "reported": False}]}))
        self.assertFalse(callbacks.relies({"closuresRun": None}))
        self.assertTrue(callbacks.relies({"premises": ["ArgumentClosuresRun f"], "closuresRun": []}))
        self.assertTrue(callbacks.relies({"totalReason": "CalleesRun of the callback"}))

    def test_lists_for_the_next_run(self):
        self.reports(entry("f", ["g._boxed", "g._lam_0", "lost"]), entry("k", ["f"], relies=False))
        self.reports(entry("g"), auxiliaries=["g._boxed", "g._lam_0"], module="N")
        lists = self.directory / "lists"
        with redirect_stdout(io.StringIO()) as printed, redirect_stderr(io.StringIO()) as errors:
            callbacks.main([str(self.directory / "census"), "--next", str(lists)])
        self.assertEqual([path.name for path in lists.iterdir()], ["N.txt"])
        self.assertEqual((lists / "N.txt").read_text(), "g._boxed\ng._lam_0\n")
        self.assertIn("no single module has lost", errors.getvalue())
        self.assertIn("2 certified functions rely", printed.getvalue())
        # Their reports go into another directory, where the module has a second report.
        self.reports(entry("g._boxed"), entry("g._lam_0", ["g._boxed"]), module="N", directory="needed")
        reports = self.reports(entry("lost"), module="O", directory="needed")
        self.assertEqual(reports.kind("f")[0], "certified")
        self.assertEqual(reports.undecided(), {})

    def test_needed_function_without_closures(self):
        plain = {"name": "g", "status": "certified", "closuresRun": None}
        self.assertEqual(self.reports(entry("f", ["g"]), plain).undecided(), {"M": ["g"]})
        # The run with `--members` decides it, in whichever order the reports are read.
        self.reports(entry("g", closed="program", relies=False), directory="needed")
        for order in ["census", "needed"], ["needed", "census"]:
            reports = callbacks.Reports([self.directory / name for name in order])
            self.assertEqual((reports.kind("f"), reports.undecided()), (("program", "g", ""), {}))
        with self.assertRaisesRegex(ValueError, "a second row for g"):
            self.reports(plain, directory="needed")

    def test_table(self):
        self.reports(entry("f", ["g"]), entry("g", closed="program", relies=False),
                     {"name": "r", "status": "not certified"})
        table = self.directory / "out.tsv"
        with redirect_stdout(io.StringIO()):
            callbacks.main([str(self.directory / "census"), "--tsv", str(table)])
        self.assertEqual(table.read_text().splitlines(), [
            "module\tname\trelies\tkind\tdecided_by\treason", "M\tf\t1\tprogram\tg\t", "M\tg\t0\tprogram\t\t"])

    def test_mixed_build(self):
        self.reports(entry("f"))
        self.reports(entry("g"), module="N")
        path = self.directory / "census" / "N.json"
        original = json.loads(path.read_text())
        for field, other in [("commit", "b" * 40), ("leanVersion", "4.38.0")]:
            path.write_text(json.dumps({**original, field: other}))
            with self.assertRaisesRegex(ValueError, "different builds"):
                callbacks.Reports([path.parent])

    def test_header_without_recording_is_not_a_member(self):
        row = dict(name="g", status="certified", fragment="header",
                   headerRow={"symbol": "lean_g"}, cDigest=None)
        self.assertFalse(self.reports(row).rows["g"].member)
        with self.assertRaisesRegex(ValueError, "missing C digest"):
            self.reports({**entry("g"), **row})

    def test_membership_requires_the_same_code(self):
        self.reports({"name": "g", "status": "certified"})
        for field, value in [("cDigest", "456"), ("implementationNameComponents", ["h"]),
                             ("nameComponents", ["g", 1])]:
            with self.assertRaisesRegex(ValueError, "conflicting|ambiguous"):
                self.reports({**entry("g"), field: value}, directory="needed")

    def test_companion_conditions(self):
        for field in ["premises", "domains"]:
            bad = entry("g")
            bad["worlds"][field] = ["noOtherThread" if field == "premises" else "unknown"]
            with self.assertRaisesRegex(ValueError, "unsupported world condition"):
                self.reports(entry("f", ["g"]), bad)

    def test_member_conditions(self):
        bad = without_claim("g")
        bad["worlds"]["premises"] = ["noOtherThread"]
        with self.assertRaisesRegex(ValueError, "unsupported world condition"):
            self.reports(entry("f", ["g"]), bad)

    def test_ambiguous_dependency(self):
        bad = entry("f", ["g"])
        bad["worlds"]["callbacksNeedsComponents"] = [["h"]]
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            self.reports(bad, entry("h"))

    def test_independent_executables(self):
        self.reports(entry("main"), entry("f", ["main"]), module="First")
        with self.assertRaisesRegex(ValueError, "conflicting module"):
            self.reports(entry("main", closed="program"), module="Second")
        data = callbacks.Reports([self.directory / "census"], independent=True)
        self.assertNotIn("main", data.rows)
        self.assertEqual(data.kind_of(data.entries["First", "main"])[0], "certified")
        self.assertEqual(data.kind_of(data.entries["Second", "main"])[0], "program")
        self.assertEqual(data.kind("f")[0], "needs")

    def test_two_rows(self):
        self.reports(entry("f"))
        with self.assertRaisesRegex(ValueError, "a second row for f"):
            self.reports(entry("f"), directory="needed")
        with self.assertRaisesRegex(ValueError, "no JSON reports"):
            callbacks.Reports([self.directory / "empty"])


if __name__ == "__main__":
    unittest.main()
