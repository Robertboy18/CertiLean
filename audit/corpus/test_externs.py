import copy
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import externs
from census import RUNS, report_rows

PREMISE = "ByteWrite.Tied caller"


def certified(name, **fields):
    root = f"{name}.certified."
    return {"name": name, "status": "certified", "theorems": [root + "refines"], "total": None,
            "returnsValue": None, "level1Scope": "scope", "level3Scope": None, **fields}


BASE = [
    certified("f", theorems=["f.certified.refines", "f.certified.returns"], total="f.certified.total",
              level3Scope={"runtime": "every"}, domains=["g: n < 2 (T.Step)"]),
    certified("p", premises=[PREMISE],
              listedClaims=[{"role": "trees", "theorem": "p.certified.refines_trees", "premises": []}],
              reachedInitialClaim={"theorem": "p.certified.refines_initial", "premises": [],
                                   "scope": "every initial memory"}),
    certified("a", assumptions=["A.one"]),
    {"name": "r", "status": "not certified", "phase": "G", "reason": "hole",
     "blockers": [{"class": "externCall", "node": "let x := A.b a"}]},
]


class ExternsTest(unittest.TestCase):
    def compare(self, change, allowed=()):
        """The output of the comparison of BASE with BASE after `change` of its entries by name."""
        entries = copy.deepcopy(BASE)
        change({entry["name"]: entry for entry in entries})
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()) as printed:
            sides = []
            for side, functions in (("before", BASE), ("after", entries)):
                directory = Path(temp) / side
                directory.mkdir()
                done = sum(entry["status"] == "certified" for entry in functions)
                (directory / "M.json").write_text(json.dumps(
                    {"module": "M", "functions": functions, "certified": done,
                     "notCertified": len(functions) - done}))
                sides.append(externs.reports(directory, None))
            externs.compare(*sides, set(), frozenset(allowed))
        return printed.getvalue()

    def rejects(self, message, change, allowed=()):
        with self.assertRaisesRegex(ValueError, message):
            self.compare(change, allowed)

    def test_report_inputs(self):
        """The census includes subdirectories, while comparisons need counted top-level reports."""
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
            root = Path(temp)
            sub = root / "sub"
            sub.mkdir()
            old = dict(module="Old", functions=[certified("g")])
            (sub / "Old.json").write_text(json.dumps(old))
            path = root / "M.json"
            doc = dict(module="M", functions=[certified("f")], certified=1, notCertified=0)
            path.write_text(json.dumps(doc))
            self.assertEqual(set(externs.reports(root, None)), {"M"})
            self.assertEqual({r.module for r in report_rows(root)}, {"M", "Old"})
            with self.assertRaisesRegex(ValueError, "incomplete report"):
                externs.reports(sub, None)
            # A matching total cannot hide swapped certification counts.
            path.write_text(json.dumps(dict(doc, certified=0, notCertified=1)))
            for read in (report_rows, lambda d: externs.reports(d, None)):
                with self.assertRaisesRegex(ValueError, "incomplete report"):
                    read(root)

    def test_same(self):
        self.assertIn("Compared 4 functions, 0 regressions, 0 changes to review", self.compare(lambda _: None))

    def test_lost_returns(self):
        self.rejects("M f lost claim f.certified.returns",
                     lambda by: by["f"].update(theorems=["f.certified.refines"]))

    def test_lost_total(self):
        self.rejects("M f lost claim f.certified.total", lambda by: by["f"].update(total=None))

    def test_lost_listed_claim(self):
        self.rejects("M p lost claim p.certified.refines_trees", lambda by: by["p"].pop("listedClaims"))

    def test_closures_run(self):
        row = {"role": "refines", "theorem": "a.certified.refines", "reported": True,
               "hypotheses": ["CalleesRun"], "arguments": True, "built": ["a._lam_0"]}
        printed = self.compare(lambda by: by["a"].update(closuresRun=[row]))
        self.assertIn("review M a closures run of a.certified.refines None -> (True, ['a._lam_0'])", printed)

    def test_new_premise(self):
        self.rejects("1 regressions\nM p new premise of p.certified.refines: CountsReady entry",
                     lambda by: by["p"]["premises"].append("CountsReady entry"))

    def test_other_premise(self):
        self.rejects("new premise of p.certified.refines: CountsReady entry",
                     lambda by: by["p"].update(premises=["CountsReady entry"]))

    def test_new_premise_of_listed_claim(self):
        self.rejects("new premise of p.certified.refines_trees: CountsReady entry",
                     lambda by: by["p"]["listedClaims"][0]["premises"].append("CountsReady entry"))

    def test_new_premise_of_other_reported_claim(self):
        self.rejects("new premise of p.certified.refines_reached: CountsReady entry",
                     lambda by: by["p"].update(
                         theorems=["p.certified.refines", "p.certified.refines_reached"],
                         premises=["CountsReady entry"]))

    def test_new_assumption(self):
        self.rejects("M a new assumption A.two", lambda by: by["a"]["assumptions"].append("A.two"))

    def test_new_assumption_of_listed_claim(self):
        self.rejects("M p new assumption A.two",
                     lambda by: by["p"]["listedClaims"][0].update(assumptions=["A.two"]))
        self.rejects("M f new assumption A.two", lambda by: by["f"].update(
            otherAssumptions=[{"theorem": "f.certified.cell_1.refines", "assumptions": ["A.two"]}]))

    def test_assumption_moves_to_listed_claim(self):
        """The claim with the assumption stays in the report, and one without it gives the verdict."""
        def change(by):
            root = "a.certified."
            by["a"].pop("assumptions")
            by["a"].update(theorems=[root + "refines_graph", root + "refines"], reported=root + "refines_graph",
                           listedClaims=[{"role": "refines", "theorem": root + "refines", "premises": [],
                                          "assumptions": ["A.one"]}])
        self.assertIn("Compared 4 functions, 0 regressions", self.compare(change))

    @staticmethod
    def substitute(by):
        """The assumption `A.fresh` in place of the premise of `p`: the verdict rises."""
        by["p"].update(premises=[], assumptions=["A.fresh"])

    def test_assumption_in_place_of_premise(self):
        self.rejects("1 regressions\nM p new assumption A.fresh", self.substitute)
        self.rejects("M p new assumption A.fresh", self.substitute, ["A.other"])
        self.assertIn("review M p new assumption A.fresh", self.compare(self.substitute, ["A.fresh"]))

    def test_allowed_assumption_replaces_no_premise(self):
        self.rejects("M a new assumption A.two",
                     lambda by: by["a"]["assumptions"].append("A.two"), ["A.two"])
        self.rejects("M f new assumption A.two",
                     lambda by: by["f"].update(assumptions=["A.two"]), ["A.two"])

    def test_assumption_of_new_claim_is_printed(self):
        def change(by):
            by["r"].clear()
            by["r"].update(certified("r", assumptions=["A.one"]))
        self.assertIn("review M r new assumption A.one", self.compare(change))

    def test_changed_role(self):
        self.rejects("1 regressions\nM p changed role of p.certified.refines_trees: trees -> returns",
                     lambda by: by["p"]["listedClaims"][0].update(role="returns"))

    def test_changed_role_of_field(self):
        self.rejects("M f changed role of f.certified.total: total -> warmTotal",
                     lambda by: by["f"].update(total=None, warmTotal="f.certified.total"))

    def test_nested_scope_is_printed(self):
        printed = self.compare(lambda by: by["p"]["reachedInitialClaim"].update(scope="no closures"))
        self.assertIn("review M p reachedInitial p.certified.refines_initial scope "
                      "every initial memory -> no closures", printed)
        self.assertIn("1 changes to review", printed)

    def test_listed_scope_is_printed(self):
        printed = self.compare(lambda by: by["p"]["listedClaims"][0].update(scope="no closures"))
        self.assertIn("review M p trees p.certified.refines_trees scope None -> no closures", printed)

    def test_listed_domain_is_printed(self):
        printed = self.compare(lambda by: by["p"]["listedClaims"][0].update(domains=["reachedNumbers: below 2^63"]))
        self.assertIn("review M p trees p.certified.refines_trees domains None -> ['reachedNumbers: below 2^63']", printed)

    def test_argument_domains_are_printed(self):
        def restrict(by):
            by["a"]["argumentDomains"] = ["scalar"]
            by["p"]["listedClaims"][0]["argumentDomains"] = ["bounded"]
        printed = self.compare(restrict)
        self.assertIn("review M a argumentDomains None -> ['scalar']", printed)
        self.assertIn("review M p trees p.certified.refines_trees argumentDomains None -> ['bounded']", printed)
        self.assertIn("2 changes to review", printed)

    def test_new_runs_of_initializers(self):
        """They are no premise of the report, and a claim that assumes them says less all the same."""
        runs = {"initializersRun": ["f._closed_1"]}
        self.rejects("M f verdict done -> initializers", lambda by: by["f"].update(runs))
        self.rejects(f"new premise of p.certified.refines_trees: {RUNS}", lambda by: by["p"]["listedClaims"][0].update(runs))

    def test_unclassified(self):
        self.rejects("M p unclassified claim p.certified.refines",
                     lambda by: (by["p"].pop("premises"), by["p"].update(claim="unclassified")))

    def test_lower_verdict(self):
        self.rejects("M f verdict done -> left", lambda by: by["f"].update(
            status="not certified", phase="G", reason="hole", blockers=[]))

    def test_improvements(self):
        def change(by):
            by["p"].update(theorems=["p.certified.refines", "p.certified.refines_assumed"],
                           premises=[], assumptions=["A.one"])
            by["p"]["listedClaims"].append(
                {"role": "refines", "theorem": "p.certified.refines", "premises": [PREMISE]})
            by["a"].pop("assumptions")
            by["r"].clear()
            by["r"].update(certified("r", premises=["CountsReady entry"]))
        self.assertIn("Compared 4 functions, 0 regressions", self.compare(change, ["A.one"]))

    def test_scopes_and_domains_are_printed(self):
        printed = self.compare(lambda by: by["f"].update(level1Scope="other", domains=[]))
        self.assertIn("review M f level1Scope scope -> other", printed)
        self.assertIn("review M f domains ['g: n < 2 (T.Step)'] -> []", printed)
        self.assertIn("2 changes to review", printed)


if __name__ == "__main__":
    unittest.main()
