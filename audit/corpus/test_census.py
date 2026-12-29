import csv
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import census


class CensusTest(unittest.TestCase):
    def test_unclassified(self):
        row = census.report_row("M", {"name": "f", "status": "certified", "claim": "unclassified"})
        self.assertEqual((row.status, row.labels, row.reason), ("premise", (), "unclassified"))

    def test_assumed(self):
        row = census.report_row("M", {"name": "f", "status": "certified", "assumptions": ["A.callee"]})
        self.assertEqual((row.status, row.labels), ("assumed", ("A.callee",)))
        row = census.report_row("M", {"name": "g", "status": "certified", "assumptions": ["A.callee"],
                                      "premises": ["CountsReady entry"]})
        self.assertEqual((row.status, row.labels), ("premise", ("CountsReady entry", "A.callee")))

    def test_initializers(self):
        """A claim that assumes runs of initializers is not done, and its row says so beside any other condition."""
        cases = [({}, "initializers", (census.RUNS,)),
                 ({"assumptions": ["A.callee"]}, "initializers", (census.RUNS, "A.callee")),
                 ({"premises": ["CountsReady entry"]}, "premise", ("CountsReady entry", census.RUNS))]
        rows = [census.report_row("M", {"name": f"f{n}", "status": "certified", "initializersRun": ["f._closed_1"], **more})
                for n, (more, _, _) in enumerate(cases)]
        self.assertEqual([(row.status, row.labels) for row in rows], [(status, labels) for _, status, labels in cases])
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()) as printed:
            table = Path(temp) / "out.tsv"
            census.summarize(rows, table)
            with table.open(encoding="utf-8", newline="") as stream:
                written = [(row["status"], row["labels"]) for row in csv.DictReader(stream, dialect="excel-tab")]
        self.assertEqual(written, [(status, " + ".join(labels)) for _, status, labels in cases])
        self.assertIn(f"initializers {census.RUNS} listed 2 sole label 1", printed.getvalue())

    def test_assumption_of_another_claim(self):
        listed = {"role": "reached", "theorem": "f.certified.refines_assumed", "premises": [], "assumptions": ["A.callee"]}
        named = {"theorem": "f.certified.cell_1.refines", "assumptions": ["A.cell"]}
        entry = {"name": "f", "status": "certified", "listedClaims": [listed], "otherAssumptions": [named]}
        row = census.report_row("M", entry)
        self.assertEqual((row.status, row.labels), ("done", ()))
        self.assertEqual(census.stated_assumptions(entry), {"A.callee", "A.cell"})
        self.assertEqual(census.stated_assumptions({"assumptions": ["A.callee"]}), {"A.callee"})

    def test_report(self):
        call = {"body": "f", "class": "otherModuleCall", "node": "let x := A.«has space» a"}
        entries = [
            {"name": "f", "status": "not certified", "phase": "G", "reason": "hole",
             "blockers": [call, call]},
            {"name": "g", "status": "not certified", "phase": "G", "reason": "hole",
             "blockers": [call, {"body": "g", "class": "rc", "node": "dec a"}]},
            {"name": "h", "status": "certified", "total": "h.certified.total",
             "level3Scope": {"runtime": "dispatcher"}, "blockers": [call]},
            {"name": "j", "status": "certified", "premises": ["CountsReady entry"],
             "fragment": "counted", "totalReason": "dependent result"},
            {"name": "k", "status": "not certified", "phase": "R", "reason": "extern",
             "blockers": None},
            {"name": "v", "status": "certified", "fragment": "groundConstant",
             "staticReadback": "v.certified.groundDecoded"},
        ]
        report = {"module": "M", "functions": entries, "auxiliaries": [{"name": "aux"}]}
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()) as printed:
            directory = Path(temp)
            (directory / "M.json").write_text(json.dumps(report))
            rows = census.report_rows(directory)
            self.assertEqual(len(rows), 6)
            self.assertFalse(rows[5].level3)
            self.assertEqual(rows[5].static_readback, "v.certified.groundDecoded")
            self.assertEqual(rows[2].status, "done")
            self.assertTrue(rows[2].level3)
            self.assertEqual(rows[3].status, "premise")
            self.assertEqual(rows[4].labels, ())
            census.summarize(rows, directory / "out.tsv")
            with (directory / "out.tsv").open(encoding="utf-8", newline="") as stream:
                result = next(r for r in csv.DictReader(stream, dialect="excel-tab") if r["function"] == "j")
            self.assertEqual((result["fragment"], result["totalReason"]), ("counted", "dependent result"))
            self.assertIn("Lean source → static C data 1", printed.getvalue())
            self.assertNotIn("Missing source proof 1 groundConstant", printed.getvalue())
            self.assertIn("A.«has space» callers 2 sole listed target and class 1", printed.getvalue())
            self.assertIn("otherModuleCall listed 2 sole label 1", printed.getvalue())
            (directory / "copy.json").write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, "Duplicate report"):
                census.report_rows(directory)

    def test_two_callees_one_class(self):
        nodes = [{"class": "externCall", "node": f"let x := {fn} a"} for fn in ["a.b", "a.c"]]
        row = census.report_row("M", {"name": "f", "status": "not certified", "phase": "G",
                                      "reason": "hole", "blockers": nodes})
        with redirect_stdout(io.StringIO()) as output:
            census.summarize([row], None)
        self.assertEqual(output.getvalue().count("sole listed target and class 0"), 2)

    def test_duplicate_function(self):
        row = census.Row("M", "f", "done")
        with self.assertRaisesRegex(ValueError, "Duplicate function"):
            census.summarize([row, row], None)

    def test_site(self):
        release = '/CertiLean/commit/' + 'a' * 40
        index = release + '<a href="progress-M.html">M</a>' + (
            '<p class="overall-n">certified (1 of 3, 1 of them at level 3) '
            'under a premise (1) left (1)</p>')
        group = release + (
            '<p class="overall-n">certified (1) under a premise (1) left (1)</p>'
            '<details open><summary><code>M</code><span>33% of 3</span></summary><ul class="fns">'
            '<li class="done"><code>f&amp;g</code> <span>level 3</span></li>'
            '<li class="premise"><code>p</code> <span>CountsReady, ArgumentsReady</span></li>'
            '<li class="left"><code>q</code> <span>cases + rc</span></li></ul></details>')
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
            directory = Path(temp)
            (directory / "progress.html").write_text(index)
            page = directory / "progress-M.html"
            page.write_text(group)
            rows = census.site_rows(directory)
            self.assertEqual(rows[0].name, "f&g")
            self.assertEqual(rows[1].labels, ("CountsReady", "ArgumentsReady"))
            self.assertEqual(rows[2].labels, ("cases", "rc"))
            for bad in [group.replace(release, ""), group.replace("of 3", "of 4"),
                        group.replace("left (1)", "left (2)"), group.replace("level 3", "")]:
                page.write_text(bad)
                with self.assertRaises(ValueError):
                    census.site_rows(directory)


if __name__ == "__main__":
    unittest.main()
