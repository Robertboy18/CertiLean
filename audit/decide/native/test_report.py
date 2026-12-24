"""Tests of report.py on partial result files: `python3 -B -m unittest test_report` in this directory."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import report

HERE = Path(__file__).resolve().parent


def load(name):
    return json.loads((HERE / name).read_text())


class PartialResultsTest(unittest.TestCase):
    """The report while results-kfirst.json has only some of the goals."""

    @classmethod
    def setUpClass(cls):
        cls.base, cls.fix = load("results.json"), load("results-after.json")
        cls.certified = [r for r in cls.fix["results"]
                         if r["method"] == "certified" and not r["unlimited"]]

    def section(self, records):
        """The section on the new order, from these runs of `certified_decide`; empty without runs."""
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
            table = Path(temp) / "results.md"
            report.main(load("sources.json"), load("corpus.json"), self.base, table,
                        load("sample.json"), None, after=self.fix,
                        kfirst={"commit": "c", "tree": "t", "results": records})
            text = table.read_text()
        return text.partition("## certified_decide with Lean's kernel decision first")[2].split("\n## ")[0]

    def test_no_time(self):
        # A goal that native_decide proves and `certified_decide` from C code does not.
        record = next(r for r in self.certified if r["outcome"] == "failed"
                      and r["id"] not in report.UNPROVABLE)
        proved = dict(record, outcome="proved", route="decide", us=1000, cpu_ms=0, thread_cpu_us=1000)
        before = next(l for l in self.section([proved]).splitlines() if "before, from C code" in l)
        self.assertTrue(before.endswith("| 0 (0%) | 0 | - | - |"), before)

    def test_new_times_are_separate(self):
        record = next(r for r in self.certified if r["outcome"] == "proved")
        section = self.section([dict(record, cpu="second processor")])
        self.assertIn("second processor", section)
        row = next(line for line in section.splitlines() if "now (" in line)
        self.assertTrue(row.endswith("| - | - |"), row)

    def test_no_goal(self):
        # No goal measured yet, and only a goal that no proof reaches.
        self.assertEqual(self.section([]), "")
        record = next(r for r in self.certified if r["id"] in report.UNPROVABLE)
        self.assertIn("proved, of 0 |", self.section([record]))

    def test_any_goal(self):
        for record in self.certified:
            with self.subTest(record["id"]):
                self.section([dict(record, route=record.get("route") or "decide")])


if __name__ == "__main__":
    unittest.main()
