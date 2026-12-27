"""Tests of report.py: `python3 -B -m unittest test_report` in this directory."""

import argparse
import json
import pathlib
import tempfile
import unittest
from unittest import mock
from xml.etree import ElementTree

import plots
import report
import run

LISTED = run.load(run.GOALS, {})
OLD, NEW, REST = ([i for i in LISTED[k] if i not in LISTED["no_proof"]] for k in run.GROUPS)
CODE, LATER = "0123456789abcdef", "fedcba9876543210"


def proof(goal, route="decide", **fields):
    return dict({"id": goal, "method": "certified", "outcome": "proved", "route": route, "message": None,
                 "cpu": "a processor", "code": CODE, "axioms": ["propext"],
                 "thread_cpu_us": 20000, "cpu_ms": 10, "goal_cpu_seconds": 1.0, "peak_rss_mb": 2000}, **fields)


class PlotTest(unittest.TestCase):
    def test_counts_and_routes(self):
        # A failed, excluded goal still prevents replacement of a use shared with a proved goal.
        corpus = {"goals": [{"id": i, "project": "sample", "file": "x", "occ": int(i == "c")}
                            for i in "abc"]}
        listed = dict.fromkeys(run.GROUPS, [])
        listed[run.GROUPS[0]] = list("abc")
        listed["no_proof"] = {"b": "no equation"}
        files = {m: {"results": [proof("a"), proof("b", outcome="failed"),
                                 proof("c", "symbolic")]} for m in run.METHODS}
        charts = plots.render(files, listed, corpus)
        self.assertIn(">1 / 2<", charts["replacement.svg"])
        self.assertIn(">2 / 2<", charts["goals.svg"])
        self.assertIn("Direct check 1", charts["goals.svg"])
        self.assertIn("Symbolic evaluation 1", charts["goals.svg"])
        self.assertIn("same 2 solved goals", charts["timing.svg"])
        for svg in charts.values():
            root = ElementTree.fromstring(svg)
            self.assertEqual(root.get("role"), "img")
            for tag in ("title", "desc"):
                self.assertTrue(root.findtext("{http://www.w3.org/2000/svg}" + tag))

    def test_no_matched_times(self):
        files = {m: {"results": []} for m in run.METHODS}
        self.assertEqual(plots.render(files, LISTED, run.load(run.CORPUS, {})), {})


class ReportTest(unittest.TestCase):
    def text(self, **results):
        """The report on these runs."""
        code = {CODE: "2026-12-25", LATER: "2026-12-26"}
        files, others = ({m: {"results": results.get(m, []), **({} if m in run.LEANS else {"code": code})} for m in ms}
                         for ms in (run.METHODS, run.OTHERS))
        return report.text(files, others, LISTED, run.load(run.CORPUS, {}), run.control_goals(),
                           run.load(run.SOURCES, {}), run.load(run.HERE / "sample.json", {}))

    def rows(self, start, **results):
        """The rows of the report on these runs that begin with `start`, as lists of cells."""
        return [[c.strip() for c in line.strip("| ").split(" | ")] for line in self.text(**results).splitlines()
                if line.startswith(f"| {start}")]

    def test_elapsed(self):
        """Count only matched successes, even when the omitted record is the fastest."""
        def timings(method, times):
            return {i: dict(proof(i), method=method, us=u, kernel_us=100) for i, u in zip(OLD, times)}

        rows = {m: timings(m, t) for m, t in (
            ("native", [3000, 4000, 2000, 5000]), ("certified", [3000, 2000, 100, 100]),
            ("fast", [2000, 2000, 9000]))}
        rows["fast"][OLD[2]]["outcome"] = "failed"
        result = list(report.elapsed(rows, OLD))
        self.assertIn("| `certified_decide` | 2 | 2.50 | 0.10 | 1 |", result)
        self.assertIn("| `certified_decide +fast` | 2 | 2.00 | 0.10 | 2 |", result)

    def test_counts(self):
        failed = proof(OLD[1], outcome="failed", route=None, message="no\nproof | here")
        both = report.also_controls(run.load(run.CORPUS, {}), run.control_goals())
        same = report.repeats(LISTED, run.load(run.CORPUS, {}), run.control_goals())
        fresh, control, repeated = (next(i for i in REST if (i in both, i in same) == b)
                                    for b in ((False, False), (True, True), (False, True)))
        rows = self.rows("", fast=[proof(OLD[0]), failed, proof(NEW[0]), proof(fresh), proof(control), proof(repeated)])
        for row in (["Goals", "`certified_decide +fast`"], ["Public goals", "5 / 6"], ["First 92 public goals", "1 / 2"],
                    ["The other 258 public goals", "4 / 4"], ["of these, 157 never used to develop the tactic", "1 / 1"],
                    ["Lean's own tests", "-"]):
            self.assertIn(row, rows)
        self.assertIn([f"`{OLD[1]}`", "failed", "no proof \\| here"], self.rows("", certified=[failed]))

    def test_goals_with_an_earlier_statement(self):
        """Statements are compared as Lean prints them, and corpus.json has every control in print."""
        corpus, controls = run.load(run.CORPUS, {}), run.control_goals()
        self.assertEqual(len(report.also_controls(corpus, controls)), len(controls))
        self.assertIn("lean4/tests/elab/foldlUnsafe_bug.lean#2.0", report.repeats(LISTED, corpus, controls))

    def test_goals_in_files_with_a_goal_we_used(self):
        goals = report.never_used(LISTED, run.load(run.CORPUS, {}), run.control_goals())
        known = report.used_files(LISTED, run.load(run.CORPUS, {}), run.control_goals())
        near, far = ([i for i in goals if (i in known) == b and i not in LISTED["no_proof"]] for b in (True, False))
        self.assertEqual((len(near), len(far)), (104, 32))
        self.assertTrue(known.issuperset(OLD + NEW))
        text = self.text(certified=[proof(near[0]), proof(near[1], outcome="failed"), proof(far[0]), proof(OLD[0])])
        self.assertIn("2 lie in a file that also has a goal we used, and `certified_decide` proves 1 of these. "
                      "It proves 1 of the 1 from other files.", text)

    def test_goals_without_a_proof_do_not_count(self):
        never = next(iter(LISTED["no_proof"]))
        rows = self.rows("Public goals", certified=[proof(OLD[0]), proof(never), proof("controls/1985:9")])
        self.assertEqual(rows[0], ["Public goals", "1 / 1"])

    def test_routes(self):
        rows = self.rows("First 92 public goals, `certified_decide +fast`", fast=[proof(OLD[0], "rewriting"), proof(OLD[1], "symbolic")])
        self.assertEqual(rows[0][1:], ["0", "1", "1", "0", "0"])
        with self.assertRaises(KeyError):
            self.rows("", fast=[proof(OLD[0], "other")])

    def test_code_of_each_row(self):
        runs = [proof(OLD[0]), proof(OLD[1]), proof(OLD[2], code=LATER)]
        self.assertEqual(self.rows("`certified_decide`", certified=runs)[0][2],
                         f"2026-12-25, `{CODE}` (2 goals); 2026-12-26, `{LATER}` (1 goals)")
        self.assertEqual(self.rows("`native_decide`", native=runs)[0][2], "Lean 4.37.0")

    def test_rows_of_a_measurement(self):
        """Each row names the code that it measured, and none for a tactic of Lean itself. A note on two versions of the
        code goes when all goals have run on one."""
        with tempfile.TemporaryDirectory() as out, \
                mock.patch.object(run, "run_goal", lambda goal, method, cap: {"id": goal["id"], "outcome": "proved"}):
            out = pathlib.Path(out)

            def measure(code, **options):
                with mock.patch.object(run, "code_hash", lambda method: f"{code} {method}"):
                    run.cmd_measure(argparse.Namespace(**{**dict(methods=["certified", "observed", "kernel"], goals=["old"], first=2,
                                                                 only=None, force=False, jobs=1, out=out), **options}))
                return {m: json.loads((out / {**run.METHODS, **run.OTHERS}[m][0]).read_text()) for m in ("certified", "observed", "kernel")}

            files = measure("one")
            for method in ("certified", "observed"):
                self.assertEqual({r["code"] for r in files[method]["results"]}, {f"one {method}"})
                self.assertEqual(list(files[method]["code"]), [f"one {method}"])
            self.assertNotIn("code", files["kernel"])
            self.assertEqual([sorted(r) for r in files["kernel"]["results"]], [["cpu", "id", "outcome"]] * 2)
            path = out / run.METHODS["certified"][0]
            path.write_text(json.dumps(dict(files["certified"], note="Two versions.")))
            both = measure("two", methods=["certified"], first=1, force=True)["certified"]
            self.assertEqual((set(both["code"]), both["note"]), ({"one certified", "two certified"}, "Two versions."))
            one = measure("two", methods=["certified"], force=True)["certified"]
            self.assertEqual((list(one["code"]), "note" in one), (["two certified"], False))

    def test_the_hash_of_the_code(self):
        """It depends on the code of the imported modules only."""
        with tempfile.TemporaryDirectory() as root:
            root = pathlib.Path(root)
            (root / "CertiLean/Tactic").mkdir(parents=True)
            (root / "CertiLean/Tactic/Decide.lean").write_text("import CertiLean.A\nimport Lean\n/-- One. -/\ndef x' := 1\n")

            def code(a, other=""):
                (root / "CertiLean/A.lean").write_text(a)
                (root / "CertiLean/B.lean").write_text(other)
                run.module_code.cache_clear()
                with mock.patch.object(run, "ROOT", root):
                    self.assertEqual(set(run.code_of("certified")), {"CertiLean.Tactic.Decide", "CertiLean.A"})
                    return run.code_hash("certified")

            one = code('def a := "-- x" /- y /- z -/ -/\n')
            self.assertEqual(one, code('-- A comment.\n\ndef a := "-- x"  -- another\n', "def b := 2"))
            self.assertNotEqual(one, code('def a := "-- z"\n'))
        run.module_code.cache_clear()

    def test_files_of_another_directory(self):
        """`report`, `check` and `lost` read the directory that they are given, and want every results file there."""
        with tempfile.TemporaryDirectory() as out:
            out = pathlib.Path(out)
            for m, (file, _) in run.METHODS.items():
                rows = [proof(OLD[0], method=m), proof(OLD[1], method=m, outcome="failed")]
                (out / file).write_text(json.dumps({"results": rows, **({} if m in run.LEANS else {"code": {CODE: "2026-12-25"}})}))
            run.cmd_report(argparse.Namespace(out=out))
            self.assertIn("| Public goals | 1 / 2 | 1 / 2 | 1 / 2 | 1 / 2 | 1 / 2 |", (out / run.TABLE).read_text())
            for name in ("goals.svg", "timing.svg", "replacement.svg"):
                self.assertTrue((out / name).is_file())
                self.assertIn(f"]({name})", (out / run.TABLE).read_text())
            (out / run.METHODS["fast"][0]).unlink()
            for call in (lambda: run.cmd_report(argparse.Namespace(out=out)), lambda: run.cmd_check(argparse.Namespace(out=out)),
                         lambda: run.cmd_lost(argparse.Namespace(methods=[str(out)], out=out))):
                with self.assertRaises(SystemExit) as stop:
                    call()
                self.assertEqual(stop.exception.code, f"{out} has no results-fast.json")

    def test_note_on_the_code(self):
        self.assertNotIn("Two versions.", self.text(certified=[proof(OLD[0])]))
        files = {m: {"results": [], "note": "Two versions."} for m in run.METHODS}
        text = report.text(files, {m: {} for m in run.OTHERS}, LISTED, run.load(run.CORPUS, {}), run.control_goals(),
                           run.load(run.SOURCES, {}), run.load(run.HERE / "sample.json", {}))
        self.assertEqual(text.count("Two versions."), 1)

    def test_what_stopped_a_run(self):
        message = ("certified_decide could not prove `a = b`.\n  direct check: stopped at `f`,\n    a partial definition\n"
                   "  symbolic evaluation: the recursion is deeper than 65536\n  C: no claim\n"
                   "  C, with the literals as parameters: no run\nFor the full reasons, use `certified_decide +verbose`.")
        self.assertEqual(report.what_stopped(message), "direct check: stopped at `f`, a partial definition; "
                         "symbolic evaluation: the recursion is deeper than 65536; C: no claim; "
                         "C, with the literals as parameters: no run")
        self.assertEqual(report.what_stopped("certified_decide\n  symbolic evaluation: <SymM default value>"), "symbolic evaluation: ended without a message")
        self.assertEqual(report.what_stopped("no result within 600 s\nof CPU time"), "no result within 600 s of CPU time")

    def test_cost(self):
        stopped = proof(OLD[1], outcome="timeout", thread_cpu_us=None, goal_cpu_seconds=600.4)
        rows = self.rows("Public goals, `certified_decide`", certified=[proof(OLD[0]), stopped])
        self.assertEqual(rows[1][1:5], ["1", "0.020", "0.020", "0.020"])
        self.assertEqual(rows[2][1:5], ["1", "601", "601", "601"])
        self.assertEqual(report.spread([6, 1, 3, 2, 5, 4]), [3, 6, 6])
        self.assertEqual(report.spread(range(1, 21)), [10, 18, 20])
        self.assertEqual([report.bound(x) for x in (0.0301, 0.03, 1.21, 1.2, 170.2, 170)], ["0.031", "0.030", "1.3", "1.2", "171", "170"])

    def test_facts_of_the_readme(self):
        out = len(LISTED["no_proof"])
        runs = [proof(OLD[0]), proof(NEW[0], thread_cpu_us=3000000), proof(OLD[1], outcome="failed"),
                proof(next(iter(LISTED["no_proof"])))]
        files = {m: {"results": runs if m == "certified" else []} for m in run.METHODS}
        files["kernel"]["results"] = [proof(OLD[0])]
        files["c"]["results"] = [proof(OLD[1], "root"), proof(OLD[0], outcome="failed")]
        table, goals, never, share, origin, tests, compiled, both, lean, alone, uses, kernel, cost = report.facts(
            files, LISTED, run.load(run.CORPUS, {}), run.control_goals())
        self.assertIn("| Public goals | 1 / 1 | 2 / 3 | - | 1 / 2 |", table.splitlines())
        self.assertEqual(compiled, "None of these 2 proofs needed the C code")
        self.assertEqual(lean, "The kernel evaluated 2 of the decisions directly, 0 took symbolic evaluation and 0 took rewriting")
        use = {g["id"]: (g["project"], g["file"], g["occ"]) for g in run.load(run.CORPUS, {})["goals"]}
        goals_of = {}
        for i in (i for k in run.GROUPS for i in LISTED[k]):
            goals_of.setdefault(use[i], set()).add(i)
        whole = sum(ids <= {r["id"] for r in runs if r["outcome"] == "proved"} for ids in goals_of.values())
        self.assertGreater(whole, 0)
        self.assertEqual(uses, f"The {len(OLD) + len(NEW) + len(REST) + out} goals come from {len(goals_of)} uses of `native_decide`, "
                         f"and `certified_decide` proves every measured goal of {whole} of them")
        self.assertEqual(alone, f"alone it proves 1 of the {len(OLD) + len(NEW) + len(REST)} public goals")
        self.assertEqual(tests, "0 of the 116 goals that count in Lean's own tests of `native_decide`")
        self.assertRegex(origin, r"^\d+ of the " + str(len(OLD) + len(NEW) + len(REST)) + " come from the tests of Lean and Mathlib$")
        self.assertRegex(both, r"^[1-9]\d* goals are in both groups and count once here$")
        self.assertEqual(kernel, "It proves every goal that `decide +kernel` proves, and 1 more")
        files["kernel"]["results"] = [proof(OLD[0]), proof(OLD[1])]
        facts = report.facts(files, LISTED, run.load(run.CORPUS, {}), run.control_goals())
        self.assertIn("It proves all but 1 of the goals that `decide +kernel` proves, and 1 more", facts)
        runs[:2] = [proof(OLD[0], "run"), proof(NEW[0], "symbolic", thread_cpu_us=3000000)]
        facts = report.facts(files, LISTED, run.load(run.CORPUS, {}), run.control_goals())
        self.assertIn("Only 1 of these 2 proofs needed the C code", facts)
        self.assertIn("The kernel evaluated 0 of the decisions directly, 1 took symbolic evaluation and 0 took rewriting", facts)
        count = len(OLD) + len(NEW) + len(REST)
        self.assertTrue(goals.startswith(f"{count + out} goals that `native_decide` proves"))
        why = "compute with partial or opaque operations, for which Lean states no equation"
        self.assertEqual(never, f"0 of them are false for their Lean definitions, and {out} {why}")
        runs[-1].update(outcome="failed", route=None, message="certified_decide: the proposition is false: the kernel says so")
        facts = report.facts(files, LISTED, run.load(run.CORPUS, {}), run.control_goals())
        self.assertIn(f"One of them is false for its Lean definitions, and {out - 1} {why}", facts)
        self.assertEqual(share, f"**2 of the other {count} ({200 / count:.0f}%)**")
        self.assertEqual(cost, "Half of the 2 proofs of public goals take at most 0.020 s of CPU time, nine in ten at most 3.0 s, "
                         "and all at most 3.0 s")

    def test_other_runs(self):
        self.assertNotIn("Elab.async", self.text())
        failed = proof(OLD[1], outcome="timeout", route=None)
        text = self.text(certified=[proof(OLD[0]), proof(OLD[1])], observed=[proof(OLD[0], "other"), failed],
                         **{"async": [proof(OLD[0]), failed]})
        self.assertIn("proves [1 of 2 goals](results-async.json)", text)
        self.assertIn(f"- `{OLD[1]}`: timeout, above proved", text)
        self.assertNotIn(f"- `{OLD[0]}`", text)
        self.assertIn("On the first 2 public goals that count, it proves [1](results-native.json)", text)
        control = next(g["id"] for g in run.control_goals() if g["expected"] == "proved")
        for rows in ([proof(OLD[1])], [proof(OLD[0]), proof(NEW[0])], [proof(control)]):
            self.assertIn(f"On {len(rows)} of the goals that count, it proves [{len(rows)}](results-native.json)", self.text(observed=rows))

    def test_axioms_of_a_run(self):
        own, other = "auditGoal.certified_decide_1.native.observed", "other.certified_decide_1.native.observed"

        def foreign(method, axioms, declared=None, checked=True):
            return run.foreign_axioms(proof(OLD[0], method=method, axioms=axioms, checked=checked, **({"declared": declared} if declared else {})))

        self.assertEqual(foreign("observed", ["propext", own], [own]), [])
        self.assertEqual(foreign("certified", ["propext", own], [own]), [own])
        self.assertEqual(foreign("observed", ["propext", other]), [other])
        self.assertEqual(foreign("observed", ["propext", other], [own]), [other])
        self.assertEqual(foreign("observed", ["propext", own, "sorryAx"], [own]), [own, "sorryAx"])
        self.assertEqual(foreign("observed", ["sorryAx"], ["sorryAx"]), ["sorryAx"])
        decision = "x._native.native_decide.ax_1"
        self.assertEqual(foreign("native", ["propext", decision], [decision]), [])
        for method, name in (("native", decision), ("observed", own)):
            self.assertTrue(foreign(method, ["propext"]))
            self.assertTrue(foreign(method, [name]))
            self.assertTrue(foreign(method, [name], [name], checked=False))
            self.assertTrue(foreign(method, ["sorryAx", name], [name]))
            self.assertTrue(foreign(method, ["forged"], ["forged"]))

    def test_problems_of_the_rows(self):
        controls = [{"id": "controls/a", "expected": "proved"}, {"id": "controls/b", "expected": "impossible"}]
        good = [proof(OLD[0]), proof("controls/a", "run"), proof("controls/b", outcome="failed", route=None)]
        false = dict(outcome="failed", route=None, message="certified_decide: the proposition is false: the kernel says so")

        def problems(rows, no_proof=()):
            def measured(row, method):
                if method == "native" and row["outcome"] == "proved":
                    name = "x._native.native_decide.ax_1"
                    return dict(row, method=method, axioms=[name], declared=[name], checked=True)
                return dict(row, method=method)
            return report.problems({m: {"results": [measured(r, m) for r in rows]} for m in run.METHODS},
                                   {}, [OLD[0]], controls, no_proof)

        self.assertEqual(problems(good), [])
        for bad, message in ((good[1:], f"no row for {OLD[0]}"),
                             ([proof(OLD[0], "other"), *good[1:]], "unknown route other"),
                             ([proof(OLD[0], axioms=["propext", "Lean.ofReduceBool"]), *good[1:]], "uses Lean.ofReduceBool"),
                             ([*good[:2], proof("controls/b")], "controls/b: expected impossible, the run is proved"),
                             ([proof(OLD[0], **false), *good[1:]], f"{OLD[0]} is false and counts"),
                             ([proof(OLD[0], thread_cpu_us=None), *good[1:]], f"no CPU time for the proof of {OLD[0]}")):
            self.assertTrue([p for p in problems(bad) if message in p], message)
        self.assertTrue(problems(good, [OLD[0]])[0].endswith("goals.json says that it has no proof"))
        self.assertEqual(problems([proof(OLD[0], **false), *good[1:]], [OLD[0]]), [])
        self.assertEqual(problems([proof(OLD[0], axioms=["auditGoal._native.native_decide.ax_1"]), *good[1:]], [OLD[0]])[0].count("is proved"), 0)

    def test_false_goals(self):
        false = next(iter(LISTED["no_proof"]))
        row = proof(false, outcome="failed", route=None, message="certified_decide: the proposition is false: the kernel says so")
        self.assertIn(f"proves the negation of 1 of these goals: `{false}`.", self.text(certified=[row]))
        self.assertNotIn("`certified_decide` proves the negation", self.text(certified=[proof(OLD[0])]))

    def test_a_goal_lost_for_one_won(self):
        before = {m: {"results": [proof(OLD[0]), proof(OLD[1], outcome="failed")]} for m in run.METHODS}
        now = {m: {"results": [proof(OLD[0], outcome="failed"), proof(OLD[1])]} for m in run.METHODS}
        self.assertEqual(report.lost(before, before), [])
        self.assertEqual(report.lost(before, now), [f"{t}: {OLD[0]} was proved, now failed" for _, t in run.METHODS.values()])
        self.assertTrue(report.lost(before, {m: {} for m in run.METHODS})[0].endswith("now without a row"))


if __name__ == "__main__":
    unittest.main()
