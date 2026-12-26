"""The dropped-step gate scripts/dropped.py: which errors of a report count, and which handlers of a source file."""
import importlib.util
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "dropped.py"
spec = importlib.util.spec_from_file_location("dropped", SCRIPT)
dropped = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dropped)

# What certify writes for a check that is false, and the mismatch of a proof with a parameter too few.
DECIDED = "the kernel evaluates a check to `false`: check (unexpected f) = true"
MISMATCH = "(kernel) declaration type mismatch, 'f.certified.typed' has type\n  P 1\nbut it is expected to have type\n  P 2"


def step(name, reason, **more):
    return {"step": name, "reason": reason, **more}


class ReportsTest(unittest.TestCase):
    def gate(self, functions, accepted=()):
        """The number of kinds of errors that are not accepted, and the output."""
        with tempfile.TemporaryDirectory() as temp:
            report, listed = Path(temp) / "report.json", Path(temp) / "accepted.txt"
            report.write_text(json.dumps({"functions": [{"name": "f", **f} for f in functions]}), encoding="utf-8")
            listed.write_text("".join(f"{line}\n" for line in accepted), encoding="utf-8")
            output = io.StringIO()
            with redirect_stdout(output):
                new = dropped.check_reports([temp], str(listed), False)
            return new, output.getvalue()

    def test_an_unknown_answer_fails_and_an_accepted_one_does_not(self):
        report = [{"dropped": [step("counted route", "the body of A.f calls B.g, which has 12 parameters")]}]
        self.assertEqual(self.gate(report)[0], 1)
        accepted = "the body of NAME calls NAME, which has # parameters: the route takes at most ten"
        self.assertEqual(self.gate(report, [accepted]), (0, "1 functions, 1 kinds of errors, 0 not accepted\n"))

    def test_functions_with_the_same_answer_are_one_kind(self):
        report = [{"dropped": [step("route", f"M.f{i} reads {i} cells")]} for i in range(3)]
        self.assertIn("NEW\t3\tNAME reads # cells", self.gate(report)[1])

    def test_a_name_without_a_dot_and_a_quoted_name_are_names(self):
        accepted = ["the member NAME is not of the line route: a called function outside the route"]
        for name in ("down", "A.f", "A.«term_(_, _)»", "«a: b»"):
            report = [{"dropped": [step("route", f"the member {name} is not of the line route")]}]
            self.assertEqual(self.gate(report, accepted)[0], 0, name)
        self.assertEqual(self.gate([{"dropped": [step("route", "the member is not of the line route")]}], accepted)[0], 1)

    def test_a_run_without_a_report_is_named_and_the_others_are_read(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "a.json").write_text("", encoding="utf-8")
            (root / "b.json").write_text(json.dumps({"functions": [{"name": "f"}]}), encoding="utf-8")
            (root / "accepted.txt").write_text("", encoding="utf-8")
            output = io.StringIO()
            with redirect_stdout(output):
                new = dropped.check_reports([temp], str(root / "accepted.txt"), False)
        self.assertEqual(new, 1)
        self.assertRegex(output.getvalue(), r"NO REPORT\t\S*a\.json: .*\n1 functions, 0 kinds of errors, 0 not accepted; "
                                            r"1 files without a report\n")

    def test_a_fault_needs_a_line_that_names_it(self):
        report = [{"dropped": [step("typed", MISMATCH, added=True)]}]
        self.assertEqual(self.gate(report, [r"\(kernel\) .*: a pattern that says nothing of the fault"])[0], 1)
        self.assertEqual(self.gate(report, [r"\(kernel\) declaration type mismatch.*P #: known"])[0], 0)

    def test_a_false_check_is_an_answer(self):
        self.assertIsNone(dropped.fault(DECIDED))
        self.assertIsNotNone(dropped.fault(MISMATCH))
        report = [{"dropped": [step("typed", DECIDED), step("typed", DECIDED.replace("f)", "g)"))]}]
        accepted = ["typed @ the kernel evaluates a check to `false`: the function does not have the property"]
        self.assertEqual(self.gate(report, accepted), (0, "1 functions, 1 kinds of errors, 0 not accepted\n"))

    def test_a_false_check_is_an_answer_at_its_steps_only(self):
        accepted = [r"refines_.*|callee\..*\.ready @ the kernel evaluates a check to `false`: no such property"]
        for name, new in (("refines_tag", 0), ("callee.A.f.ready", 0), ("typed", 1)):
            self.assertEqual(self.gate([{"dropped": [step(name, DECIDED)]}], accepted)[0], new, name)
        with self.assertRaises(SystemExit):
            self.gate([{}], ["the kernel evaluates a check to `false`: at every step"])

    def test_the_list_has_the_number_of_errors_at_each_step(self):
        report = [{"dropped": [step("refines_tag", DECIDED), step("callee.A.f.ready", DECIDED)]},
                  {"dropped": [step("callee.B.g.ready", DECIDED)]}]
        with tempfile.TemporaryDirectory() as temp:
            (Path(temp) / "report.json").write_text(json.dumps({"functions": [{"name": "f", **f} for f in report]}), encoding="utf-8")
            listed = Path(temp) / "accepted.txt"
            listed.write_text(".* @ the kernel evaluates a check to `false`: no such property\n", encoding="utf-8")
            output = io.StringIO()
            with redirect_stdout(output):
                dropped.check_reports([temp], str(listed), True)
        self.assertEqual([line.split("\t")[1::2] for line in output.getvalue().splitlines() if "\t" in line],
                         [["2", "callee.NAME.ready"], ["1", "refines_tag"]])

    def test_every_mismatch_of_the_kernel_is_a_fault(self):
        # The kernel gives it for a check that it cannot evaluate too, so the text alone is no answer.
        mismatch = "(kernel) application type mismatch\n  P.of_check (Eq.refl true)\nargument has type\n  true = true\n" \
            "but function has type\n  {}"
        for wanted in ("check f = true → P", "hidden 0 = true → P", "∀ (h : check (f x) = true), P h",
                       "∀ (calls : List Nat), check calls = true → P", "check f = false → P"):
            self.assertIsNotNone(dropped.fault(mismatch.format(wanted)), wanted)

    def test_names_are_no_faults(self):
        for text in ("line: join point resetjp.149 is not a let, a cases block, a return or unreachable",
                     "(kernel) deterministic timeout, via [My.unexpected.panic, panicWithPosWithDecl]"):
            self.assertIsNone(dropped.fault(text), text)
        for text in ("PANIC at CertiLean.f Module:1:2: no", "unreachable code has been reached",
                     "Unknown constant `f.certified.refines`"):
            self.assertIsNotNone(dropped.fault(text), text)

    def test_in_a_rejection_only_a_fault_counts(self):
        passes = [{"pass": "the counted route", "reason": "no counted member"}]
        self.assertEqual(self.gate([{"reason": "no route takes the body", "lastPasses": passes}])[0], 0)
        passes = [{"pass": "the counted route", "reason": "unknown constant 'g'"}]
        self.assertEqual(self.gate([{"reason": "no route takes the body", "lastPasses": passes}])[0], 1)

    def test_stopped_claims_count(self):
        self.assertEqual(self.gate([{"notAdded": [step("refines_reached", "(kernel) deterministic timeout")]}])[0], 1)

    def test_an_unused_line_is_listed(self):
        self.assertEqual(self.gate([{}], ["no such text: gone"]),
                         (0, "no error in these reports: no such text\n1 functions, 0 kinds of errors, 0 not accepted\n"))


class SourcesTest(unittest.TestCase):
    def lines(self, text):
        return [line for line, _ in dropped.unrecorded(text)]

    def test_handlers_that_ignore_the_error(self):
        self.assertEqual(self.lines("def f := do\n  try g\n  catch _ => return none\n"), [3])
        self.assertEqual(self.lines("def f := do\n  attemptOr g fun _ => return none\n"), [2])
        self.assertEqual(self.lines("def f := tryCatchThe Exception\n    (g fun x => x)\n  fun error =>\n    pure none\n"), [3])
        self.assertEqual(self.lines("def f := do\n  let x ← attempt? (limits := false)\n    (g 1)\n  pure x\n"), [2])

    def test_a_trace_is_no_record(self):
        self.assertEqual(self.lines(
            'def f := do\n  attemptOr g fun error => do\n    trace[Meta.debug] "{error.toMessageData}"\n    pure none\n'), [2])

    def test_handlers_that_use_the_error(self):
        for text in ("def f := do\n  try g\n  catch error =>\n    stepFails x error\n    return none\n",
                     "def f := do\n  attemptOr g fun error => do stepFails x error; return none\n",
                     "def f := do\n  let h (e : Exception) := stepFails x e\n  attempt? (g 1) h\n",
                     # The body of a last argument can start before the line of its `fun`.
                     "def f :=\n  attemptOr (g\n        (h 1)) fun error =>\n    .error <$> why error\n",
                     'def f := do\n  try g\n  catch error =>\n    throwError "no: {error.toMessageData}"\n'):
            self.assertEqual(self.lines(text), [], text)

    def test_an_error_that_only_the_handler_of_a_second_attempt_uses(self):
        text = "def f := do\n  try g\n  catch first =>\n    try h\n    catch second =>\n      stepFails x second\n" \
            "      stepFails x first\n"
        self.assertEqual(self.lines(text), [3])
        self.assertEqual(self.lines(text.replace("    try h", "    stepFails x first\n    try h")), [])
        self.assertEqual(self.lines("def f := do\n  attemptOr g fun first => do\n    let x ← attemptOr h fun _ => why first\n"
                                    "    stepFails x first\n"), [3])
        self.assertEqual(self.lines("def f := attemptOr g fun first => attemptOr h fun second => why first second\n"), [1])

    def test_a_test_of_the_kind_of_the_error_is_no_record(self):
        for text in ("def f := do\n  try g\n  catch e =>\n    if e.isInterrupt then throw e\n    return none\n",
                     "def f := do\n  try g\n  catch e =>\n    if e.isInterrupt || e.isRuntime then\n      throw e\n    return none\n",
                     "def f := do\n  try g\n  catch e =>\n    let some x ← h | throw e\n    unless x do throw e\n    return x\n",
                     "def f := do\n  let x ← g\n  attemptOr h fun e => if e.isInterrupt then throw e else pure none\n"):
            self.assertEqual(self.lines(text), [3], text)
        for text in ("def f := do\n  try g\n  catch e =>\n    restore\n    throw e\n",
                     "def f := do\n  attemptOr g fun e => do\n    throw e\n",
                     "def f := do\n  attemptOr g fun e => if e.isMaxRecDepth then pure none else throw e\n",
                     "def f := do\n  try g\n  catch e =>\n    if e.isInterrupt then throw e\n    stepFails x e\n",
                     "def f := do\n  let x ← try pure (.ok (← g)) catch e => pure (.error (throw e))\n"):
            self.assertEqual(self.lines(text), [], text)

    def test_a_claim_left_out_for_the_heartbeats_left(self):
        text = "def f := do\n  if context.maxHeartbeats != 0 &&\n      used + needed >\n        context.maxHeartbeats then\n" \
            "    return none\n  g\n"
        self.assertEqual(self.lines(text), [5])
        self.assertEqual(self.lines("def f := do\n  if 2 * used > context.maxHeartbeats then return {}\n  g\n"), [2])
        for good in (text.replace("    return none", "    noteStopped claim reason\n    return none"),
                     text.replace("  if context", "  -- No record: the caller has it.\n  if context"),
                     "def f := do\n  unless ← restFits claim needed do return none\n  g\n"):
            self.assertEqual(self.lines(good), [], good)

    def test_a_comment_says_why(self):
        self.assertEqual(self.lines("def f := do\n  -- No record: `true` is safe.\n  attemptOr g fun _ => return true\n"), [])
        self.assertEqual(self.lines("def f := do\n  try g\n  catch _ =>\n    -- No record: a hint.\n    return none\n"), [])
        # The comment in the handler of a second attempt is about that one.
        self.assertEqual(self.lines("def f := do\n  try g\n  catch _ =>\n    try h\n    catch _ =>\n      -- No record: a hint.\n"
                                    "      return none\n"), [3])

    def test_comments_and_strings_are_no_code(self):
        self.assertEqual(self.lines('/-- `catch _ => none` -/\ndef f := "catch _ => none" -- catch _ => none\n'), [])

    def test_every_file_is_read_without_the_proof_tactics_of_the_library(self):
        with tempfile.TemporaryDirectory() as temp:
            for name in ("CertiLean/EndToEnd/Claim.lean", "CertiLeanCertify/Main.lean", dropped.LIBRARY[0]):
                path = Path(temp) / name
                path.parent.mkdir(parents=True)
                path.write_text("def f := do\n  try g\n  catch _ => return none\n", encoding="utf-8")
            with redirect_stdout(io.StringIO()) as output:
                self.assertEqual(dropped.check_sources(temp), 2)
            self.assertIn("CertiLean/EndToEnd/Claim.lean:3: ", output.getvalue())

    def test_the_library_of_this_tree(self):
        root = SCRIPT.parents[1]
        self.assertEqual([path for path in dropped.LIBRARY if not (root / path).is_file()], [])
        with redirect_stdout(io.StringIO()) as output:
            new = dropped.check_sources(str(root))
        self.assertEqual(new, 0, output.getvalue())


if __name__ == "__main__":
    unittest.main()
