import importlib.util
import io
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "statements.py"
spec = importlib.util.spec_from_file_location("statements", SCRIPT)
statements = importlib.util.module_from_spec(spec)
spec.loader.exec_module(statements)

# A structure `M.S` with the field `x`, its constructor and recursor, and a theorem `M.S.helper` written by hand in
# its namespace with the type of a projection of `S`.
STRUCTURE = [
    ("M.S", "inductive", "Type"),
    ("M.S.mk", "constructor", "Nat → M.S"),
    ("M.S.rec", "recursor", "{motive : M.S → Sort u} → ((x : Nat) → motive { x := x }) → (t : M.S) → motive t"),
    ("M.S.helper", "theorem", "∀ (self : M.S), True"),
    ("M.kept", "def", "Nat"),
]


def dump(rows, field_kind):
    """The rows of a dump of `rows` with the field `M.S.x` of the kind `field_kind`."""
    return rows + [("M.S.x", field_kind, "M.S → Nat")]


def table(rows):
    """The dump of `rows` as statements.py loads it."""
    return {n: statements.Row(*fields) for n, *fields in rows}


class StatementsTest(unittest.TestCase):
    def gate(self, base, head, exceptions, approved=None, options=()):
        """The status and the output of statements.py on the dumps `base` and `head` with the exception lines
        `exceptions` and the arguments `options`, after the statements of the dump `approved` were approved for
        them."""
        with tempfile.TemporaryDirectory() as temp:
            paths = []
            for name, rows in (("base.tsv", base), ("head.tsv", head)):
                path = Path(temp) / name
                path.write_text("".join("\t".join(row) + "\n" for row in rows), encoding="utf-8")
                paths.append(str(path))
            listed = Path(temp) / "exceptions.txt"
            listed.write_text("".join(f"{line}\n" for line in exceptions), encoding="utf-8")
            options = ["--exceptions", str(listed), *options]
            argv, sys.argv = sys.argv, ["statements.py", *paths, *options]
            try:
                if approved is not None:
                    path = Path(temp) / "approved.tsv"
                    path.write_text("".join("\t".join(row) + "\n" for row in approved), encoding="utf-8")
                    sys.argv = ["statements.py", paths[0], str(path), *options, "--approve"]
                    with redirect_stdout(io.StringIO()), self.assertRaises(SystemExit):
                        statements.main()
                    sys.argv = ["statements.py", *paths, *options]
                with redirect_stdout(io.StringIO()) as printed, self.assertRaises(SystemExit) as status:
                    statements.main()
            finally:
                sys.argv = argv
        return status.exception.code, printed.getvalue()

    def commit(self, root, files):
        """A repository in the directory `root` with one commit of `files`, a dictionary from paths to texts."""
        for path, text in files.items():
            (Path(root) / path).parent.mkdir(exist_ok=True)
            (Path(root) / path).write_text(text, encoding="utf-8")
        for arguments in (["init", "-q"], ["add", "."], ["commit", "-q", "-m", "base"]):
            subprocess.run(["git", "-C", root, "-c", "user.name=t", "-c", "user.email=t@example.com", *arguments],
                           check=True, stdout=subprocess.DEVNULL)

    def test_unmarked_projection_shape(self):
        """In a dump without the kind `projection`, neither the field of the deleted structure nor the theorem
        written by hand in its namespace is taken for a projection."""
        base = dump(STRUCTURE, "def")
        code, printed = self.gate(base, [("M.kept", "def", "Nat")], ["M.S: deleted"])
        self.assertEqual(code, 1)
        self.assertIn("gone theorem M.S.helper", printed)
        self.assertIn("gone def M.S.x", printed)
        self.assertIn("unaccepted: 2", printed)
        _, _, inner, bad = statements.compare(table(base), table([("M.kept", "def", "Nat")]), {"M.S": "deleted"})
        self.assertEqual((sorted(inner), bad), (["M.S.mk", "M.S.rec"], ["M.S.helper", "M.S.x"]))

    def test_exception_line(self):
        """An exception line accepts the field, and the theorem written by hand stays unaccepted."""
        code, printed = self.gate(dump(STRUCTURE, "def"), [("M.kept", "def", "Nat")],
                                  ["M.S: deleted", "M.S.x: deleted, a field of `M.S` (c:M.lean:2)"])
        self.assertEqual(code, 1)
        self.assertIn("gone theorem M.S.helper", printed)
        self.assertIn("unaccepted: 1", printed)

    def test_marked_projection(self):
        """A field that the dump marks as a projection is accepted with its structure; the theorem written by hand
        is not."""
        code, printed = self.gate(dump(STRUCTURE, "projection"), [("M.kept", "def", "Nat")], ["M.S: deleted"])
        self.assertEqual(code, 1)
        self.assertNotIn("M.S.x", printed)
        self.assertIn("gone theorem M.S.helper", printed)
        self.assertIn("unaccepted: 1", printed)

    def test_deletion_needs_its_reason(self):
        """A line written for a changed type does not accept the deletion, for a theorem and for a structure with what
        Lean generates for it, and a line written for a deletion does not accept a changed type."""
        base = [("M.t", "theorem", "True"), ("M.kept", "def", "Nat")]
        line = "M.t: stated for every `n`; the deleted case is `n = 0`"
        restated = [("M.t", "theorem", "True → True"), base[1]]
        self.assertEqual(self.gate(base, restated, [line], restated)[0], 0)
        code, printed = self.gate(base, base[1:], [line])
        self.assertEqual(code, 1)
        self.assertIn('the reason for it does not start with "deleted": stated for every `n`', printed)
        self.assertNotIn("accepted M.t:", printed)
        line = "M.t: deleted; an instance of `M.general`"
        self.assertEqual(self.gate(base, base[1:], [line])[0], 0)
        code, printed = self.gate(base, [("M.t", "theorem", "True → True"), base[1]], [line])
        self.assertEqual(code, 1)
        self.assertIn("the reason for it is that of a deletion: deleted; an instance", printed)
        code, printed = self.gate(dump(STRUCTURE, "projection"), STRUCTURE[3:], ["M.S: takes a universe"])
        self.assertEqual(code, 1)
        self.assertIn("unaccepted: 4", printed)

    def test_reason_accepts_one_statement(self):
        """A reason for a changed type accepts the approved statement and no later one; no reason accepts a theorem
        that became an axiom without its approval."""
        base = [("M.t", "theorem", "P 0"), ("M.a", "theorem", "Q")]
        restated, weaker = [("M.t", "theorem", "∀ n, P n"), base[1]], [("M.t", "theorem", "True"), base[1]]
        line = "M.t: stated for every `n`"
        code, printed = self.gate(base, restated, [line])
        self.assertEqual(code, 1)
        self.assertIn("nobody has approved this statement for its reason: stated for every", printed)
        self.assertEqual(self.gate(base, restated, [line], restated)[0], 0)
        code, printed = self.gate(base, weaker, [line], restated)
        self.assertEqual(code, 1)
        self.assertIn("its statement changed after the reason was accepted: stated for every", printed)
        self.assertNotIn("  accepted M.t:", printed)
        code, printed = self.gate(base, [base[0], ("M.a", "axiom", "Q")], [])
        self.assertEqual(code, 1)
        self.assertIn("changed theorem M.a", printed)

    def test_approval_of_a_structure(self):
        """The approval of a structure covers its constructor and fields."""
        def structure(field):
            return [("M.S", "inductive", "Type"), ("M.S.mk", "constructor", f"{field} → M.S"),
                    ("M.S.x", "projection", f"M.S → {field}")]
        base = [("M.S", "inductive", "Prop"), *structure("Nat")[1:]]
        line = "M.S: its field is a number of any sign"
        self.assertEqual(self.gate(base, structure("Int"), [line], structure("Int"))[0], 0)
        code, printed = self.gate(base, structure("Unit"), [line], structure("Int"))
        self.assertEqual(code, 1)
        self.assertIn("not approved inductive M.S", printed)

    def test_name_like_a_generated_one(self):
        """A theorem written by hand whose name ends like a generated one needs a reason for its deletion."""
        code, printed = self.gate([("M.congr_simp", "theorem", "Q"), ("M.kept", "def", "Nat")],
                                  [("M.kept", "def", "Nat")], [])
        self.assertEqual(code, 1)
        self.assertIn("gone theorem M.congr_simp", printed)

    def test_digest_of_a_type(self):
        """Two types that print the same differ by their digests (`ULift.{u, 0} Nat` and `ULift.{0, 0} Nat`), and an
        approval accepts the digest and not the printed text. A type that only prints in another way is the same."""
        base = [("M.t", "theorem", "Nonempty (ULift Nat)", "11", "", "")]
        special = [("M.t", "theorem", "Nonempty (ULift Nat)", "22", "", "")]
        code, printed = self.gate(base, special, [])
        self.assertEqual(code, 1)
        self.assertIn("changed theorem M.t", printed)
        self.assertIn("the printed type hides the difference", printed)
        line = "M.t: stated in the universe 0 only"
        self.assertEqual(self.gate(base, special, [line], special)[0], 0)
        code, printed = self.gate(base, [("M.t", "theorem", "Nonempty (ULift Nat)", "33", "", "")], [line], special)
        self.assertEqual(code, 1)
        self.assertIn("its statement changed after the reason was accepted", printed)
        code, printed = self.gate(base, [("M.t", "theorem", "Nonempty (ULift.{u, 0} Nat)", "11", "", "")], [])
        self.assertEqual((code, "unaccepted: 0" in printed), (0, True))

    def test_digest_of_a_body(self):
        """A definition with values in `Prop` that keeps its type and gets another body needs a reason, and the approval
        accepts one body."""
        def total(body):
            return [("M.Total", "def", "State → Prop", "11", body, "")]
        code, printed = self.gate(total("aa"), total("bb"), [])
        self.assertEqual(code, 1)
        self.assertIn("changed body of def M.Total", printed)
        line = "M.Total: also says that the run ends"
        self.assertEqual(self.gate(total("aa"), total("bb"), [line], total("bb"))[0], 0)
        self.assertEqual(self.gate(total("aa"), total("cc"), [line], total("bb"))[0], 1)

    def test_base_without_digests(self):
        """A base without digests is compared by the printed type, and its definitions with values in `Prop` by their
        source: another body is found, also one that is the beginning of the old one; a moved definition, another
        comment and a blank line are no change."""
        old = """/-- The program is right. -/
def M.Total (s : State) : Prop :=
  Right s ∧ -- the result
    Ends s

namespace M

mutual

  /-- Even. -/
  def Even : Nat → Prop
    | 0 => True
    -- not zero
    | n + 1 => Odd n
  termination_by n => n

  def Odd : Nat → Prop
    | 0 => False
    | n + 1 => Even n
  termination_by n => n

end

@[simp] def Moved : Prop := "/- no comment" = "" /- a /- nested -/ comment -/

end M
"""
        new = """/-- The program is right, by "one half. -/
def M.Total (s : State) : Prop :=
  Right s

mutual

  def Even : Nat → Prop
    | 0 => True /- zero -/

    | n + 1 => Odd n
  termination_by n => n

  def Odd : Nat → Prop
    | 0 => True
    | n + 1 => Even n
  termination_by n => n

end
"""
        def rows(digests):
            places = {"Total": "M/A.lean:1-3", "Even": "M/A.lean:7-11", "Odd": "M/A.lean:13-16",
                      "Moved": "M/B.lean:1-1"}
            return [(f"M.{n}", "def", "Prop") + (("11", "aa", place) if digests else ()) for n, place in places.items()]
        with tempfile.TemporaryDirectory() as root:
            self.commit(root, {"M/A.lean": old})
            (Path(root) / "M" / "A.lean").write_text(new, encoding="utf-8")
            (Path(root) / "M" / "B.lean").write_text('def Moved : Prop := "/- no comment" = ""\n', encoding="utf-8")
            options = ["--root", root, "--base-commit", "HEAD"]
            code, printed = self.gate(rows(False), rows(True), [], options=options)
            self.assertEqual(code, 1)
            self.assertIn("4 declarations were compared by the printed type", printed)
            self.assertIn("4 definitions with values in Prop were compared by their source at HEAD, 2 of them differ",
                          printed)
            self.assertIn("before:\ndef M.Total (s : State) : Prop :=\n  Right s ∧ -- the result\n    Ends s\n",
                          printed)
            self.assertIn("changed body of def M.Odd", printed)
            self.assertIn("unaccepted: 2", printed)
            lines = ["M.Total: the end of the run is `Ends`", "M.Odd: true at zero"]
            self.assertEqual(self.gate(rows(False), rows(True), lines, rows(True), options)[0], 0)
            code, printed = self.gate(rows(False), rows(True), lines)
            self.assertIn("has no digests", str(code))

    def by_source(self, old, new, names):
        """The definitions with values in `Prop` that differ from a base without digests, by their source: `old` and
        `new` are the text of `M/A.lean` before and now, and `names` has the lines of each definition now."""
        base = [(name, "def", "Prop") for name in names]
        head = [(name, "def", "Prop", "11", "aa", lines and f"M/A.lean:{lines}") for name, lines in names.items()]
        with tempfile.TemporaryDirectory() as root:
            self.commit(root, {"M/A.lean": old})
            (Path(root) / "M" / "A.lean").write_text(new, encoding="utf-8")
            code, printed = self.gate(base, head, [], options=["--root", root, "--base-commit", "HEAD"])
        found = [line.split()[4] for line in printed.splitlines() if line.startswith("  changed body of def ")]
        self.assertEqual((code, f"unaccepted: {len(found)}" in printed), (1 if found else 0, True))
        return found

    def test_source_under_the_same_name(self):
        """The source of a definition is compared with the one of its own full name, and not with that of another
        definition that has its text."""
        old = """namespace A

def P : Prop := True

end A

section
namespace B.C
section Two.Parts
noncomputable section

protected def P : Prop := False

end
end Two.Parts

def _root_.Q : Prop := True

end B.C
end

def R.{u} : Prop := True
"""
        names = {"A.P": "3-3", "B.C.P": "12-12", "Q": "17-17", "R": "22-22"}
        self.assertEqual(self.by_source(old, old, names), [])
        self.assertEqual(self.by_source(old, old.replace("False", "True"), names), ["B.C.P"])
        self.assertEqual(self.by_source(old, old.replace("P : Prop := True", "P : Prop := False"), names), ["A.P"])
        self.assertEqual(self.by_source(old, old.replace("Q : Prop := True", "Q : Prop := False"), names), ["Q"])

    def test_source_in_a_longer_name(self):
        """The text of a definition does not count when it stands behind the end of a longer name."""
        old = """def WarmReady (s : State) : Prop := Right s
def Ready (s : State) : Prop := Right s ∧ Ends s
"""
        self.assertEqual(self.by_source(old, old, {"WarmReady": "1-1", "Ready": "2-2"}), [])
        self.assertEqual(self.by_source(old, old.replace(" ∧ Ends s", ""), {"WarmReady": "1-1", "Ready": "2-2"}),
                         ["Ready"])

    def test_source_keeps_literals(self):
        """Nothing inside a literal or a name in `«»` is left out: a blank, a line break, or what starts a comment
        outside of it. Behind a string with a `{`, which may have a literal inside, a comment is not left out either."""
        bodies = [('sep = "a  b"', 'sep = "a b"'), ('sep = "a -- b"', 'sep = "a -- c"'), ("sep = '\t'", "sep = ' '"),
                  ('sep = r"a\\" ∧ q = "-- b"', 'sep = r"a\\" ∧ q = "-- c"'), ("«a  b» = «-- c»", "«a  b» = «-- d»"),
                  ('sep = "a \\"\n  b"', 'sep = "a \\"\n b"'), ('sep = s!"{f "-- b"}"', 'sep = s!"{f "-- c"}"'),
                  ('sep = r#""--  "#', 'sep = r#""-- "#'), ('sep = "/-"', 'sep = "/- "'),
                  ("""x' = '"' ∧ y' = "/- b -/" """, """x' = '"' ∧ y' = "/- c -/" """)]
        def file(comment, texts):
            return "".join(f"def P{i} : Prop := {text}{'' if '{' in text else comment}\n\n"
                           for i, text in enumerate(texts))
        old, lines, at = [text for text, _ in bodies], {}, 1
        for i, text in enumerate(old):
            lines[f"P{i}"] = f"{at}-{at + text.count(chr(10))}"
            at += text.count("\n") + 2
        self.assertEqual(self.by_source(file("", old), file("", old), lines), [])
        for i, (_, text) in enumerate(bodies):
            new = [*old[:i], text, *old[i + 1:]]
            self.assertEqual(self.by_source(file("", old), file("  -- a comment", new), lines), [f"P{i}"])
        self.assertEqual(self.by_source(file("", old), file("", old).replace('}"', '}" -- b'), lines), ["P6"])

    def test_source_keeps_the_indentation(self):
        """The indentation decides to which `match` a case belongs, so another one is a difference."""
        old = """def P : Nat → Prop
  | 0 => match u with
    | x => Q x
  | _ => True
"""
        self.assertEqual(self.by_source(old, old, {"P": "1-4"}), [])
        self.assertEqual(self.by_source(old, old.replace("  | _", "    | _"), {"P": "1-4"}), ["P"])

    def test_source_not_found(self):
        """A definition that the base does not have under its name counts as changed: one that was private, one of a
        `where`, one of a command, and one without a place."""
        old = """declare_all Made
private def Hidden : Prop := True
def Step : Prop := small 3
where
  small (n : Nat) := n < 4
def Lost : Prop := True
"""
        names = {"Made": "1-1", "Hidden": "2-2", "Step": "3-5", "Step.small": "5-5", "Lost": ""}
        self.assertEqual(self.by_source(old, old.replace("private ", ""), names),
                         ["Hidden", "Lost", "Made", "Step.small"])

    def test_source_that_grows(self):
        """The text of an old definition goes on to the next command, so an ending that was dropped is a difference."""
        old = """def P : Nat → Prop
| 0 => True
| n + 1 => small n
where small (n : Nat) := n < 4
/-- The next one. -/
@[simp]
def Q : Prop := True
#eval 1
"""
        self.assertEqual(self.by_source(old, old, {"P": "1-4", "Q": "5-7"}), [])
        self.assertEqual(self.by_source(old, old, {"P": "1-3", "Q": "5-7"}), ["P"])

    def test_universes_of_a_base_without_digests(self):
        """The printed types do not show a change of universes alone or of an argument with its default value, and the
        output says so and what a reader has to do then."""
        base, head = [("M.t", "theorem", "Nonempty (ULift Nat)")], [("M.t", "theorem", "Nonempty (ULift Nat)", "11")]
        warning = ("a change of their universes, of implicit arguments or of arguments with their default value alone "
                   "is not seen")
        code, printed = self.gate(base, head, [])
        self.assertEqual((code, warning in printed), (0, True))
        self.assertIn("a reader has to look for one in the source (git diff BASE HEAD -- '*.lean')", printed)
        code, printed = self.gate(head, head, [])
        self.assertEqual((code, warning in printed), (0, False))

    def test_change_that_a_reader_found(self):
        """A change that no printed type shows, of an argument with its default value, was found in the source of a base
        without digests: a line makes it a changed statement, which needs an approval like the others and accepts one
        digest. For a base with digests the same line is stale, and a line for a deletion does not count."""
        def images(*digest):
            return [("M.images", "theorem", "Refines d code", *digest)]
        line = "M.images: `Externs.none` is the old `false`"
        base, head = images(), images("11", "", "")
        code, printed = self.gate(base, head, [line])
        self.assertEqual(code, 1)
        self.assertIn("1 restated, 0 added", printed)
        self.assertIn("nobody has approved this statement for its reason: `Externs.none`", printed)
        self.assertIn("unaccepted: 1", printed)
        code, printed = self.gate(base, head, [line], options=["--approve"])
        self.assertEqual(code, 0)
        self.assertIn("approved theorem M.images : Refines d code\n", printed)
        self.assertIn("reason: `Externs.none` is the old `false`\n    the printed type hides the difference", printed)
        code, printed = self.gate(base, head, [line], head)
        self.assertEqual(code, 0)
        self.assertIn("1 of the restated ones print as before, and only their lines say that they changed", printed)
        self.assertIn("  accepted M.images: ", printed)
        code, printed = self.gate(base, images("12", "", ""), [line], head)
        self.assertEqual(code, 1)
        self.assertIn("its statement changed after the reason was accepted", printed)
        for old, reason in ((head, line), (base, "M.images: deleted; an instance of `M.general`")):
            code, printed = self.gate(old, head, [reason])
            self.assertEqual(code, 1)
            self.assertIn("exception for a declaration that is kept: M.images", printed)
            self.assertIn("unaccepted: 0", printed)

    def test_definition_that_becomes_a_structure(self):
        """A definition that becomes an inductive type of the same type needs a reason: the type does not say what
        the constructor asks for. The other direction and a base without digests are the same."""
        definition = [("M.Total", "def", "State → Prop", "11", "aa", "")]
        structure = [("M.Total", "inductive", "State → Prop", "11", "", ""),
                     ("M.Total.mk", "constructor", "∀ {s : State}, Right s → M.Total s", "12", "", "")]
        for base, head, was in ((definition, structure, "def"), (structure[:1], definition, "inductive"),
                                ([row[:3] for row in definition], [row[:3] for row in structure], "def")):
            code, printed = self.gate(base, head, [])
            self.assertEqual(code, 1)
            self.assertIn(f"changed {was} M.Total", printed)
            self.assertIn("unaccepted: 1", printed)
        line = "M.Total: a structure now, without the end of the run"
        self.assertEqual(self.gate(definition, structure, [line], structure)[0], 0)
        weaker = [structure[0], ("M.Total.mk", "constructor", "∀ {s : State}, M.Total s", "13", "", "")]
        code, printed = self.gate(definition, weaker, [line], structure)
        self.assertEqual(code, 1)
        self.assertIn("its statement changed after the reason was accepted", printed)

    def test_type_that_gains_a_constructor(self):
        """A predicate and a type of data that gain a constructor need a reason, also when no dump has digests: the
        constructor is new, but what the type says changed. The approval accepts these constructors only."""
        def types(*new):
            return [("M.Good", "inductive", "State → Prop", "11", "", ""),
                    ("M.Good.right", "constructor", "∀ {s : State}, Right s → M.Good s", "12", "", ""),
                    ("M.Op", "inductive", "Type", "13", "", ""),
                    ("M.Op.«get.one»", "constructor", "M.Op", "14", "", ""), *new]
        every = ("M.Good.every", "constructor", "∀ (s : State), M.Good s", "15", "", "")
        get, put = [(f"M.Op.«{name}»", "constructor", "M.Op", digest, "", "") for name, digest in
                    (("get.all", "16"), ("put", "17"))]
        for cut in (6, 3):
            base, head = [row[:cut] for row in types()], [row[:cut] for row in types(every, get)]
            code, printed = self.gate(base, head, [])
            self.assertEqual(code, 1)
            self.assertIn("2 restated, 2 added", printed)
            self.assertIn("new constructors of inductive M.Good : State → Prop\n"
                          "    new constructor M.Good.every : ∀ (s : State), M.Good s\n", printed)
            self.assertIn("new constructors of inductive M.Op : Type\n    new constructor M.Op.«get.all» : M.Op\n",
                          printed)
            self.assertIn("unaccepted: 2", printed)
            lines = ["M.Good: also true of every state", "M.Op: also reads all"]
            self.assertEqual(self.gate(base, head, lines, head)[0], 0)
            code, printed = self.gate(base, head + [put[:cut]], lines, head)
            self.assertEqual(code, 1)
            self.assertIn("not approved inductive M.Op", printed)
            self.assertIn("unaccepted: 1", printed)
            self.assertEqual(self.gate(head, [*reversed(head)], [])[0], 0)

    def test_old_constructor_of_a_type_that_gains_one(self):
        """The reason for a new constructor accepts the changed recursor and not another statement of an old
        constructor or field, which needs its own line."""
        def drops(*rest):
            return [("M.Drop", "inductive", "State → Prop", "11", "", ""), *rest]
        def threaded(premise, digest):
            return ("M.Drop.threaded", "constructor", f"∀ {{s : State}}, {premise} → M.Drop s", digest, "", "")
        recursor, last = ("M.Drop.rec", "recursor", "M.Drop s → P s"), ("M.Drop.last", "constructor", "M.Drop zero")
        base = drops(threaded("s.count < 0", "12"), recursor + ("13", "", ""))
        head = drops(threaded("s.count < -1", "22"), recursor + ("23", "", ""), last + ("24", "", ""))
        lines = ["M.Drop: the last reference has a case of its own", "M.Drop.threaded: is about more references"]
        for cut in (6, 3):
            before, now = [row[:cut] for row in base], [row[:cut] for row in head]
            code, printed = self.gate(before, now, lines[:1], now)
            self.assertEqual(code, 1)
            self.assertIn("changed constructor M.Drop.threaded : ∀ {s : State}, s.count < 0 → M.Drop s\n    now "
                          "constructor : ∀ {s : State}, s.count < -1 → M.Drop s\n", printed)
            self.assertIn("unaccepted: 1", printed)
            code, printed = self.gate(before, now, lines, now)
            self.assertEqual((code, "unaccepted: 0" in printed), (0, True))

    def test_parts_of_a_changed_type(self):
        """The reason of a type with another statement accepts its changed constructors and fields, and the output and
        the approval show them before and now."""
        def structure(sort, field, digest):
            return [("M.S", "inductive", f"{sort} → Prop", digest, "", ""),
                    ("M.S.mk", "constructor", f"{field} → M.S", digest, "", ""),
                    ("M.S.x", "projection", f"M.S → {field}", digest, "", ""),
                    ("M.S.y", "projection", "M.S → ULift Nat", digest, "", ""),
                    ("M.S.rec", "recursor", f"{field} → M.S", digest, "", "")]
        base, head = structure("Nat", "0 < n", "11"), structure("Int", "0 ≠ n", "12")
        line = "M.S: about a number of any sign"
        shown = ("reason: about a number of any sign", "  accepted M.S: about a number of any sign")
        for (code, printed), start in zip((self.gate(base, head, [line], options=["--approve"]),
                                           self.gate(base, head, [line], head)), shown):
            self.assertEqual(code, 0)
            self.assertIn(f"{start}\n    changed constructor M.S.mk : 0 < n → M.S\n      now constructor : 0 ≠ n → "
                          "M.S\n    changed projection M.S.x : M.S → 0 < n\n      now projection : M.S → 0 ≠ n\n"
                          "    changed projection M.S.y : M.S → ULift Nat\n      now projection : M.S → ULift Nat\n"
                          "      the printed type hides the difference\n", printed)

    def test_type_in_the_namespace_of_an_accepted_one(self):
        """The reason of a type accepts what Lean generated for this type, and not a change of another inductive type
        in its namespace."""
        def types(own, other):
            return [("C.T", "inductive", "Prop", own, "", ""), ("C.T.mk", "constructor", "C.T", own, "", ""),
                    ("C.T.brecOn", "generated", "C.T", own, "", ""),
                    ("C.T.brecOn.go", "generated", "C.T", own, "", ""),
                    ("C.T.Good", "inductive", "Prop", "31", "", ""),
                    ("C.T.Good.mk", "constructor", "C.T.Good", other, "", ""),
                    ("C.T.Good.rec", "recursor", "C.T.Good", other, "", ""),
                    ("C.T.Good.brecOn", "generated", "C.T.Good", other, "", "")]
        line = "C.T: asks for less"
        self.assertEqual(self.gate(types("11", "41"), types("12", "41"), [line], types("12", "41"))[0], 0)
        code, printed = self.gate(types("11", "41"), types("12", "42"), [line], types("12", "41"))
        self.assertEqual(code, 1)
        for changed in ("constructor C.T.Good.mk", "recursor C.T.Good.rec", "generated C.T.Good.brecOn"):
            self.assertIn(f"changed {changed}", printed)
        self.assertIn("unaccepted: 3", printed)
        self.assertIn("accepted 3 declarations that Lean generated", printed)
        code, printed = self.gate(types("11", "41"), [("M.kept", "def", "Nat", "16", "", "")], ["C.T: deleted"])
        self.assertIn("unaccepted: 4", printed)

    def test_base_of_another_toolchain(self):
        """The digests of two toolchains are not compared: the printed types and the source decide."""
        old = [("M.t", "theorem", "T"), ("M.p", "def", "Prop")]
        source = "def M.p : Prop := True\n"
        base = [old[0] + ("11", "", ""), old[1] + ("12", "aa", "M/A.lean:1-1")]
        head = [old[0] + ("21", "", ""), old[1] + ("22", "bb", "M/A.lean:1-1")]
        with tempfile.TemporaryDirectory() as root:
            self.commit(root, {"M/A.lean": source, "lean-toolchain": "v1\n"})
            options = ["--root", root, "--base-commit", "HEAD"]
            code, printed = self.gate(base, head, [], options=options)
            self.assertEqual(code, 1)
            self.assertIn("unaccepted: 2", printed)
            (Path(root) / "lean-toolchain").write_text("v2\n", encoding="utf-8")
            code, printed = self.gate(base, head, [], options=options)
            self.assertEqual(code, 0)
            self.assertIn("2 declarations were compared by the printed type", printed)
            (Path(root) / "M" / "A.lean").write_text(source.replace("True", "False"), encoding="utf-8")
            code, printed = self.gate(base, head, [], options=options)
            self.assertEqual(code, 1)
            self.assertIn("changed body of def M.p", printed)

    def test_generated_by_origin(self):
        """In a dump with digests Lean's declarations have the kind `generated`; a theorem written by hand below
        `M.S.below`, or with the name of a generated one, needs its own reason when it is deleted."""
        base = [("M.S", "inductive", "Prop", "11", "", ""), ("M.S.mk", "constructor", "M.S", "12", "", ""),
                ("M.S.brecOn", "generated", "M.S", "13", "", ""), ("M.S.below.manual", "theorem", "True", "14", "", ""),
                ("M.S.recOn", "theorem", "True", "15", "", ""), ("M.kept", "def", "Nat", "16", "", "")]
        code, printed = self.gate(base, base[-1:], ["M.S: deleted"])
        self.assertEqual(code, 1)
        self.assertIn("gone theorem M.S.below.manual", printed)
        self.assertIn("gone theorem M.S.recOn", printed)
        self.assertIn("unaccepted: 2", printed)

    def test_dump_of_hand_written_names(self):
        """Statements.lean writes a line for a declaration of the source with a name `_aux_...` that is not of the form
        that Lean gives to the functions behind `macro_rules`, `elab_rules` and `notation`. These have no line, and
        neither has a theorem of a macro whose name has a macro scope. A private constructor has one."""
        if not shutil.which("lean"):
            self.skipTest("there is no `lean`")
        library = """import Lean
open Lean Elab Command
namespace CertiLean
theorem «_aux_manual» : True := trivial
theorem _aux_CertiLean___macroRules_manual_1 : True := trivial
def _aux_rule : Macro := fun _ => Macro.throwUnsupported
def _aux_CertiLean_manual : Macro := fun _ => Macro.throwUnsupported
def _aux_CertiLean___manual_1 : Macro := fun _ => Macro.throwUnsupported
def _aux_CertiLean___macroRules_manual : Macro := fun _ => Macro.throwUnsupported
def _aux_CertiLean___unexpand_manual_1 : Macro := fun _ => Macro.throwUnsupported
def _aux_Other___macroRules_manual_1 : Macro := fun _ => Macro.throwUnsupported
inductive Secret : Prop
  | open
  | private hidden (h : False)
def _aux_proposition : Prop :=
  True
syntax "one" : term
macro_rules
  | `(one) => `(1)
/-- With a docstring. -/
macro_rules (kind := termOne)
  | _stx => `(2)
syntax "#two" : command
elab_rules : command
  | `(#two) => pure ()
notation "three" => Nat.succ 2
macro "#declare" : command => `(theorem hidden : True := trivial)
#declare
run_meta do
  let names := (← getEnv).constants.map₂.foldl (init := #[]) fun names name _ => names.push s!"{name}"
  IO.println (" ".intercalate names.toList)
end CertiLean
"""
        with tempfile.TemporaryDirectory() as temp:
            def lean(*arguments):
                return subprocess.run(["lean", *arguments], cwd=SCRIPT.parents[1], check=True, stdout=subprocess.PIPE,
                                      env={**os.environ, "LEAN_PATH": temp, "STATEMENTS_OUT": f"{temp}/dump.tsv"},
                                      universal_newlines=True).stdout
            made = ""
            for module, text in (("CertiLean", library), ("CertiLeanExamples", "")):
                path = Path(temp) / f"{module}.lean"
                path.write_text(text, encoding="utf-8")
                made += lean(f"--root={temp}", str(path), "-o", str(path.with_suffix(".olean")))
            lean("scripts/Statements.lean")
            rows = statements.load(f"{temp}/dump.tsv")
        for name in (r"_aux_CertiLean___macroRules_CertiLean_termOne\w*", r"_aux_CertiLean___termOne_termOne\w*",
                     r"«_aux_CertiLean___elabRules\S*»", r"_aux_CertiLean___unexpand\w*", r"hidden\S*_hyg\.\d+"):
            self.assertRegex(made, rf"CertiLean\.{name}")
        macros = ["rule", "CertiLean_manual", "CertiLean___manual_1", "CertiLean___macroRules_manual",
                  "CertiLean___unexpand_manual_1", "Other___macroRules_manual_1"]
        self.assertEqual({n: (row.kind, row.type) for n, row in rows.items() if "_aux_" in n or "hidden" in n},
                         {**{f"CertiLean._aux_{name}": ("def", "Lean.Macro") for name in macros},
                          "CertiLean._aux_manual": ("theorem", "True"),
                          "CertiLean._aux_CertiLean___macroRules_manual_1": ("theorem", "True"),
                          "CertiLean._aux_proposition": ("def", "Prop"),
                          "CertiLean.Secret.hidden": ("constructor", "False → CertiLean.Secret")})
        self.assertEqual(rows["CertiLean._aux_proposition"].place, "CertiLean.lean:15-16")


if __name__ == "__main__":
    unittest.main()
