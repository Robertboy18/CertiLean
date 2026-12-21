import importlib.util
import io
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
    return {n: (k, t) for n, k, t in rows}


class StatementsTest(unittest.TestCase):
    def gate(self, base, head, exceptions):
        """The status and the output of statements.py on the dumps `base` and `head` with the exception lines
        `exceptions`."""
        with tempfile.TemporaryDirectory() as temp:
            paths = []
            for name, rows in (("base.tsv", base), ("head.tsv", head)):
                path = Path(temp) / name
                path.write_text("".join(f"{n}\t{k}\t{t}\n" for n, k, t in rows), encoding="utf-8")
                paths.append(str(path))
            listed = Path(temp) / "exceptions.txt"
            listed.write_text("".join(f"{line}\n" for line in exceptions), encoding="utf-8")
            argv, sys.argv = sys.argv, ["statements.py", *paths, "--exceptions", str(listed)]
            try:
                with redirect_stdout(io.StringIO()) as printed, self.assertRaises(SystemExit) as status:
                    statements.main()
            finally:
                sys.argv = argv
        return status.exception.code, printed.getvalue()

    def test_unmarked_projection_shape(self):
        """In a dump without the kind `projection`, neither the field of the deleted structure nor the theorem
        written by hand in its namespace is taken for a projection."""
        base = dump(STRUCTURE, "def")
        code, printed = self.gate(base, [("M.kept", "def", "Nat")], ["M.S: deleted"])
        self.assertEqual(code, 1)
        self.assertIn("gone theorem M.S.helper", printed)
        self.assertIn("gone def M.S.x", printed)
        self.assertIn("unaccepted: 2", printed)
        _, _, inner, bad = statements.compare(table(base), {"M.kept": ("def", "Nat")}, {"M.S": "deleted"})
        self.assertEqual((sorted(inner), bad), (["M.S.mk", "M.S.rec"], ["M.S.helper", "M.S.x"]))

    def test_exception_line(self):
        """An exception line accepts the field, and the theorem written by hand stays unaccepted."""
        code, printed = self.gate(dump(STRUCTURE, "def"), [("M.kept", "def", "Nat")],
                                  ["M.S: deleted", "M.S.x: field of structure M.S (c:M.lean:2)"])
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


if __name__ == "__main__":
    unittest.main()
