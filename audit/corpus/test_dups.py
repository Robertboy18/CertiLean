"""The unused declarations of scripts/dups.py: a declaration that an attribute registers is used."""
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "scripts"))
import dups  # noqa: E402

SOURCE = """namespace Lib

/-- Registered with a second attribute on the same line. -/
@[tactic certified, no_fallback] def evalTactic : Nat := 0

@[command_elab certifiedCmd]
def elabCommandOf : Nat := 0

@[term_elab certifiedTerm] def elabTermOf : Nat := 0

@[macro certifiedMacro] def expandOf : Nat := 0

/-- Inlined, which registers nothing. -/
@[macro_inline] def inlined : Nat := 0

def plain : Nat := 0

def called : Nat := 0

def caller : Nat := called

end Lib
"""


class UnusedTest(unittest.TestCase):
    def test_registered_declarations_are_used(self):
        with tempfile.TemporaryDirectory() as tree:
            library = pathlib.Path(tree) / "CertiLean"
            library.mkdir()
            (library / "Lib.lean").write_text(SOURCE, encoding="utf-8")
            # Auditing existence and axioms is not a call to the theorem.
            audit = library.parent / "audit"
            audit.mkdir()
            (audit / "Axioms.lean").write_text("#assert_axioms Lib.plain\n", encoding="utf-8")
            declarations = dups.scan(tree, ["CertiLean"])
            unused = {d["name"].split(".")[-1] for d in dups.unused(tree, declarations)}
        self.assertEqual(unused, {"inlined", "plain", "caller"})


if __name__ == "__main__":
    unittest.main()
