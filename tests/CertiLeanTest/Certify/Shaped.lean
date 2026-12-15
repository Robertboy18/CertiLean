/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Functions named like certificates of a namespace

`lake exe certify --strict` exits with 1 on this module. `Parser.certified.input` and
`Lexer.certified.callee.next.computes` are computable functions with code in the module's C file,
and `Parser.certified.output` is an external C function, all named like certificates of `Parser` and
`Lexer`, which are namespaces, not constants. Certify lists them under their own names with their
verdicts: the first two are certified, and `Parser.certified.output`, whose C function has no header
row, is not, so `--strict` exits with 1. Their external C functions (`lean_string_length`,
`lean_uint32_mul`) and the axioms of their code are in the trusted base.
-/

namespace CertiLeanTest.Certify.Shaped

namespace Parser.certified

/-- The length of `s`. -/
def input (s : String) : Nat := s.length

/-- An external C function with no header row. -/
@[extern "lean_shaped_test_external"]
opaque output : UInt32 → UInt32

end Parser.certified

/-- `3 * x`. -/
def Lexer.certified.callee.next.computes (x : UInt32) : UInt32 := x * 3

end CertiLeanTest.Certify.Shaped
