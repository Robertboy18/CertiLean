/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Functions named like certificates of a namespace

`lake exe certify --strict` exits with 1 on this module. `Parser.codegen.input` and
`Lexer.codegen.callee.next.computes` are computable functions with code in the module's C file,
named like certificates of `Parser` and `Lexer`, which are namespaces, not constants. Certify
lists them under their own names with their verdicts, and their external C functions
(`lean_string_length`, `lean_uint32_mul`) and the axioms of their code are in the trusted base.
-/

namespace LeanCodegenTest.Codegen.Shaped

namespace Parser.codegen

/-- The length of `s`. -/
def input (s : String) : Nat := s.length

end Parser.codegen

/-- `3 * x`. -/
def Lexer.codegen.callee.next.computes (x : UInt32) : UInt32 := x * 3

end LeanCodegenTest.Codegen.Shaped
