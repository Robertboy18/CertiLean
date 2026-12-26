/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A module of Lean with literals, a once cell and an initializer

The C file that Lean writes for this module has string constants and every kind of closed term.
`CertiLeanTest.Certify.WholeModuleLiterals` certifies its functions, lowers this C file and compares
it with the C files of the certificates.
-/

namespace CertiLeanTest.Certify.ModuleLiterals

set_option compiler.extract_closed false in
/-- Applies `f` to a string that the C function makes from a string constant
(`lean_mk_string_unchecked`). -/
def onText (f : String → Nat) : Nat := f "text"

/-- Applies `f` to a large number. The C file reads it from a string constant with its digits
(`lean_cstr_to_nat`), at the first use. -/
def onNumber (f : Nat → Nat) : Nat := f 100000000000000000000

/-- Applies `f` to a string that is a static object of the C file. -/
def onStatic (f : String → Nat) : Nat := f "static"

/-- Applies `f` to an array that the C file computes at the first use, in a once cell. -/
def onCell (f : Array Nat → Nat) : Nat := f #[1, 2, 3]

/-- A constant that the initializer of the module computes. -/
def sevens : Array Nat := Array.replicate 3 7

/-- Applies `f` to the constant `sevens`. -/
def onConstant (f : Array Nat → Nat) : Nat := f sevens

/-- A reference that the initializer of the module makes. -/
initialize counter : IO.Ref Nat ← IO.mkRef 0

/-- Reads the reference `counter`. -/
def count : BaseIO Nat := counter.get

end CertiLeanTest.Certify.ModuleLiterals
