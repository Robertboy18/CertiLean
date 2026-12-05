/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Ground statics whose flexible array members are initialized

The string, constructor and closure literals of `tests/LeanCodegenTest/Codegen/Ground.lean`
(`greeting`, `mixedConstant`, `functions`, `answer`) in a module that imports only `Init`, so
that `lean -c` prints the C of Lean 4.35's `emitGroundDecl` for them without this repository.
`check.sh` compiles that C with CompCert 3.18.
-/

/-- A string constant: a static `lean_string_object`. -/
def greeting : String := "hello"

/-- Addition of two natural numbers, applied partially in `functions`. -/
def addBoth (a b : Nat) : Nat := a + b

/-- A structure with object, `USize` and scalar fields. -/
structure Mixed where
  label : String
  word : USize
  small : UInt32
  flag : UInt8

/-- A constructor constant: a static `lean_ctor_object` with three `m_objs` entries. -/
def mixedConstant : Mixed := ⟨"m", 7, 70000, 3⟩

/-- An array of two closures: two static `lean_closure_object`s and a `lean_array_object`. -/
def functions : Array (Nat → Nat) := #[addBoth 1, addBoth 2]

/-- A function whose results are the ground strings `"yes"` and `"no"`. -/
def answer (b : Bool) : String :=
  if b then "yes" else "no"
