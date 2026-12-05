/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A module that `lake exe certify` certifies completely

Each function returns a scalar parameter, binds a scalar or small natural
literal and returns it, or does so in each arm of a `cases` block on a byte, so
`lake exe certify --strict LeanCodegenTest.Codegen.Certified` certifies every
function and exits with 0. `five` and `natOf` return objects (`Nat`), so they
get `refines` and no `returns`, and a `total` whose result is the tagged word of
the natural number (`Source.Claim.totalCorrect_of_refines_denote_nat`). `constOf` and `natConst` have object
parameters (`constOf` also an erased type parameter), so they take the
validator route (`callee`) and get `refines`, stated as `CallRefines`, and no
`returns`. The module has no `certify_codegen` command:
the executable runs the same decision as the command on each function and
names the theorems it adds. The module imports only `Init`.
-/

namespace LeanCodegen.Tactic.CertifiedTests

/-- The first of two `UInt64` arguments. -/
def first (x : UInt64) (_ : UInt64) : UInt64 := x

/-- The constant byte `7`, ignoring a byte. -/
def seven (_ : UInt8) : UInt8 := 7

/-- The identity on `USize`. -/
def size (n : USize) : USize := n

/-- The natural number `5`, ignoring a word. -/
def five (_ : UInt32) : Nat := 5

/-- `1` when `b` is true and `2` otherwise. -/
def natOf (b : Bool) : Nat := if b then 1 else 2

/-- `7` when `b` is true and `9` otherwise. -/
def tagOf (b : Bool) : UInt8 := if b then 7 else 9

/-- The byte `7`, ignoring an erased type parameter and an object of that type. -/
def constOf {α : Type} (_ : α) : UInt8 := 7

/-- The natural number `3`, ignoring a natural number. -/
def natConst (_ : Nat) : Nat := 3

end LeanCodegen.Tactic.CertifiedTests
