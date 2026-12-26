/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
module

public import CertiLeanTest.Certify.ErasedMemberCallee

/-!
# Calls with erased arguments

The functions that `CertiLeanTest.Certify.ErasedMember` certifies. They call the local functions of
`CertiLeanTest.Certify.ErasedMemberCallee`. In a file outside the module system the compiler sees
their code and calls the versions without the type parameters.
-/

namespace CertiLeanTest.Certify.ErasedMember

/-- An erased argument and no world token. -/
public def pair (n : Nat) : Nat × Nat := twice Nat n

/-- An erased argument and the world token. -/
public def pairIO (n : Nat) : BaseIO (Nat × Nat) := twiceIO Nat n

/-- Two such calls between a release and a projection. -/
public def pairTwice (n : Nat) (names : List String) : BaseIO (Nat × List String) := do
  let numbers ← twiceIO Nat n
  let lists ← twiceIO (List String) names
  return (numbers.1, lists.2)

/-- Passes closures and a scalar beside the erased arguments. -/
public def kept (skip : Bool) (reference : IO.Ref Nat) : BaseIO (Option Nat) :=
  runWith skip reference.get fun n => return n + 1

end CertiLeanTest.Certify.ErasedMember
