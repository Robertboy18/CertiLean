/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Present
import CertiLean.Tactic.Kernel

/-!
# The present arguments of a standard extern call

`presentEntries` keeps the entries at the parameters that are neither void nor erased, the
arguments that the emitter's `Direct.filterArguments` keeps
(`filterArguments_eq_present`). At the shape of `Array.mkEmpty`, an erased type parameter
followed by the capacity, it keeps the capacity, the tail of the values of a call, and
`presentEntries_eq_presentBy` with `presentBy_prefix` at one erased parameter gives the tail of
every list of entries; at the mask of `Array.getInternalBorrowed`'s shape, an erased type, two
present arguments and a trailing erased proof, `presentBy` keeps the middle two; at
the shape of `String.utf8ByteSize`, no erased parameter, it keeps every entry; the emitter
rejects arguments of another length, so no route starts there.
-/

namespace CertiLeanTest.Certify.ErasedCall

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime (DroppedParameter presentEntries presentBy
  presentEntries_eq_presentBy presentBy_prefix)

/-- The erased type parameter of `Array.mkEmpty`. -/
def typeParameter : Param .impure :=
  { fvarId := ⟨`α⟩, binderName := `α, type := erasedExpr, borrow := false }

/-- The capacity parameter of `Array.mkEmpty`. -/
def capacityParameter : Param .impure :=
  { fvarId := ⟨`c⟩, binderName := `c, type := mkConst ``Nat, borrow := false }

#guard DroppedParameter typeParameter && !DroppedParameter capacityParameter

/-- info: [7] -/
#guard_msgs in
#eval presentEntries DroppedParameter [typeParameter, capacityParameter] [5, 7]

#guard presentEntries DroppedParameter [typeParameter, capacityParameter] [5, 7] == [5, 7].tail

/-- At the shape of `Array.mkEmpty`, the present entries of every list are its tail. -/
example (entries : List Nat) :
    presentEntries DroppedParameter [typeParameter, capacityParameter] entries = entries.tail := by
  have mask : [typeParameter, capacityParameter].map DroppedParameter =
      List.replicate 1 true ++ List.replicate 1 false := by kernel_rfl
  rw [presentEntries_eq_presentBy, mask, presentBy_prefix, List.drop_one]

/-- The parameter of `String.utf8ByteSize`, a string. -/
def stringParameter : Param .impure :=
  { fvarId := ⟨`s⟩, binderName := `s, type := mkConst ``String, borrow := false }

/-- At the shape of `String.utf8ByteSize`, with no erased parameter, the present entries of
every list are the list. -/
example (entries : List Nat) :
    presentEntries DroppedParameter [stringParameter] entries = entries := by
  have mask : [stringParameter].map DroppedParameter =
      List.replicate 0 true ++ List.replicate 1 false := by kernel_rfl
  rw [presentEntries_eq_presentBy, mask, presentBy_prefix, List.drop_zero]

-- When the dropped parameter is not the first one, the present entries are not the tail.
#guard presentEntries DroppedParameter [capacityParameter, typeParameter] [5, 7] != [5, 7].tail

-- A trailing dropped entry (the erased proof of `Array.getInternalBorrowed ◾ xs i ◾`) is dropped.
#guard presentBy [true, false, false, true] [1, 2, 3, 4] == [2, 3]
#guard presentEntries DroppedParameter
  [typeParameter, capacityParameter, capacityParameter, typeParameter]
  [1, 2, 3, 4] == [2, 3]

/-- The emitter keeps the present argument and rejects arguments of another length. -/
def emitterKeeps (arguments : List CertiLean.EmitC.Surface.Expr) : Bool :=
  (CertiLean.EmitC.Direct.filterArguments DroppedParameter [typeParameter, capacityParameter]
    arguments).toBool

#guard !emitterKeeps []

end CertiLeanTest.Certify.ErasedCall
