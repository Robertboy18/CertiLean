/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.ScalarCasesCheck
import CertiLean.EndToEnd.Closing.Covered.ScalarJoinsEntry
import CertiLeanTest.Heap.CoveredJoinsCheck
import CertiLeanTest.Heap.ResetNestedCheck

/-!
# A nested structure update under an outer scalar field

`Machine.setInput` below updates a field of the inner structure `reader` of a structure `Machine`
that also has a `Bool` field: `{ m with reader := { m.reader with input := x } }`. Lean 4.35
compiles it to a body that reads the outer scalar field (`sproj`) and the object fields of `m`,
among them `reader := m.0`, before the reset block of `m`, whose body declares the reset block of
`reader`. The scalar join check takes the outer prefix (`checkScalarResetPrefixWith`), and its
reset block passes the nested reset check only when the field layouts of `m` give the layouts of
the inner structure at position 0.

`casesOnVerdict` is one kernel evaluation (`decide +kernel`) of `checkScalarCasesOn … true` on the
recorded impure body, with the layouts and the field layouts of its parameters in order, no calls
and fuel 64:
* `Machine.setInput` passes it with the layouts of `Machine` and the field layouts
  `[(0, readerLayouts)]` with budget 3 and not 2, and with no field layouts at no budget (shown with
  budget 8): the field layouts are what the check needs;
* with wrong inner layouts (`[(0, wrongLayouts)]`) it fails at every budget (shown with 8);
* `Flagged.setInput`, whose inner structure also has a `Bool` field, which the body reads among the
  inner field reads, passes it with the inner layouts (shown with budget 8): the reads of the holder
  of the inner reset block may read scalar fields too.

certify takes `Machine.setInput` by the covered route with reset blocks: every earlier search of
the route fails, and the route then runs the scalar check at the field layouts of the reset blocks
of fields of parameters (`resetFields`), the layouts of all the constructors of the inductive type
of the constructor that the reset block of `reader` reuses at the position of the projection.
`f.certified.refines` is `CoveredScalarJoinsEntryRefines` at budget 3, the layouts of `Machine` and
the field layouts `f.certified.fieldLayouts`, from `Closing.Input.coveredScalarJoinsEntryRefinesWith`,
which holds for every program; this declaration is one example of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ResetNestedCheck (contextOf)

namespace CertiLeanTest.Heap.ScalarNestedReset

/-- A reader: its state and its input. -/
structure Reader where
  /-- The state. -/
  state : List Nat
  /-- The input. -/
  input : List Nat

/-- A machine: a reader, the output and whether it stays open. -/
structure Machine where
  /-- The reader. -/
  reader : Reader
  /-- The output. -/
  output : List Nat
  /-- Whether the machine stays open. -/
  keepAlive : Bool

/-- A reader with a flag: its state, its input and whether it is closed. -/
structure FlaggedReader where
  /-- The state. -/
  state : List Nat
  /-- The input. -/
  input : List Nat
  /-- Whether the reader is closed. -/
  closed : Bool

/-- A machine whose reader has a flag. -/
structure Flagged where
  /-- The reader. -/
  reader : FlaggedReader
  /-- The output. -/
  output : List Nat
  /-- Whether the machine stays open. -/
  keepAlive : Bool

/-- The layouts of `Machine` and `Flagged`: two object fields and one scalar byte. -/
def machineLayouts : List ConstructorLayout := [⟨0, 2, 0, 1⟩]

/-- The layouts of `Reader`: two object fields. -/
def readerLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩]

/-- Layouts that are not those of `Reader`: three object fields. -/
def wrongLayouts : List ConstructorLayout := [⟨0, 3, 0, 0⟩]

/-- The layouts of `FlaggedReader`: two object fields and one scalar byte. -/
def flaggedLayouts : List ConstructorLayout := [⟨0, 2, 0, 1⟩]

/-- The machine `m` with the input `x`. -/
def Machine.setInput (m : Machine) (x : List Nat) : Machine :=
  { m with reader := { m.reader with input := x } }

/-- The machine `m` with the input `x`, whose reader has a flag. -/
def Flagged.setInput (m : Flagged) (x : List Nat) : Flagged :=
  { m with reader := { m.reader with input := x } }

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkScalarCasesOn` at `resetCalls = true` and `arms = true` on the first body
of the recording `r`, in its emitter context, with the layouts `layouts` and the field layouts
`fields` of its parameters in order, no calls, fuel 64 and the budget `budget`, at the parameters,
the owned parameters and no selected arm. -/
def casesOnVerdict (r : Recording) (layouts : List (Option (List ConstructorLayout)))
    (fields : List (Option (List (Nat × List ConstructorLayout)))) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d with
      | .code code, some context =>
          let params := d.params.toList
          checkScalarCasesOn context (fun _ _ => none) true budget (params.map (·.fvarId))
            (fun x => ((params.zip layouts).find? (·.1.fvarId == x)).bind (·.2))
            (fun x => ((params.zip fields).find? (·.1.fvarId == x)).bind (·.2))
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
            [] 64 code true
      | _, _ => false

example : casesOnVerdict (recording_of% Machine.setInput) [some machineLayouts, none]
    [some [(0, readerLayouts)], none] 3 = true := by
  decide +kernel

example : casesOnVerdict (recording_of% Machine.setInput) [some machineLayouts, none]
    [some [(0, readerLayouts)], none] 2 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% Machine.setInput) [some machineLayouts, none]
    [none, none] 8 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% Machine.setInput) [some machineLayouts, none]
    [some [(0, wrongLayouts)], none] 8 = false := by
  decide +kernel

example : casesOnVerdict (recording_of% Flagged.setInput) [some machineLayouts, none]
    [some [(0, flaggedLayouts)], none] 8 = true := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Machine.setInput

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Flagged.setInput

/-- `refines` of `Machine.setInput` is the claim of the covered route with reset blocks for a body
with scalar field reads before its reset block, in the module of `Machine.setInput` alone, at
budget 3, the layouts of `Machine` at `m` and the field layouts of its reset blocks of fields, in
a world of the boundary that relates the scalar fields of the source heap to the placed memory
(`ScalarHeapReady`). -/
example : CoveredScalarJoinsEntryRefines
    (Machine.setInput.certified.input.headerProgram Machine.setInput.certified.inline_closure)
    (Machine.setInput.certified.input.headerRuntime Machine.setInput.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [Machine.setInput.certified.input.declaration]))
    [Machine.setInput.certified.input.declaration] Machine.setInput.certified.input.declaration
    Machine.setInput.certified.input.function 3 Machine.setInput.certified.layouts
    Machine.setInput.certified.fieldLayouts :=
  Machine.setInput.certified.refines

end CertiLeanTest.Heap.ScalarNestedReset
