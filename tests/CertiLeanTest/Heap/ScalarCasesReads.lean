/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify
import CertiLean.Simulation.Concrete.Body.Covered.ScalarCasesCheck
import CertiLeanTest.Heap.CoveredResetScalar
import CertiLeanTest.Certify.EarlierDecision

/-!
# Byte `cases` whose arms read scalar fields before a reset block

`Machine` below has the field layout of the state machine of `Std.Http.Protocol.H1` (six object
fields and three `Bool` fields), and `updateKeepAlive` is its update
`{ machine with keepAlive := machine.keepAlive && should }`. Lean 4.35 compiles it to a read of the
byte `keepAlive`, a `cases` on it lowered as an `if`, and in the arm `true` the reads of the six
object fields and of the byte `forcedFlush` before a reset block of `machine`:
`let keepAlive := sproj[6, 0] machine; cases keepAlive | false => return machine | true =>
(let reader := oproj[0] machine; ...; let forcedFlush := sproj[6, 1] machine;
jp resetjp _x isShared := ...; ...)`.
`checkScalarJoinsWith` takes scalar reads only before the `cases`, so it rejects this body at
every budget. `checkScalarCasesWith` also takes a byte `cases` (on a local of type `UInt8`, lowered
as an `if`) whose arms pass it, and scalar reads before such a `cases`; its soundness theorem
`checkScalarCasesOn_sound` gives the constructor `CoveredScalarJoinsReadyWith.scalarCases`,
whose simulation is `LocatedRecursiveWith.scalarIfJoins`.

`casesVerdict` is one kernel evaluation of `checkScalarCasesWith` at `resetCalls = true`, as
`scalarVerdictWith` of `CertiLeanTest.Heap.CoveredResetScalar` is of `checkScalarJoinsWith`.
It takes `updateKeepAlive` with budget 6 (the allocation of the slow arm) and not with budget 5;
`checkScalarJoinsWith` rejects it with budget 11. certify takes `updateKeepAlive` by
`Closing.Input.coveredScalarJoinsEntryRefinesWith` (before, it rejected it at the byte read).
`closeIfKept`, whose reset block in the arm binds a string constant, is outside
this fragment (`certilean_before_passes` pins the rejection), and the counted route, one of the last
passes, certifies it. These verdicts are examples; the soundness theorems hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredResetScalar (scalarVerdictWith)

namespace CertiLeanTest.Heap.ScalarCasesReads

/-- A connection state with the field layout of the state machine of `Std.Http.Protocol.H1`. -/
structure Machine where
  /-- The reader state. -/
  reader : List Nat
  /-- The writer state. -/
  writer : List Nat
  /-- The limits. -/
  config : Nat × Nat
  /-- The pending events. -/
  events : Array Nat
  /-- The last error. -/
  error : Option String
  /-- The time of the last event. -/
  instant : Option Nat
  /-- Whether the connection stays open. -/
  keepAlive : Bool
  /-- Whether the writer must flush. -/
  forcedFlush : Bool
  /-- Whether the body reader waits. -/
  pullBodyStalled : Bool

/-- The layouts of `Machine`: six object fields and three scalar bytes. -/
def machineLayouts : List ConstructorLayout := [⟨0, 6, 0, 3⟩]

/-- The state `machine` that stays open only when it was open and `should` holds. -/
def updateKeepAlive (machine : Machine) (should : Bool) : Machine :=
  { machine with keepAlive := machine.keepAlive && should }

/-- The state `machine` with the error `closed` when it stays open. -/
def closeIfKept (machine : Machine) : Machine :=
  if machine.keepAlive then { machine with error := some "closed" } else machine

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkScalarCasesWith` at `resetCalls = true` and `arms = true` on the first body
of the recording `r`, as `scalarVerdictWith`: in its emitter context, with the layouts `layouts` of
its parameters in order, no calls, fuel 64 and the budget `budget`, at the parameters and the owned
parameters. -/
def casesVerdict (r : Recording) (layouts : List (Option (List ConstructorLayout)))
    (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, CertiLeanTest.Heap.CoveredJoinsCheck.contextOf r d with
      | .code code, some context =>
          let params := d.params.toList
          checkScalarCasesWith context (fun _ _ => none) true budget (params.map (·.fvarId))
            (fun x => ((params.zip layouts).find? (·.1.fvarId == x)).bind (·.2))
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
            [] 64 code true
      | _, _ => false

example : casesVerdict (recording_of% updateKeepAlive) [some machineLayouts, none] 6 = true := by
  decide +kernel

example : casesVerdict (recording_of% updateKeepAlive) [some machineLayouts, none] 5 = false := by
  decide +kernel

example :
    scalarVerdictWith true (recording_of% updateKeepAlive) [some machineLayouts, none] 11 = false :=
  by decide +kernel

example : casesVerdict (recording_of% closeIfKept) [some machineLayouts] 11 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean updateKeepAlive

/-- `refines` of `updateKeepAlive` is the claim of the covered route with the scalar join check, at
budget 6 and the layouts of `Machine` at `machine`. -/
example : CoveredScalarJoinsEntryRefines
    (updateKeepAlive.certified.input.headerProgram updateKeepAlive.certified.inline_closure)
    (updateKeepAlive.certified.input.headerRuntime updateKeepAlive.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [updateKeepAlive.certified.input.declaration]))
    [updateKeepAlive.certified.input.declaration] updateKeepAlive.certified.input.declaration
    updateKeepAlive.certified.input.function 6 updateKeepAlive.certified.layouts :=
  updateKeepAlive.certified.refines

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let keepAlive.5 := sproj[6, 0] machine.4 is not an erased value, a small natural literal or a scalar literal
  line: join point resetjp.13 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes closeIfKept

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean closeIfKept
example := (closeIfKept.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ (asked := []))

end CertiLeanTest.Heap.ScalarCasesReads
