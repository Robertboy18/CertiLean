/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Header.RowCalls
import CertiLean.Runtime.RefCount.KeptFields

/-!
# Tests for the counted route over header-row calls, and the `dec` of the source models

`addByte` of `CertiLeanTest.Header.RowCalls` calls `lean_uint8_add`, a row of the header table,
and is certified on the line route with the header links `addByte.certified.links`. The first example
proves `EndToEnd.EntryCountedRefines` at headroom 0 for it (compiler IR → C refinement, with `CountsReady 0` at
the entry) by `LineCalleeReady.entryCountedRefines_linked` over the same links and the body facts
`addByte.certified.body_ready`: the header-row call is a counted run that keeps the counts of the
caller (`Header.countedCallsRefine_externLinks`, its left disjunct `Header.HeaderLink`).

`pickLt` calls `lean_uint16_dec_lt`, a row of the header table, and increments a borrowed
parameter in each arm. The counted route of certify takes the header rows as call targets with
the links of the callee route (`pickLt.certified.links`), and its `refines` is
`EntryCountedRefines` at headroom 0 from `LineCalleeReady.entryCountedRefines_linked` or
`CalleeEntryReady.entryCountedRefines_linked`, with no `total`.

The last examples run a `dec` at the source models of certify,
`CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals)`, whose decrement step is
`Runtime.ReferenceDecrement`: a persistent `dec` keeps the state, a `dec` of a single-threaded
count `k + 2` lowers it to `k + 1`, and a `dec` of a `stuck` count keeps the state, each for every
continuation that has a run. `decBody` is a concrete body with a persistent `dec` and a `dec` of
a shared object; it returns at those models (`decBody_exec`), it has no run at the empty decrement
relation, and every `EntryCountedRefines` for it gives a Clight run from that source run. The
counted route takes no nonpersistent `dec`; the run-check route takes them on owned locals
(`BodyProfile.checkRun`). The dispatcher runtime has the rules
`Call.taggedDec` and `Call.heapDec` of `lean_dec` and `lean_dec_ref`, and
`LocatedEntryRelation.countedDecCallRecursive` is the counted step over them for a tagged value,
an uncounted or stuck object, a single-threaded or thread-shared count above `1`, a constructor
at a final count whose fields the release keeps alive, and an object of single-threaded count `1`
whose release worklist is `ReleaseReady` (the cascade of `lean_del_core`), at every state with
`DecrementReady` of the decremented local. `BodyModule.checkAt` still rejects every nonpersistent
`dec` (`BodyModule.checkAt_rc_dec_nonpersistent`): its counted route runs at the fact
`fun _ => True`, which does not give `DecrementReady` at the `dec`.
-/

namespace CertiLeanTest.Certify.CountedHeader

open CertiLeanTest.Header.RowCalls

/-- `addByte` refines from callers with `CountsReady 0`, through the header-row call of
`lean_uint8_add` (`LineCalleeReady.entryCountedRefines_linked`). -/
example :
    CertiLean.EndToEnd.EntryCountedRefines addByte.certified.program addByte.certified.function
      addByte.certified.declaration addByte.certified.code 0 :=
  CertiLean.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked
    addByte.certified.ready addByte.certified.links
    (fun link member => by
      simp only [addByte.certified.links, List.mem_singleton] at member
      subst member
      exact .inl (CertiLean.CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions
        CertiLean.EmitC.LP64ClightContext.sourceIdentifier_injective rfl))
    addByte.certified.body_ready fun _ => rfl

/-- `a` when `x < y`, else `b`, for borrowed `a` and `b`: a call of `lean_uint16_dec_lt` and an
increment in each arm. -/
def pickLt (a : @& Nat) (b : @& Nat) (x y : UInt16) : Nat := if x < y then a else b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickLt

example : pickLt.certified.links.map Prod.fst = [``UInt16.decLt] := rfl

/-- `refines` of the counted route over the header link of `lean_uint16_dec_lt` is
`EntryCountedRefines` at headroom 0. -/
example :
    CertiLean.EndToEnd.EntryCountedRefines pickLt.certified.program pickLt.certified.function
      pickLt.certified.declaration pickLt.certified.code 0 :=
  pickLt.certified.refines

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLeanTest.Certify.CountedHeader.pickLt.certified.total

section Decrement

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

variable (globals : GlobalInfo) {joins : JoinEnv} {state : State} {x : FVarId}
  {next : Code .impure} {result : ExecResult (model (Source.Model.prims.withPartialApply globals))}

/-- A persistent `dec` executes at the source models of certify, at every count, check flag and
object count: every run of its continuation is a run of the `dec`. -/
example {value : Value} (hread : state.read x = some value) (n : Nat) (check : Bool)
    (objects : Option Nat)
    (hnext : Exec (model (Source.Model.prims.withPartialApply globals)) joins state next result) :
    Exec (model (Source.Model.prims.withPartialApply globals)) joins state
      (.dec x n check true objects next) result :=
  Source.Model.exec_dec_persistent globals hread n check objects hnext

/-- A `dec` of a heap object of single-threaded count `k + 2` executes at the source models of
certify, checked or not: every run of its continuation from the state with the count `k + 1` is a
run of the `dec`. -/
example {address : Address} {object : HeapObject} {k : Nat}
    (hread : state.read x = some (.heap address)) (hlookup : state.heap address = some object)
    (hcount : object.header.references = .singleThreaded (k + 2)) (check : Bool)
    (hnext :
      Exec (model (Source.Model.prims.withPartialApply globals)) joins
        (state.replaceObject address (object.withReferences (.singleThreaded (k + 1)))) next
        result) :
    Exec (model (Source.Model.prims.withPartialApply globals)) joins state
      (.dec x 1 check false none next) result :=
  Source.Model.exec_dec_nonfinal globals hread hlookup (by rw [hcount]; rfl) check hnext

/-- A `dec` of a heap object of `stuck` count executes at the source models of certify and keeps
the state: every run of its continuation is a run of the `dec`. -/
example {address : Address} {object : HeapObject}
    (hread : state.read x = some (.heap address)) (hlookup : state.heap address = some object)
    (hcount : object.header.references = .stuck) (check : Bool)
    (hnext : Exec (model (Source.Model.prims.withPartialApply globals)) joins state next result) :
    Exec (model (Source.Model.prims.withPartialApply globals)) joins state
      (.dec x 1 check false none next) result := by
  refine Source.Model.exec_dec_nonfinal globals hread hlookup (by rw [hcount]; rfl) check ?_
  rw [← hcount, State.replaceObject_withReferences_self hlookup]
  exact hnext

end Decrement

section DecrementRun

/-! A concrete body that runs both forms of `dec` and returns: `x` is a persistent object (count
`uncounted`, the `m_rc = 0` of a persistent object) and `y` a shared one (single-threaded count 2).
The counted route takes no nonpersistent `dec`: `BodyModule.checkAt` rejects it
(`BodyModule.checkAt_rc_dec_nonpersistent`), so the claim instance below takes the refinement as a
hypothesis. -/

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

/-- An object parameter (`lean_object*`) named `name`, owned. -/
def decParam (name : Name) : Param .impure where
  fvarId := ⟨name⟩
  binderName := name
  type := ImpureType.object
  borrow := false

/-- `dec x` (persistent), `dec y` (checked, nonpersistent), `return x`. -/
def decBody : Code .impure :=
  .dec ⟨`x⟩ 1 true true none (.dec ⟨`y⟩ 1 true false none (.return ⟨`x⟩))

/-- A declaration of parameters `x` and `y` with body `decBody`. -/
def decDecl : Decl .impure where
  name := `decBody
  levelParams := []
  type := ImpureType.object
  params := #[decParam `x, decParam `y]
  value := .code decBody
  inlineAttr? := none

/-- A constructor with no fields and count `uncounted`. -/
def persistentObject : HeapObject where
  header := { references := .uncounted, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- A constructor with no fields and single-threaded count 2. -/
def sharedObject : HeapObject where
  header := { references := .singleThreaded 2, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- The caller's state: `persistentObject` at address 0 and `sharedObject` at address 1. -/
def callerState : State where
  locals := fun _ => none
  heap := (Heap.empty.insert 0 persistentObject).insert 1 sharedObject
  next := 2

/-- The state of the body after binding `x` to address 0 and `y` to address 1. -/
def entryState : State :=
  ((Source.Model.enter callerState).write ⟨`x⟩ (.heap 0)).write ⟨`y⟩ (.heap 1)

/-- `entryState` with the count of `sharedObject` lowered to 1. -/
def finalState : State :=
  entryState.replaceObject 1 (sharedObject.withReferences (.singleThreaded 1))

/-- **`decBody` runs at the source models of certify.** At
`Runtime.model (Source.Model.prims.withPartialApply globals)`, for every `globals`, `decBody` from
`entryState` returns `x` in `finalState`: the persistent `dec x` keeps the state
(`Source.Model.exec_dec_persistent`) and `dec y` lowers the count of `y` from 2 to 1
(`Source.Model.exec_dec_nonfinal`). -/
theorem decBody_exec (globals : GlobalInfo) :
    Exec (model (Source.Model.prims.withPartialApply globals)) .empty entryState decBody
      (.returned (.heap 0) finalState) :=
  Source.Model.exec_dec_persistent globals rfl 1 true none <|
    Source.Model.exec_dec_nonfinal globals rfl rfl rfl true (.return rfl)

/-- With an empty decrement relation, `decBody` has no run from `entryState`. -/
example (globals : GlobalInfo)
    {result : ExecResult (model { Source.Model.prims.withPartialApply globals with
        decrement := fun _ _ _ _ _ _ _ => False })} :
    ¬ Exec (model { Source.Model.prims.withPartialApply globals with
        decrement := fun _ _ _ _ _ _ _ => False }) .empty entryState decBody result
  | .decrement _ hdec _ => hdec

open CompCert.V318.Concrete CompCert.V318.Concrete.Runtime in
/-- **The counted claim on `decBody` (compiler IR → C refinement).** Every `EntryCountedRefines` of a Clight
function for `decDecl` and `decBody` gives, from `callerState` and the arguments
`[.heap 0, .heap 1]`, an `EntryCountedCallRun` that returns `.heap 0` in
`Source.Model.leave callerState finalState`, the caller's state with the count of `sharedObject`
lowered to 1. -/
example (program : CheckedProgram) (function : CompCert.V318.Clight.Function)
    (refines : EndToEnd.EntryCountedRefines program function decDecl decBody 0) :
    EntryCountedCallRun program (EndToEnd.dispatcher program) EndToEnd.dispatcherIds function
      (GeneratedValueType · decDecl.type) 0 [.heap 0, .heap 1] callerState
      (Source.Model.leave callerState finalState) (.heap 0) :=
  refines [.heap 0, .heap 1] callerState entryState (.heap 0) finalState
    (.cons (.heap 0 _ rfl) (.cons (.heap 1 _ rfl) .nil)) rfl (decBody_exec _)

end DecrementRun

end CertiLeanTest.Certify.CountedHeader
