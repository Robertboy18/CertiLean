/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.CountedErase
import LeanCodegenTest.Heap.Run

/-!
# A counted call as a call of the erased module

The closed call of `firstExport` on the pair from `callerState` (`module_call`), in the module
`[internalDeclaration]` over the primitives without primitive calls, with the concrete reference
effects:

* `firstExport_erasedCall`: it is a closed call of the erased module
  `[internalDeclaration].map Source.eraseRCDecl` with the same result `.heap 0`
  (`CountedCallees.eraseRC_of_closedCall`).
* `firstExport_countedCall_erased`: the counted Clight call of the generated function from
  headroom 15 to 14, together with that erased call
  (`CountedCallees.countedClightCallRun_eraseRC_of_closedCall`).

A caller with reference-count instructions around a call, at the source:
`callFirstExport p := inc p; let r := firstExport p; dec p; return r` in the module
`callingModule = [callerDeclaration, internalDeclaration]`.

* `callingModule_callErasable`: both bodies are `CallErasable` for the names of the module, over
  the primitives without primitive calls with the concrete reference effects.
* `callerCode_eraseRC`: the erased caller is `let r := firstExport p; return r`.
* `callFirstExport_eraseRC_of_closedCall`: every closed call of `callFirstExport`, which calls
  `firstExport`, is a closed call of the erased module with the same result
  (`CallErasable.eraseRC_of_closedCall`, claim level (1)).
* `callerCode_exec`, `callFirstExport_closedCall`: from `stringState`, where the pair has count 1,
  `callFirstExport` on the pair is a closed call of `callingModule` with the result `.heap 0`:
  the increment raises the pair to count 2, `firstExport` drops it to 1, and the caller's
  decrement frees it.
* `callFirstExport_erasedCall`: that call is a closed call of the erased module with the same
  result.
-/

namespace LeanCodegenTest.Heap.CountedErase

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run

/-- The counted call of `firstExport` on the pair from `callerState` is a closed call of the
erased module with the result `.heap 0`. -/
theorem firstExport_erasedCall (primitives : LeanCodegen.Runtime.Primitives) :
    ∃ erasedFinal,
      Source.closedCall
          (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
          ([internalDeclaration].map Source.eraseRCDecl)
          (noCalls primitives).withConcreteReferenceEffects.call LeanCodegen.Source.Model.enter
          LeanCodegen.Source.Model.leave internalDeclaration.name [.heap 1] callerState
          erasedFinal (.heap 0) ∧
        (LeanCodegen.Source.Model.leave callerState releasedState).CountErasure erasedFinal :=
  (firstExport_countedCallees primitives).eraseRC_of_closedCall
    (counted := firstExportCounted (noCalls primitives)) rfl (module_call primitives).1

/--
**A counted call and its erased specification (claim level 1).** The call of `firstExport` on the
pair from `callerState` keeps the caller's reads, is a counted Clight call of the generated
function from headroom 15 to 14, and is a closed call of the erased module with the same result.
-/
theorem firstExport_countedCall_erased (primitives : LeanCodegen.Runtime.Primitives) :
    ((∀ fvarId,
        (LeanCodegen.Source.Model.leave callerState releasedState).read fvarId =
          callerState.read fvarId) ∧
      CountedClightCallRun checked (LeanCodegen.EndToEnd.dispatcher checked)
        Program.GeneratedMainInlineHeader.identifiers.projection
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function
        (GeneratedValueType ·
          (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.type)
        15 14 [.heap 1] callerState (LeanCodegen.Source.Model.leave callerState releasedState)
        (.heap 0)) ∧
      ∃ erasedFinal,
        Source.closedCall
            (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
            ([internalDeclaration].map Source.eraseRCDecl)
            (noCalls primitives).withConcreteReferenceEffects.call LeanCodegen.Source.Model.enter
            LeanCodegen.Source.Model.leave internalDeclaration.name [.heap 1] callerState
            erasedFinal (.heap 0) ∧
          (LeanCodegen.Source.Model.leave callerState releasedState).CountErasure erasedFinal := by
  have typed :
      ParametersTyped
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.params.toList
        [.heap 1] :=
    .cons (.heap _ _ obj_emission) .nil
  have meets :
      ParametersAtLeast entryFloor callerState.heap
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.params.toList
        [.heap 1] := by
    refine And.intro ?_ trivial
    intro address _ argument
    cases argument
    exact ⟨sharedPair, 2, rfl, rfl,
      show entryFloor (uniqFVarId 1) ≤ 2 by rw [entryFloor_pId]; decide⟩
  exact (firstExport_countedCallees primitives).countedClightCallRun_eraseRC_of_closedCall
    (counted := firstExportCounted (noCalls primitives)) rfl (module_call primitives).1 typed
    meets 14

/-- The local of the caller's result. -/
def resultId : FVarId := uniqFVarId 3

/-- The call `let r := firstExport p` of the caller. -/
def callDecl : LetDecl .impure where
  fvarId := resultId
  binderName := `r
  type := LeanCodegen.EndToEnd.tobj
  value := .fap ``LeanCodegen.EndToEnd.FirstExport.firstExport #[.fvar (uniqFVarId 1)]

/-- The body of the caller, `inc p; let r := firstExport p; dec p; return r`: the increment gives
the call the reference that `firstExport` consumes, and the decrement drops the caller's. -/
def callerCode : Code .impure :=
  .inc (uniqFVarId 1) 1 true false
    (.let callDecl (.dec (uniqFVarId 1) 1 false false none (.return resultId)))

/-- The caller `callFirstExport` with the owned parameter `p`. -/
def callerDeclaration : Decl .impure where
  name := `LeanCodegenTest.Heap.CountedErase.callFirstExport
  levelParams := []
  type := LeanCodegen.EndToEnd.tobj
  params := #[EndToEnd.parameter 1 `p EndToEnd.obj]
  value := .code callerCode
  inlineAttr? := none

/-- The module of the caller and `firstExport`. -/
def callingModule : List (Decl .impure) := [callerDeclaration, internalDeclaration]

/-- The names of the declarations of `callingModule`. -/
def ModuleName (name : Name) : Prop :=
  name = callerDeclaration.name ∨ name = internalDeclaration.name

/-- Both bodies of `callingModule` are call-erasable for its names: the caller is an increment, a
call of `firstExport`, a decrement and a return, and `firstExport` a projection, an increment, a
decrement and a return. -/
theorem callingModule_callErasable (primitives : LeanCodegen.Runtime.Primitives) :
    ∀ d ∈ callingModule, ModuleName d.name → ∀ body, d.value = .code body →
      LeanCodegen.Simulation.Concrete.Heap.CallErasable
        (noCalls primitives).withConcreteReferenceEffects ModuleName body := by
  have refinement := LeanCodegen.Runtime.withConcreteReferenceEffects_refines (noCalls primitives)
  intro d member _ body value
  simp only [callingModule, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · cases value
    exact .inc (.call rfl (Or.inr rfl) (.dec refinement (.ret _)))
  · cases value
    exact .oproj rfl (.inc (.dec refinement (.ret _)))

/-- The erasure of the caller is `let r := firstExport p; return r`. -/
theorem callerCode_eraseRC : Source.eraseRC callerCode = .let callDecl (.return resultId) := by
  simp [callerCode, Source.eraseRC]

/-- **A call with reference-count instructions around it, erased (claim level 1).** For every
primitive set, every closed call of `callFirstExport` in `callingModule` over the primitives
without primitive calls with the concrete reference effects, from `state` to `finalState` with
`result`, is a closed call of `callFirstExport` in the erased module
`callingModule.map Source.eraseRCDecl` from `state` with `result`, to a state that `finalState`
is up to counts and freed objects. -/
theorem callFirstExport_eraseRC_of_closedCall (primitives : LeanCodegen.Runtime.Primitives)
    {arguments : List LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (call :
      Source.closedCall
        (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        callingModule (noCalls primitives).withConcreteReferenceEffects.call
        LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave callerDeclaration.name
        arguments state finalState result) :
    ∃ erasedFinal,
      Source.closedCall
          (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
          (callingModule.map Source.eraseRCDecl)
          (noCalls primitives).withConcreteReferenceEffects.call LeanCodegen.Source.Model.enter
          LeanCodegen.Source.Model.leave callerDeclaration.name arguments state erasedFinal
          result ∧
        finalState.CountErasure erasedFinal :=
  LeanCodegen.Simulation.Concrete.Heap.CallErasable.eraseRC_of_closedCall
    (fun _ _ _ _ _ step => False.elim step) (callingModule_callErasable primitives)
    (Or.inl rfl) call (LeanCodegen.Runtime.State.CountErasure.refl state)

/-! ## A run of the caller -/

/-- The entry of `callFirstExport` from `stringState`: `p` bound to the pair, whose count is 1, in
a fresh frame. -/
def callerEntry : LeanCodegen.Runtime.State :=
  (LeanCodegen.Source.Model.enter stringState).write (uniqFVarId 1) (.heap 1)

/-- After `inc p`: the pair has count 2. -/
def callerIncremented : LeanCodegen.Runtime.State :=
  callerEntry.replaceObject 1 sharedPair

/-- After `let r := firstExport p`: the heap `releasedState` of the callee, the locals of the
caller, and `r` bound to the cell. -/
def callerReturned : LeanCodegen.Runtime.State :=
  (LeanCodegen.Source.Model.leave callerIncremented releasedState).write resultId (.heap 0)

/-- After `dec p`: the pair, whose count is 1, is freed, and the cell it held drops from count 2 to
count 1. -/
def callerReleased : LeanCodegen.Runtime.State :=
  (callerReturned.eraseObject 1).replaceObject 0
    ((cellObject.withReferences (cellObject.header.references.increment 1)).withReferences
      (.singleThreaded 1))

/--
The body of `callFirstExport` from `callerEntry`, with the closed calls of `callingModule` as its
calls, returns the cell and ends in `callerReleased`: the increment raises the count of the pair to
2, the call of `firstExport` is the closed call of its body from `calleeEntry`
(`callerExecution`), and the decrement of `p`, whose count is then 1, frees the pair and drops the
cell to count 1.
-/
theorem callerCode_exec (primitives : LeanCodegen.Runtime.Primitives) :
    Exec
      (Source.withCall
        (LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        (Source.closedCall callingModule (noCalls primitives).withConcreteReferenceEffects.call
          LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave))
      JoinEnv.empty callerEntry callerCode (.returned (.heap 0) callerReleased) := by
  have entryRead : callerEntry.read (uniqFVarId 1) = some (.heap 1) := by
    simp [callerEntry, LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read]
  have increment :
      LeanCodegen.Runtime.Increment (.heap 1) 1 true false callerEntry callerIncremented :=
    .heap (show callerEntry.heap 1 = some pairObject from rfl)
  have incrementedRead : callerIncremented.read (uniqFVarId 1) = some (.heap 1) := entryRead
  have call :
      Source.closedCall
        (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        callingModule (noCalls primitives).withConcreteReferenceEffects.call
        LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave internalDeclaration.name
        [.heap 1] callerIncremented
        (LeanCodegen.Source.Model.leave callerIncremented releasedState) (.heap 0) :=
    Source.closedCall_body (.tail _ (.head _)) rfl (s₀ := calleeEntry) rfl
      (Source.exec_mono (fun _ _ _ _ _ call => (call : False).elim)
        (callerExecution (noCalls primitives)))
  have returnedRead : callerReturned.read (uniqFVarId 1) = some (.heap 1) := by
    simp [callerReturned, callerIncremented, callerEntry, LeanCodegen.Source.Model.leave,
      LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.State.write,
      LeanCodegen.Runtime.State.read, resultId, LeanCodegen.uniqFVarId]
  have pairFinal :
      LeanCodegen.Runtime.SynchronousReleaseStep [.heap 1] callerReturned
        [.heap 0, .tagged (3 : UInt32).toNat] (callerReturned.eraseObject 1) :=
    .final (show callerReturned.heap 1 = some (sharedPair.withReferences (.singleThreaded 1))
      from rfl) .singleThreaded rfl
  have cellNonfinal :
      LeanCodegen.Runtime.SynchronousReleaseStep [.heap 0, .tagged (3 : UInt32).toNat]
        (callerReturned.eraseObject 1) [.tagged (3 : UInt32).toNat] callerReleased :=
    .nonfinal
      (show (callerReturned.eraseObject 1).heap 0 =
          some (cellObject.withReferences (cellObject.header.references.increment 1)) from rfl)
      rfl
  have decrement :
      LeanCodegen.Runtime.ReferenceDecrement (.heap 1) 1 false false none callerReturned
        callerReleased :=
    .genericHeap rfl
      (.tail pairFinal (.tail cellNonfinal (.tail (.tagged _ _ _) (.refl [] _))))
  have resultRead : callerReleased.read resultId = some (.heap 0) := by
    simp [callerReleased, callerReturned, LeanCodegen.Runtime.State.eraseObject,
      LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.State.write,
      LeanCodegen.Runtime.State.read]
  exact
    .increment entryRead increment
      (.letStep (.fullApply (.cons (.fvar incrementedRead) .nil) call)
        (.decrement returnedRead decrement (.return resultRead)))

/-- **A closed call of `callFirstExport`.** For every primitive set, `callFirstExport` on the pair
from `stringState` is a closed call of `callingModule` over the primitives without primitive calls
with the concrete reference effects, with the result `.heap 0`, ending in the heap of
`callerReleased`, where the pair is freed. -/
theorem callFirstExport_closedCall (primitives : LeanCodegen.Runtime.Primitives) :
    Source.closedCall
      (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
      callingModule (noCalls primitives).withConcreteReferenceEffects.call
      LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave callerDeclaration.name
      [.heap 1] stringState (LeanCodegen.Source.Model.leave stringState callerReleased)
      (.heap 0) :=
  Source.closedCall_body (.head _) rfl rfl (callerCode_exec primitives)

/-- **The call of `callFirstExport`, erased (claim level 1).** For every primitive set, the closed
call `callFirstExport_closedCall` is a closed call of `callFirstExport` in the erased module
`callingModule.map Source.eraseRCDecl` from `stringState` with the result `.heap 0`, to a state
that the counted final state is up to counts and freed objects
(`callFirstExport_eraseRC_of_closedCall`). -/
theorem callFirstExport_erasedCall (primitives : LeanCodegen.Runtime.Primitives) :
    ∃ erasedFinal,
      Source.closedCall
          (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
          (callingModule.map Source.eraseRCDecl)
          (noCalls primitives).withConcreteReferenceEffects.call LeanCodegen.Source.Model.enter
          LeanCodegen.Source.Model.leave callerDeclaration.name [.heap 1] stringState erasedFinal
          (.heap 0) ∧
        (LeanCodegen.Source.Model.leave stringState callerReleased).CountErasure erasedFinal :=
  callFirstExport_eraseRC_of_closedCall primitives (callFirstExport_closedCall primitives)

#print axioms callingModule_callErasable
#print axioms callFirstExport_eraseRC_of_closedCall
#print axioms callerCode_exec
#print axioms callFirstExport_closedCall
#print axioms callFirstExport_erasedCall

end LeanCodegenTest.Heap.CountedErase
