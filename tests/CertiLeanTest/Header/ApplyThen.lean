/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosureModule
import CertiLean.Simulation.Concrete.Closure.Initialization
import CertiLean.Simulation.Concrete.HeapImage
import CertiLeanTest.Closure.BodyReadyTo
import CertiLeanTest.Header.ApplyCallees

/-!
# A closure-applying wrapper with its generated callees, at its own program

`applyThenPair f a` (`CertiLeanTest.Header.ApplyCallees`) applies its closure parameter `f` to
`a`, then calls the generated `natPair` on the result, which calls the generated `natId`.
`certilean applyThenPair` certifies it on the counted closure route with the module of the
body, and `applyThenPair.certified.refines` states the refinement for every call relation whose
callees run as counted calls (`CalleesRun`), keep the caller's locals and return objects. This
module discharges every premise of that theorem in the one generated program
`applyThenPair.certified.input.program`:

* `applyThenPairTable`: the callee table of that program holds `lean_inc` and the generated
  `natIdFunction` (`NatIdTable`), so `NatIdTable.calleesRun` gives `CalleesRun` at its dispatcher
  for `natIdCall`, the source calls of `natId` on a tagged natural below `2 ^ 63`.
* `natIdClosure`: the closure of `natId` at arity 1 without fixed arguments, allocated at address
  0 of the empty state with count 1; `natIdApplication`: applying it to the tagged `5` from every
  state whose heap holds it at address 0 is an exclusive saturating application of
  `MatchedApplyClosure natIdCall`, with result the tagged `5`.
* `pairApplication`: the same closure with count 2 (`sharedNatIdState`, `pairState true`),
  applied to the tagged `5`, is a shared saturating application of `MatchedApplyClosure natIdCall`:
  the release after the call takes the count back to 1 and the object stays in the heap; at count
  1 (`pairState false`) it is the exclusive application of `natIdApplication`.
* `applyThenPair_typed`: the closure and the tagged `5` have the parameter types of the body.
* `applyThenPair_runAt`: entered with them in the frame of `pairState shared`, the body
  terminates in the model of the claim (the applications `MatchedApplyClosure natIdCall`, the
  calls of `natPair` and `natId` closed): the application, then the closed call of `natPair`, whose
  body makes the closed call of `natId` and allocates the pair at address 1. `applyThenPair_run`
  is its exclusive instance.
* `thenCode`: for the block that names `natIdFunction`, the code map that sends every function
  with a partial application source function to the block of its identifier and every other name
  to that block (`sourceCode` of `CertiLeanTest.Closure.BodyReadyTo`); `thenCode_natId`, it
  sends `natId` to that block.
* `applyThenPair_countedRunAt`: so, at that code map, `applyThenPair.certified.refines` gives the
  `ClosureCountedCallRun` of the generated function of `applyThenPair` from that state, the
  exclusive and the shared one, with every premise of the claim discharged (the callee premise
  `CalleesRun` by the run of the generated `natIdFunction`, the code-map premise `pointers` by
  `sourceCode_pointers`); `applyThenPair_countedRun` is its exclusive instance.
* `natIdClosure_closures`: the heap of that state holds closures only.
* `applyThenPair_steps`: from every memory, `lean_alloc_closure` of the code pointer of
  `natIdFunction` at arity 1 returns a fresh block, and the generated C function of
  `applyThenPair`, called on the pointer to it and the tagged word of `5` in the resulting memory,
  steps back to every caller frame with a value related to the pair: the memory of the closure
  satisfies every memory premise of `ClosureCountedCallRun` (the state relation, the ready counts,
  the closure block, the related and cast arguments).

The results are about one generated program; the `NatIdTable` results they use hold for every
program whose callee table holds `natIdFunction`.
-/

namespace CertiLeanTest.Header.ApplyThen

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLeanTest.Header.ApplyCallees

set_option maxRecDepth 65536 in
/-- **The callee-table premise at the program of the wrapper.** The generated program of
`applyThenPair` satisfies `NatIdTable`: its definition names are distinct, and it holds `lean_inc`
from the LP64 header and the generated `natIdFunction`, the function lowered for `natId` in the
module of `applyThenPair` (`Closing.Input.header_mem` and `Closing.Input.lowered_mem`). -/
theorem applyThenPairTable : NatIdTable applyThenPair.certified.input.program :=
  ⟨applyThenPair.certified.input.programCertificate.definitionNamesNodup,
    header_member% applyThenPair "lean_inc" leanIncDefinition,
    lowered_member% natId in applyThenPair⟩

/-- The closure of `natId` at arity 1 without fixed arguments, allocated at address 0 of the empty
state, with count 1, and its address. -/
def natIdClosure : CertiLean.Runtime.State × CertiLean.Runtime.Value :=
  CertiLean.Runtime.State.empty.allocateClosure ``natId 1 []

/-- **The matched applications of `natIdCall` are not empty.** From every state whose heap holds
the closure of `natIdClosure` at address 0, applying it to the tagged `5` is an exclusive
saturating application of `natIdCall` that erases the closure object, with result the tagged
`5`; the call keeps the state, so the closure object is in place after it. -/
theorem natIdApplication (state : CertiLean.Runtime.State)
    (lookup : state.heap 0 = natIdClosure.1.heap 0) :
    MatchedApplyClosure natIdCall natIdClosure.2 [.tagged 5] state (state.eraseObject 0)
      (.tagged 5) :=
  .inl ⟨⟨0, _, ``natId, [], state, rfl,
    lookup.trans (CertiLean.Runtime.State.allocateClosure_lookup _ _ _ _), rfl, rfl,
    by decide, by decide, ⟨rfl, rfl, 5, by decide, rfl, rfl⟩, rfl⟩,
    by rintro _ _ _ _ _ - ⟨-, rfl, -⟩; rfl⟩

/-- The closure of `natIdClosure` with count 2: it has a second holder. -/
abbrev sharedNatIdObject : CertiLean.Runtime.HeapObject :=
  (CertiLean.Runtime.HeapObject.initialClosure ``natId 1 []).withReferences (.singleThreaded 2)

/-- The state of `natIdClosure` with the count of the closure raised to 2. -/
abbrev sharedNatIdState : CertiLean.Runtime.State :=
  { natIdClosure.1 with heap := natIdClosure.1.heap.insert 0 sharedNatIdObject }

/-- The state the run of `applyThenPair` starts from: the state of `natIdClosure`, or with
`shared` the state `sharedNatIdState`, whose closure has count 2. -/
abbrev pairState (shared : Bool) : CertiLean.Runtime.State :=
  cond shared sharedNatIdState natIdClosure.1

/-- The state after the application of the closure at address 0 from `state`: without `shared`
the closure object is erased; with `shared` its count goes from 2 back to 1. -/
abbrev pairAfter (shared : Bool) (state : CertiLean.Runtime.State) :
    CertiLean.Runtime.State :=
  cond shared (state.replaceObject 0 (sharedNatIdObject.withReferences (.singleThreaded 1)))
    (state.eraseObject 0)

/-- **The matched applications of `natIdCall`, exclusive and shared.** From every state whose
heap holds the closure of `pairState shared` at address 0, applying it to the tagged `5` is a
saturating application of `natIdCall` with result the tagged `5`, to `pairAfter shared state`:
without `shared` the exclusive one of `natIdApplication`; with `shared` a shared one, whose call
keeps the state and whose release after the call takes the count of the closure from 2 back to 1,
so the object stays in the heap. -/
theorem pairApplication (shared : Bool) (state : CertiLean.Runtime.State)
    (lookup : state.heap 0 = (pairState shared).heap 0) :
    MatchedApplyClosure natIdCall natIdClosure.2 [.tagged 5] state (pairAfter shared state)
      (.tagged 5) := by
  cases shared
  · exact natIdApplication state lookup
  · have found : state.heap 0 = some sharedNatIdObject :=
      lookup.trans (CertiLean.Runtime.Heap.insert_self natIdClosure.1.heap 0 sharedNatIdObject)
    refine .inr ⟨⟨0, sharedNatIdObject, ``natId, [], state, state, rfl, found, ?_, rfl,
      by decide, by decide, .nil _, ⟨rfl, rfl, 5, by decide, rfl, rfl⟩,
      .genericHeap rfl (.tail (.nonfinal found rfl) (.refl _ _))⟩, ?_⟩
    · intro equal
      injection equal with equal
      omega
    · intro address closure_eq
      cases (show CertiLean.Runtime.Value.heap 0 = .heap address from closure_eq)
      simp only [pairAfter, Bool.cond_true, CertiLean.Runtime.State.replaceObject,
        CertiLean.Runtime.Heap.insert_self, Option.isSome_some]

/-- The top-half primitives of the claim of `applyThenPair`: the closure applications are the
matched applications of `natIdCall`. -/
noncomputable abbrev pairPrimitives : CertiLean.Runtime.Primitives :=
  CertiLean.Source.Model.prims.withApplyClosure (MatchedApplyClosure natIdCall)

/-- The arities of the partial applications in the claim of `applyThenPair`: those of the
declarations of its module. -/
noncomputable abbrev pairGlobals : CertiLean.GlobalInfo :=
  CertiLean.GlobalInfo.ofDecls
    [applyThenPair.certified.declaration,
      applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input.declaration,
      applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input.declaration]

/-- The declarations whose calls the claim of `applyThenPair` closes: `natPair` and `natId`. -/
noncomputable abbrev pairMembers : List (Decl .impure) :=
  List.map Closing.Input.declaration
    [applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input,
      applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input]

/-- The closure of `natIdClosure` and the tagged `5` have the parameter types of the body of
`applyThenPair` (both are objects). -/
theorem applyThenPair_typed :
    ParametersTyped applyThenPair.certified.input.declaration.params.toList
      [natIdClosure.2, .tagged 5] :=
  .cons (.heap 0 _ rfl) (.cons (.tagged 5 _ rfl) .nil)

set_option maxRecDepth 65536 in
/-- **A terminating source run through the application.** Entered with the closure of
`natIdClosure` and the tagged `5` in the frame of the state of the closure, the body of
`applyThenPair` returns the pair at address 1 in the model of its claim: the application of the
closure (`natIdApplication`), then the closed call of `natPair` (`Source.closedCall_body`), whose
body makes the closed call of `natId` (an increment of a tagged value and a return) and allocates
the pair. -/
theorem applyThenPair_run :
    ∃ entryState bodyState,
      CertiLean.bindParams
          (CertiLean.Runtime.model (pairPrimitives.closeCallsAt pairGlobals pairMembers))
          applyThenPair.certified.input.declaration.params.toList [natIdClosure.2, .tagged 5]
          (CertiLean.Source.Model.enter natIdClosure.1) = some entryState ∧
      CertiLean.Exec
          (CertiLean.Runtime.model (pairPrimitives.closeCallsAt pairGlobals pairMembers))
          .empty entryState applyThenPair.certified.input.code (.returned (.heap 1) bodyState) :=
  ⟨_, _, rfl,
    .letStep (.closureApply rfl (.cons (.fvar rfl) .nil) (natIdApplication _ rfl))
      (.letStep (.fullApply (.cons (.fvar rfl) .nil)
        (CertiLean.Source.closedCall_body
          (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply pairGlobals))
          (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
          (leave := CertiLean.Source.Model.leave) (P := pairMembers)
          (d := applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input
            |>.declaration)
          (.head _) rfl rfl
          (.letStep (.fullApply (.cons (.fvar rfl) .nil)
            (CertiLean.Source.closedCall_body
              (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply pairGlobals))
              (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
              (leave := CertiLean.Source.Model.leave) (P := pairMembers)
              (d := applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input
                |>.declaration)
              (.tail _ (.head _)) rfl rfl
              (.increment rfl (CertiLean.Runtime.Increment.taggedChecked _ _ _) (.return rfl))))
            (.letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl)
              (.return rfl)))))
        (.return rfl))⟩

set_option maxRecDepth 65536 in
/-- **A terminating source run through the application.** Entered with the closure at address 0
and the tagged `5` in the frame of `pairState shared`, the body of `applyThenPair` returns the
pair at address 1 in the model of its claim: the application of the closure
(`pairApplication`: exclusive, or shared with `shared`), then the closed call of `natPair`
(`Source.closedCall_body`), whose body makes the closed call of `natId` (an increment of a tagged
value and a return) and allocates the pair. The exclusive case is `applyThenPair_run`. -/
theorem applyThenPair_runAt (shared : Bool) :
    ∃ entryState bodyState,
      CertiLean.bindParams
          (CertiLean.Runtime.model (pairPrimitives.closeCallsAt pairGlobals pairMembers))
          applyThenPair.certified.input.declaration.params.toList [natIdClosure.2, .tagged 5]
          (CertiLean.Source.Model.enter (pairState shared)) = some entryState ∧
      CertiLean.Exec
          (CertiLean.Runtime.model (pairPrimitives.closeCallsAt pairGlobals pairMembers))
          .empty entryState applyThenPair.certified.input.code (.returned (.heap 1) bodyState) := by
  cases shared
  · exact applyThenPair_run
  · exact
    ⟨_, _, rfl,
      .letStep (.closureApply rfl (.cons (.fvar rfl) .nil) (pairApplication true _ rfl))
        (.letStep (.fullApply (.cons (.fvar rfl) .nil)
          (CertiLean.Source.closedCall_body
            (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply pairGlobals))
            (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
            (leave := CertiLean.Source.Model.leave) (P := pairMembers)
            (d := applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input
              |>.declaration)
            (.head _) rfl rfl
            (.letStep (.fullApply (.cons (.fvar rfl) .nil)
              (CertiLean.Source.closedCall_body
                (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply pairGlobals))
                (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
                (leave := CertiLean.Source.Model.leave) (P := pairMembers)
                (d := applyThenPair.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input
                  |>.declaration)
                (.tail _ (.head _)) rfl rfl
                (.increment rfl (CertiLean.Runtime.Increment.taggedChecked _ _ _) (.return rfl))))
              (.letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl)
                (.return rfl)))))
          (.return rfl))⟩

-- `applyThenPair` applies its closure parameter, then calls the member `natPair`, whose body
-- applies no closure: a body of the line route with no call of a callee that applies closures,
-- so its claim is `ModuleEntryClosureCountedReachedRefines`, which also holds the closure heap
-- relation at the initial memory of the program, and its second part keeps the closure blocks.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``applyThenPair.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureCountedReachedRefines do
      throwError "applyThenPair: unexpected claim {body}"

/-- For the block `block`, the code map that sends every function with a partial application
source function in the emitter context of `applyThenPair` to the block of its identifier in the
program of `applyThenPair`, and every other name to `block`. -/
noncomputable abbrev thenCode (block : Block) : Name → Value :=
  CertiLeanTest.Closure.BodyReadyTo.sourceCode applyThenPair.certified.input.directContext
    (clightModel applyThenPair.certified.input.program
      (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
        (dispatcher applyThenPair.certified.input.program))).findSymbol
    (.pointer block Offset.zero)

set_option maxRecDepth 65536 in
/-- At the block of `natIdFunction`, `thenCode` sends `natId` to it: the emitter context of
`applyThenPair` resolves `natId` to function facts whose C name the LP64 context names by
`natIdIdentifier`, so every partial application source function of `natId` has that identifier. -/
theorem thenCode_natId {block : Block}
    (symbol :
      (clightModel applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program)).findSymbol natIdIdentifier =
        some block) :
    thenCode block ``natId = .pointer block Offset.zero :=
  CertiLeanTest.Closure.BodyReadyTo.sourceCode_of_identifier
    (fun source =>
      CertiLeanTest.Closure.BodyReadyTo.identifier_of_resolved (by decide +kernel) source)
    symbol

/-- **The general route's premises are jointly satisfiable.** In the one generated program
`applyThenPair.certified.input.program`, for a block that names `natIdFunction` (`symbol`, which
`NatIdTable.symbol` at `applyThenPairTable` provides) and the code map `thenCode` of it:
`CalleesRun` for `natIdCall` at the dispatcher (`NatIdTable.calleesRun` at `thenCode_natId`), the
calls of `natIdCall` keep the state and return objects, the code map points every function to the
block of its emitted C function (`sourceCode_pointers`), the inputs are typed
(`applyThenPair_typed`) and the source run terminates (`applyThenPair_runAt`), so the second part
of `applyThenPair.certified.refines`, the claim that keeps the closure blocks, at the
inhabited call relation `natIdCall` (`pairApplication`), gives the `ClosureCountedCallRun` of the
generated function of `applyThenPair` from `pairState shared` (the closure of `natIdClosure` with
count 1, or with `shared` count 2), with the pair at address 1: from every world and memory
related to that state with the counts and the closure blocks, and C arguments related to the
closure and the tagged `5`, the generated C function returns a value related to the pair. -/
theorem applyThenPair_countedRunAt (shared : Bool) {block : Block}
    (symbol :
      (clightModel applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program)).findSymbol natIdIdentifier =
        some block) :
    ∃ finalState : CertiLean.Runtime.State,
      ClosureCountedCallRun applyThenPair.certified.input.program
        (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program))
        dispatcherIds applyThenPair.certified.input.function
        (GeneratedValueType · applyThenPair.certified.input.declaration.type)
        (thenCode block) 0
        [natIdClosure.2, .tagged 5] (pairState shared) finalState (.heap 1) := by
  obtain ⟨entryState, bodyState, bound, run⟩ := applyThenPair_runAt shared
  exact ⟨_,
    (applyThenPair.certified.refines
      (applyThenPairTable.calleesRun dispatcherIds symbol (thenCode_natId symbol))
      (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl)
      (by rintro _ _ _ _ _ ⟨-, -, _, -, -, rfl⟩; trivial)
      (fun source => CertiLeanTest.Closure.BodyReadyTo.sourceCode_pointers source)).1.2.toWith
      _ _ _ _ _ applyThenPair_typed bound run⟩

/-- `applyThenPair_countedRunAt` from the state of `natIdClosure`, whose closure has count 1. -/
theorem applyThenPair_countedRun {block : Block}
    (symbol :
      (clightModel applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program)).findSymbol natIdIdentifier =
        some block) :
    ∃ finalState : CertiLean.Runtime.State,
      ClosureCountedCallRun applyThenPair.certified.input.program
        (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program))
        dispatcherIds applyThenPair.certified.input.function
        (GeneratedValueType · applyThenPair.certified.input.declaration.type)
        (thenCode block) 0
        [natIdClosure.2, .tagged 5] natIdClosure.1 finalState (.heap 1) :=
  applyThenPair_countedRunAt false symbol

/-- The heap of `natIdClosure` holds closures only: its one object is the closure of `natId`. -/
theorem natIdClosure_closures (address : Nat) (object : CertiLean.Runtime.HeapObject)
    (lookup : natIdClosure.1.heap address = some object) :
    ∃ function arity fixedArgs, object.payload = .closure function arity fixedArgs := by
  simp only [natIdClosure, CertiLean.Runtime.State.allocateClosure,
    CertiLean.Runtime.State.allocate, CertiLean.Runtime.State.empty,
    CertiLean.Runtime.Heap.insert, CertiLean.Runtime.Heap.empty] at lookup
  split at lookup
  · cases lookup
    exact ⟨_, _, _, rfl⟩
  · cases lookup

/-- **The generated C of `applyThenPair` runs on a closure that `lean_alloc_closure` builds.** In
the one generated program `applyThenPair.certified.input.program`, there is a block that names
`natIdFunction`, and from every memory `memory`: `lean_alloc_closure` of the pointer to that block
at arity 1 without fixed arguments returns the fresh block `memory.nextBlock` (no
`lean_closure_set` follows), and in the resulting memory, for every caller frame, the call of the
generated function of `applyThenPair` on the pointer to the fresh block and the tagged word of `5`
steps back to the caller's frame with a result value related to the pair at address 1 in a later
world. The memory premises of `applyThenPair_countedRun` hold there: the entry world of `memory`
extended by the closure block relates the source state of `natIdClosure` to it
(`GeneratedFunctionStateRelation.ofEmptyHeap` and `Includes.stateRelation_of_initialization`),
its heap holds closures only, so the counts are ready (`EmbeddedClosureHeapRelation.countsReady`),
the pointer represents the closure and the tagged word the tagged `5`, and the casts to the object
parameter types fix them. -/
theorem applyThenPair_steps :
    ∃ block,
      (clightModel applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program)).findSymbol natIdIdentifier =
        some block ∧
      ∀ memory : Memory.State, ∃ allocatedMemory closureMemory,
        (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
            (dispatcher applyThenPair.certified.input.program)).externalCall
            (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
            [.pointer block Offset.zero, constructorNaturalValue 1, constructorNaturalValue 0]
            memory
            (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
              (dispatcher applyThenPair.certified.input.program)).emptyTrace
            (.pointer memory.nextBlock Offset.zero) allocatedMemory ∧
          ClosureRuntimeLayer.SetterCalls
            (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
              (dispatcher applyThenPair.certified.input.program))
            memory.nextBlock 0 [] allocatedMemory closureMemory ∧
          ∀ (caller : Clight.Function)
            (callerLocals : ClightSemantics.LocalEnvironment
              (clightModel applyThenPair.certified.input.program
                (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
                  (dispatcher applyThenPair.certified.input.program))))
            (callerTemps : ClightSemantics.TempEnvironment
              (clightModel applyThenPair.certified.input.program
                (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
                  (dispatcher applyThenPair.certified.input.program))))
            (continuation : ClightSemantics.Continuation
              (clightModel applyThenPair.certified.input.program
                (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
                  (dispatcher applyThenPair.certified.input.program))))
            (temporary : Clight.Ident),
            ∃ resultValue finalMemory, ∃ finalAllocation : BlockAllocation, ∃ traces,
              ClightSemantics.Steps
                (clightModel applyThenPair.certified.input.program
                  (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
                    (dispatcher applyThenPair.certified.input.program)))
                (Clight1FunctionEntry applyThenPair.certified.input.program
                  (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
                    (dispatcher applyThenPair.certified.input.program)))
                (.calling (.internal applyThenPair.certified.input.function)
                  [.pointer memory.nextBlock Offset.zero, .long (taggedWord 5)]
                  (.call (some temporary) caller callerLocals callerTemps continuation)
                  closureMemory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              finalAllocation.ValueRelation (.heap 1) resultValue := by
  obtain ⟨block, symbol, -⟩ := applyThenPairTable.symbol
  refine ⟨block, symbol, fun memory => ?_⟩
  obtain ⟨finalState, run⟩ := applyThenPair_countedRun symbol
  have codePointer := thenCode_natId symbol
  have emptyClosures :
      EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock).embedding
        (thenCode block) CertiLean.Runtime.State.empty.heap memory := by
    intro address object function arity fixedArgs lookup
    exact absurd lookup (by simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty])
  obtain ⟨allocatedMemory, closureMemory, allocated, set, relation, closures, -, pointer⟩ :=
    ((closureRuntimeIncludes_dispatcher applyThenPair.certified.input.program).lift
        (ClosureApplicationRuntimeLayer.Call applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program))).stateRelation_of_initialization
      (function := ``natId) (arity := 1) (fixedArgs := []) (targets := [])
      (GeneratedFunctionStateRelation.ofEmptyHeap (ids := dispatcherIds)
        (composites := applyThenPair.certified.input.program.composites)
        (locals := ClightSemantics.emptyLocalEnvironment
          (clightModel applyThenPair.certified.input.program
            (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
              (dispatcher applyThenPair.certified.input.program))))
        rfl rfl
        { blockValid := fun lookup => by cases lookup
          rangeFreeable := fun lookup => by cases lookup
          scalarWritable := fun lookup => by cases lookup
          arrayElementWritable := fun lookup => by cases lookup })
      emptyClosures (by decide) (by decide) codePointer rfl (by simp)
      (fun _ found => by cases found)
  rw [codePointer] at allocated
  refine ⟨allocatedMemory, closureMemory, allocated, set,
    fun caller callerLocals callerTemps continuation temporary => ?_⟩
  have casted :
      ArgumentsCasted applyThenPair.certified.input.program
        (ClosureApplicationRuntimeLayer.extend applyThenPair.certified.input.program
          (dispatcher applyThenPair.certified.input.program))
        closureMemory (applyThenPair.certified.input.function.parameters.map Prod.snd)
        [.pointer memory.nextBlock Offset.zero, .long (taggedWord 5)] := by
    show ArgumentsCasted _ _ closureMemory
      [CertiLean.EndToEnd.objectType, CertiLean.EndToEnd.objectType] _
    exact
      .cons
        (Scalar.cast_canonical (Memory.scalarContext applyThenPair.certified.input.program.composites)
          (memory := closureMemory)
          (show Scalar.CanonicalFor CertiLean.EndToEnd.objectType
              (.pointer memory.nextBlock Offset.zero) from trivial))
        (.cons
          (Scalar.cast_canonical
            (Memory.scalarContext applyThenPair.certified.input.program.composites)
            (memory := closureMemory)
            (show Scalar.CanonicalFor CertiLean.EndToEnd.objectType
                (.long (taggedWord 5)) from trivial))
          .nil)
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, -, -, related, -⟩ :=
    run _ _ closureMemory _ caller callerLocals callerTemps continuation temporary
      relation.runtime (closures.countsReady natIdClosure_closures) closures
      (fun _ ⟨_, _, found⟩ => by cases found)
      (.cons pointer (.cons ⟨.tagged 5 (by decide), trivial⟩ .nil)) casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, related⟩

/-- info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms applyThenPairTable thenCode_natId natIdApplication pairApplication
  applyThenPair_typed applyThenPair_runAt applyThenPair_run applyThenPair_countedRunAt
  applyThenPair_countedRun natIdClosure_closures applyThenPair_steps

end CertiLeanTest.Header.ApplyThen
