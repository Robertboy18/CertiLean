/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.CountedHeader
import CertiLean.Simulation.Concrete.Heap.Decrement.Call

/-!
# Tests for the release premise of the counted `dec` step

`LocatedEntryRelation.countedDecCallRecursive` (`Heap/DecrementCall.lean`) asks that every state of
its fact be `DecrementReady x`: when the state binds `x` to a heap object at a final count, the
object is a constructor whose object fields the source release keeps alive (`DecrementKept x`), or
an object of single-threaded count 1 whose worklist is `ReleaseReady`. The premise asks nothing of a
state where the count is not final, and the object at the address of `x` is found by the source
release, not assumed. The first example is an instance at a concrete state: `entryState` of
`CertiLeanTest.Certify.CountedHeader`, whose `y` names a constructor of single-threaded count 2,
is `DecrementKept y`. The second shows that the fact `fun _ => True` of the counted route of
`BodyModule.checkAt` is not `DecrementKept x`: at `cascadeState` a final `dec x` frees a field too.
The third is the cascade case of `DecrementReady`: the parent of `State.parentChild`, whose release
frees its child, is `DecrementReady` without being `DecrementKept`.
The last derives the earlier statement of `countedDecCallRecursive`, whose premise asked for
an object at the address of `x` at every state of the fact, from the restated theorem.
-/

namespace CertiLeanTest.Certify.CountedHeader

open CertiLean CertiLean.Runtime

/-- `entryState` is `DecrementKept y`: `y` names `sharedObject`, whose count 2 is not final, so
the premise `live` of `LocatedEntryRelation.countedDecCallRecursive` holds at the fact
`fun state => state = entryState` of the `dec y` of `decBody`. -/
example : CompCert.V318.Concrete.Runtime.DecrementKept ⟨`y⟩ entryState := by
  intro address object read lookup final
  have yRead : entryState.read ⟨`y⟩ = some (.heap 1) := rfl
  rw [yRead] at read
  cases read
  have yLookup : entryState.heap 1 = some sharedObject := rfl
  rw [yLookup] at lookup
  cases lookup
  have shared : sharedObject.header.references = .singleThreaded 2 := rfl
  rw [shared] at final
  cases final

/-- A constructor of count 1 whose only object field is the object at address 1. -/
def cascadeOuter : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 1] [] []

/-- A constructor with no fields and count 1. -/
def cascadeInner : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- `x` names `cascadeOuter` at address 0, whose field names `cascadeInner` at address 1. -/
def cascadeState : State :=
  ({ locals := fun _ => none
     heap := (Heap.empty.insert 0 cascadeOuter).insert 1 cascadeInner
     next := 2 } : State).write ⟨`x⟩ (.heap 0)

/-- **The fact `fun _ => True` is not `DecrementKept x`.** At `cascadeState` the final `dec x`
frees `cascadeOuter` and then its field, whose count 1 reaches zero (the cascade of
`lean_del_core`), so the release does not keep the field alive. This is why the counted route of
`BodyModule.checkAt`, which runs at `fun _ => True`, rejects every nonpersistent `dec`. -/
example : ¬ CompCert.V318.Concrete.Runtime.DecrementKept ⟨`x⟩ cascadeState := by
  intro kept
  obtain ⟨fields, usizeFields, scalarBytes, payload, keptFields⟩ :=
    kept (address := 0) (object := cascadeOuter) rfl rfl .singleThreaded
  have outerPayload : cascadeOuter.payload = .constructor [.heap 1] [] [] := rfl
  rw [outerPayload] at payload
  cases payload
  have innerLookup : cascadeState.heap 1 = some cascadeInner := rfl
  obtain ⟨object, lookup, kind⟩ := keptFields 1 (by simp)
  rw [innerLookup] at lookup
  cases lookup
  rcases kind with uncounted | stuck | ⟨references, single, below⟩
  · simp [cascadeInner] at uncounted
  · simp [cascadeInner] at stuck
  · simp only [cascadeInner, RefCount.singleThreaded.injEq] at single
    subst single
    simp at below

/-- `x` names the parent of `State.parentChild` at address 0. -/
def parentChildState : State := State.parentChild fun _ => some (.heap 0)

/-- **The cascade case of `DecrementReady`.** At `parentChildState` the parent has the final
count 1 and its worklist is `ReleaseReady` (`State.parentChild_releaseReady`), so the state is
`DecrementReady x`, although the release frees the child, whose count 1 reaches zero. -/
example : CompCert.V318.Concrete.Runtime.DecrementReady ⟨`x⟩ parentChildState := by
  intro address object read lookup _
  have xRead : parentChildState.read ⟨`x⟩ = some (.heap 0) := rfl
  rw [xRead] at read
  cases read
  have parentLookup :
      parentChildState.heap 0 =
        some ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 1] [] []⟩ := rfl
  rw [parentLookup] at lookup
  cases lookup
  exact .inr ⟨rfl, ReleaseReadyExcept.nil_iff.mpr (State.parentChild_releaseReady _)⟩

/-- `parentChildState` is not `DecrementKept x`: the only object field of the parent names the
child, whose count 1 does not cover the field once the parent is released. -/
example : ¬ CompCert.V318.Concrete.Runtime.DecrementKept ⟨`x⟩ parentChildState := by
  intro kept
  obtain ⟨fields, usizeFields, scalarBytes, payload, keptFields⟩ :=
    kept (address := 0) (object := ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 1] [] []⟩)
      rfl rfl .singleThreaded
  cases payload
  obtain ⟨object, lookup, kind⟩ := keptFields 1 (by simp)
  have childLookup :
      parentChildState.heap 1 = some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩ := rfl
  rw [childLookup] at lookup
  cases lookup
  rcases kind with uncounted | stuck | ⟨references, single, below⟩
  · simp at uncounted
  · simp at stuck
  · simp only [RefCount.singleThreaded.injEq] at single
    subst single
    simp at below

end CertiLeanTest.Certify.CountedHeader

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The earlier statement of `LocatedEntryRelation.countedDecCallRecursive`, whose `live`
asks for an object at the address of `x` at every state of `fact` and for the release premise at a
final count, follows from the restated theorem, whose `live` is `DecrementKept x` at every state
of `fact` (the object is found by the source release). -/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (live :
      ∀ {source : Runtime.State} {address : CertiLean.Runtime.Address},
        fact source → source.read objectId = some (.heap address) →
          ∃ object,
            source.heap address = some object ∧
              (object.header.references.Final →
                ∃ objectFields usizeFields scalarBytes,
                  object.payload = .constructor objectFields usizeFields scalarBytes ∧
                    CertiLean.Runtime.KeptFields source objectFields))
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 check false none next) :=
  LocatedEntryRelation.countedDecCallRecursive (cells := []) includes decrementRefinement
    checkedProgramInput header functionNames
    (fun holds => by
      intro address object read lookup final
      obtain ⟨found, foundLookup, kept⟩ := live holds read
      obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
      exact .inl (kept final))
    transport nextRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
