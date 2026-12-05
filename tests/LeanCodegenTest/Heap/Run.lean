/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.Counted
import LeanCodegen.Simulation.Concrete.Heap.CalleesModule
import LeanCodegen.Simulation.Concrete.Heap.ModuleBoundary
import LeanCodegen.EndToEnd.FirstExport.Execution
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegenTest.Heap.Boundary

/-!
# A counted call on a mixed heap

The callee is `firstExport`, the body that Lean's default pipeline produces for
`LeanCodegen.EndToEnd.FirstExport.firstExport`: `let fst := p.0; inc fst; dec p; return fst`. `certify` rejects it only because the
reference-count instruction `inc fst` follows the projection ("inc _uniq.2 is not a let, a cases
block on a byte or a return"); `firstExport_countedRunReady` gives its `CountedRunReady` at every
headroom, with the count floor `entryFloor` (`CountsAtLeast`: the count of `p` is at least 2, one
reference of `p` is the callee's and one the caller's).

The caller heap `callerState`:

* address 0: the `Option.some` cell with the field 7;
* address 1: the pair `(some 7, 3)`, a constructor whose count is 2;
* address 2: the string `"lean"`, which the callee does not touch.

`caller_boundary` builds the `HeapBoundary` of `callerState` at headroom 15 from the empty CompCert
memory: the image of the cell and the pair (`HeapBoundary.of_heapImage`), the string in a fresh
block with count word 1 (`HeapBoundary.allocate`), and one increment of the pair
(`HeapBoundary.increment`). `callerExecution` is the source run of the callee from `callerState`
with `p` bound to the pair: the increment raises the cell to 2 and the decrement lowers the pair
to 1.

`mixed_call`: in `clightModel checked (dispatcher checked)`, the call of the generated C function
of `firstExport` on the pointer to the pair steps back to the caller's frame, the
`HeapBoundary` holds after the return at headroom 14 (`lower_countedClightCallRun_heapBoundary`),
the string is the same source object, and its count word still holds 1.

`firstExportArguments o n`: the inputs of `firstExport` on `(o, n)` (`argumentImage`) as arguments
placed by a heap image (`ImageArguments`); `firstExport_placement` gives, in every initial memory,
their `HeapBoundary` and the relation of the source argument to its C value
(`HeapBoundary.of_imageArguments`).
-/

namespace LeanCodegenTest.Heap.Run

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Boundary (stringObject noLocals_allocation)

/-! ## The callee -/

/-- The entry floor of `firstExport`: the count of its parameter `p` is at least 2; the callee owns
one reference and the caller keeps one. -/
def entryFloor (fvarId : FVarId) : Nat :=
  if fvarId.name = (uniqFVarId 1).name then 2 else 0

theorem entryFloor_pId : entryFloor (uniqFVarId 1) = 2 := by
  simp [entryFloor]

theorem entryFloor_fstId : entryFloor (uniqFVarId 2) = 0 := by
  simp [entryFloor]

/--
The body of `firstExport` is a counted run from headroom `headroom + 1` to `headroom`, at the
floor `entryFloor`, on every runtime that includes the reference-count layer, for every primitive
set with the concrete reference effects: the projection `let fst := p.0`, the increment `inc fst`
after it, the decrement `dec p` of the owned parameter, and the return of `fst`.
-/
theorem firstExport_countedRunReady {clightRuntime : Concrete.Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes clightRuntime)
    (primitives : LeanCodegen.Runtime.Primitives) (headroom : Nat) :
    CountedRunReady programCertificate checked clightRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects directContext internalDeclaration.type headroom
      (headroom + 1) entryFloor internalCode := by
  obtain ⟨ownership⟩ := ownershipHeader
  obtain ⟨ids, release, projection_eq⟩ := LeanCodegen.EndToEnd.DropExport.releaseHeader
  exact
    .projection rfl emittedProgram rfl rfl rfl entryFloor_fstId
      (.inc includes ownership (by decide)
        (.dec (LeanCodegen.Runtime.withConcreteReferenceEffects_refines primitives) release
          projection_eq.symm (objectLayout_eq release)
          (show 1 < CountsAtLeast.raiseFloor entryFloor (uniqFVarId 2) 1 (uniqFVarId 1) by decide)
          (.return (uniqFVarId 2)
            (functionSectionCertificate.codeReturnTypesReady declaration_mem
              value_eq).letDecl_next.increment_next.decrement_next.returned
            (Nat.le_refl _))))

/-- The local `v_p_1_` of the parameter lowering of `firstExport` has the C identifier of its
name. -/
theorem parameterLowering_sourceIdentifiersAgree :
    parameterLowering.2.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [parameterLowering_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

/-- `firstExport` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
noncomputable def firstExportCallee (clightRuntime : Concrete.Runtime.Interface) :
    GeneratedCallee checked clightRuntime where
  baseContext := resolved.context LeanCodegen.EndToEnd.FirstExport.runtime
  directContext := directContext
  declaration := internalDeclaration
  code := internalCode
  info := information
  lowered := lowered
  placement := placement clightRuntime .stop
  outerEmpty := rfl
  joinPoints := emitJoinPoints_eq
  context_eq := rfl
  functionInfo := requireFunction_eq
  active := by decide
  value := value_eq
  functionEmission := definition_eq
  parametersReady := functionSectionCertificate.functionParametersCNamesReady declaration_mem
  boxedParametersReady := functionSectionCertificate.boxedEntryParametersReady declaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique declaration_mem value_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady declaration_mem value_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady declaration_mem value_eq
  jumpTypesReady := functionSectionCertificate.codeJumpTypesReady declaration_mem value_eq
  selfCallsReady := selfCallsReady
  partialApplicationsReady := ⟨programPartialApplicationsReady _⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady declaration_mem value_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady declaration_mem value_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady declaration_mem value_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty ⟨partialApplicationsReady⟩
  globals := GlobalInfo.empty
  globalsCovered := Readiness.ContextCoversGlobals.empty directContext
  ready := codeReady GlobalInfo.empty
  origins := .cons parameterOrigin .nil
  parameters_eq := lowered_parameters
  namesNodup := by
    rw [lowered_parameters, lowered_variables]
    simp [LeanCodegen.EndToEnd.sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [lowered_parameters]
    intro binding member
    simp only [List.mem_singleton] at member
    subst member
    exact .pointer _ _
  loweringIdentifiers := parameterLowering_sourceIdentifiersAgree
  localNamesInjective :=
    EndToEnd.localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := by
    intro binding member
    have members : internalDeclaration.params.toList =
        [EndToEnd.parameter 1 (.num `p 1) EndToEnd.obj] := rfl
    rw [members, List.mem_singleton] at member
    subst member
    exact directContext_localType

/-! ## The caller heap -/

/-- The image of the cell `some 7` at address 0 and the pair `(some 7, 3)` at address 1. -/
abbrev callerImage : HeapImage :=
  (argumentImage (some 7) 3).1

/-- The source state of `callerImage` followed by the string `"lean"` at address 2. -/
def stringState : LeanCodegen.Runtime.State :=
  (callerImage.source.allocate stringObject).1

/-- The source object of the cell `some 7`, with count 1. -/
def cellObject : LeanCodegen.Runtime.HeapObject :=
  LeanCodegen.Runtime.HeapObject.initialConstructor
    (ConstructorImage.info ⟨1, [.tagged (7 : UInt32).toNat]⟩) [.tagged (7 : UInt32).toNat]

/-- The source object of the pair `(some 7, 3)`, with count 1. -/
def pairObject : LeanCodegen.Runtime.HeapObject :=
  LeanCodegen.Runtime.HeapObject.initialConstructor
    (ConstructorImage.info ⟨0, [.ref 0, .tagged (3 : UInt32).toNat]⟩)
    [.heap 0, .tagged (3 : UInt32).toNat]

/-- The pair with count 2. -/
def sharedPair : LeanCodegen.Runtime.HeapObject :=
  pairObject.withReferences (pairObject.header.references.increment 1)

/-- The caller heap: the cell at 0, the pair with count 2 at 1, the string at 2. -/
def callerState : LeanCodegen.Runtime.State :=
  stringState.replaceObject 1 sharedPair

/--
**The caller boundary.** For every identifier set, some world and memory carry the
`HeapBoundary` of `callerState` at headroom 15, with no shape claims and no locals.
-/
theorem caller_boundary (ids : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) 15 allocation callerState
        memory := by
  obtain ⟨allocation, imageBoundary, -⟩ :=
    HeapBoundary.of_heapImage ids callerImage (argumentImage_wellFormed (some 7) 3).1 Memory.empty
      (headroom := 16) (by decide)
  obtain ⟨stringMemory, stringAllocation, stringCount, stringWritable⟩ :=
    ObjectAllocationMemory.exists_counted (callerImage.target Memory.empty).1 1
      (bytes := 32) (by decide)
  have stringBoundary :
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) 16 allocation.extend
        stringState stringMemory :=
    imageBoundary.allocate (noLocals_allocation _) stringObject
      (LeanCodegen.Runtime.HeapObject.initialString_valid "lean")
      (by intro _ _ _; simp [stringObject, LeanCodegen.Runtime.HeapObject.initialString])
      stringAllocation ⟨1, stringCount, show 0 < 1 ∧ (1 : Int32).toInt = 1 by decide⟩
      (show 1 + 16 < 2 ^ 31 by decide) stringWritable
  have lookup : stringState.heap 1 = some pairObject := rfl
  have step :
      LeanCodegen.Runtime.Increment (.heap 1) (1 : USize).toNat false false stringState
        callerState := by
    rw [USize.toNat_one]
    exact .heap lookup
  have small : (1 : USize) ≤ LeanCodegen.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, USize.toNat_one,
      LeanCodegen.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have room : (1 : USize).toNat ≤ 16 := by rw [USize.toNat_one]; decide
  obtain ⟨laterMemory, effect⟩ := stringBoundary.exists_incrementTarget step
  have later := stringBoundary.increment small room step effect
  rw [USize.toNat_one] at later
  exact ⟨allocation.extend, laterMemory, later⟩

/-! ## The inputs of `firstExport` -/

/-- The inputs of `firstExport` on `(o, n)` as arguments placed by a heap image: the image of
`(o, n)` (`argumentImage`) and the reference to the pair. -/
def firstExportArguments (o : Option UInt32) (n : UInt32) : ImageArguments where
  image := (argumentImage o n).1
  values := [(argumentImage o n).2]
  wellFormed := (argumentImage_wellFormed o n).1
  valuesWellFormed := by simpa using (argumentImage_wellFormed o n).2

/-- **The placement of the inputs of `firstExport`.** For every identifier set, every
`(o, n) : Option UInt32 × UInt32`, every initial memory and every headroom with
`1 + headroom < 2 ^ 31`, some world carries the `HeapBoundary` of the source state of the image of
`(o, n)` in the memory that places the image in the initial memory (the memory of the inputs of
`FirstExport.returns`), and relates the source argument, the reference to the pair, to its C value
(`HeapBoundary.of_imageArguments`). -/
theorem firstExport_placement (ids : ProjectionHeaderClight.Identifiers) (o : Option UInt32)
    (n : UInt32) (initialMemory : Memory.State) {headroom : Nat} (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          (argumentImage o n).1.source ((argumentImage o n).1.target initialMemory).1 ∧
        allocation.ArgumentsRelation [(argumentImage o n).2.source]
          [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2] :=
  HeapBoundary.of_imageArguments ids (firstExportArguments o n) initialMemory room

/-! ## The source run of the callee -/

/-- The entry of `firstExport` from `callerState`: `p` bound to the pair in a fresh frame. -/
def calleeEntry : LeanCodegen.Runtime.State :=
  (LeanCodegen.Source.Model.enter callerState).write (uniqFVarId 1) (.heap 1)

/-- After `let fst := p.0`: `fst` bound to the cell. -/
def fieldState : LeanCodegen.Runtime.State :=
  calleeEntry.write (uniqFVarId 2) (.heap 0)

/-- After `inc fst`: the cell has count 2. -/
def incrementedState : LeanCodegen.Runtime.State :=
  fieldState.replaceObject 0
    (cellObject.withReferences (cellObject.header.references.increment 1))

/-- After `dec p`: the pair has count 1. -/
def releasedState : LeanCodegen.Runtime.State :=
  incrementedState.replaceObject 1 (sharedPair.withReferences (.singleThreaded 1))

/--
The body of `firstExport` from `calleeEntry` returns the cell and ends in `releasedState`, for
every primitive set with the concrete reference effects: the projection reads the cell, the
checked increment raises its count to 2, and the decrement of `p`, whose count is 2, is nonfinal.
-/
theorem callerExecution (primitives : LeanCodegen.Runtime.Primitives) :
    Exec (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
      calleeEntry internalCode (.returned (.heap 0) releasedState) := by
  have parameterRead : calleeEntry.read (uniqFVarId 1) = some (.heap 1) := by
    simp [calleeEntry, LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read]
  have fieldRead : fieldState.read (uniqFVarId 2) = some (.heap 0) := by
    simp [fieldState, LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read]
  have pairRead : incrementedState.read (uniqFVarId 1) = some (.heap 1) := by
    simp [incrementedState, fieldState, calleeEntry, LeanCodegen.Runtime.State.replaceObject,
      LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read,
      LeanCodegen.uniqFVarId]
  have resultRead : releasedState.read (uniqFVarId 2) = some (.heap 0) := by
    simp [releasedState, incrementedState, fieldState, LeanCodegen.Runtime.State.replaceObject,
      LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read]
  have projection :
      LeanCodegen.Runtime.ObjectProjection 0 (.heap 1) calleeEntry calleeEntry (.heap 0) :=
    .constructor (show calleeEntry.heap 1 = some sharedPair from rfl) rfl rfl
  have increment :
      LeanCodegen.Runtime.Increment (.heap 0) 1 true false fieldState incrementedState :=
    .heap (show fieldState.heap 0 = some cellObject from rfl)
  have release :
      LeanCodegen.Runtime.SynchronousReleaseStep [.heap 1] incrementedState [] releasedState :=
    .nonfinal (show incrementedState.heap 1 = some sharedPair from rfl) rfl
  have decrement :
      LeanCodegen.Runtime.ReferenceDecrement (.heap 1) 1 false false none incrementedState
        releasedState :=
    .genericHeap rfl (.tail release (.refl [] _))
  exact
    .letStep (.objectProjection parameterRead projection)
      (.increment fieldRead increment (.decrement pairRead decrement (.return resultRead)))

/-! ## The call -/

/--
**A counted call on a mixed heap (claim level 1).** Some world and memory carry the
`HeapBoundary` of `callerState` at headroom 15, at the projection identifiers of the
generated-main inline header. From every caller frame, the call of the generated C function of
`firstExport` on the pointer to the pair in `clightModel checked (dispatcher checked)` steps back
to the caller's frame with the result in the temporary, in a world extending the caller's, where
the `HeapBoundary` holds at headroom 14 with the caller's locals and the callee's final heap
`releasedState`, the result is related to the cell, the string at address 2 is the caller's
source object, and its count word holds 1.
-/
theorem mixed_call (primitives : LeanCodegen.Runtime.Primitives) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none) 15 allocation callerState memory ∧
        ∀ (caller : Clight.Function)
          (callerLocals :
            ClightSemantics.LocalEnvironment
              (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
          (callerTemps :
            ClightSemantics.TempEnvironment
              (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
          (continuation :
            ClightSemantics.Continuation
              (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
          (temporary : Clight.Ident),
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps
                (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked))
                (Clight1FunctionEntry checked (LeanCodegen.EndToEnd.dispatcher checked))
                (.calling (.internal lowered.function) [.pointer (allocation.embedding 1) Offset.zero]
                  (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              allocation.Extends finalAllocation ∧
              HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
                (LocalBlock HeapImage.noLocals) (fun _ => none) 14 finalAllocation
                (LeanCodegen.Source.Model.leave callerState releasedState) finalMemory ∧
              finalAllocation.ValueRelation (.heap 0) resultValue ∧
              (LeanCodegen.Source.Model.leave callerState releasedState).heap 2 =
                callerState.heap 2 ∧
              ∃ rc : Int32,
                DecRef.CountAt finalMemory (finalAllocation.embedding 2) Offset.zero rc ∧
                  rc.toInt = 1 := by
  obtain ⟨allocation, memory, boundary⟩ :=
    caller_boundary Program.GeneratedMainInlineHeader.identifiers.projection
  refine ⟨allocation, memory, boundary, fun caller callerLocals callerTemps continuation temporary => ?_⟩
  have below : 1 < allocation.sourceNext := by
    rw [← boundary.relation.sourceNext_eq]
    decide
  have related :
      allocation.ArgumentsRelation [.heap 1] [.pointer (allocation.embedding 1) Offset.zero] :=
    .cons (EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩) .nil
  have casted :
      ArgumentsCasted checked (LeanCodegen.EndToEnd.dispatcher checked) memory
        ((firstExportCallee
            (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function.parameters.map Prod.snd)
        [.pointer (allocation.embedding 1) Offset.zero] := by
    show ArgumentsCasted checked (LeanCodegen.EndToEnd.dispatcher checked) memory
      (lowered.function.parameters.map Prod.snd) _
    rw [lowered_parameters]
    exact
      .cons
        (Scalar.cast_canonical (Memory.scalarContext checked.composites) (memory := memory)
          (show Scalar.CanonicalFor LeanCodegen.EndToEnd.objectType
              (.pointer (allocation.embedding 1) Offset.zero) from trivial))
        .nil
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
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, after, result, -⟩ :=
    lower_countedClightCallRun_heapBoundary (entryState := calleeEntry)
      (caller := caller) (callerLocals := callerLocals) (callerTemps := callerTemps)
      (continuation := continuation) (temporary := temporary) checked_input
      (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)) rfl
      (firstExport_countedRunReady
        (LeanCodegen.EndToEnd.dataRuntimeIncludes_dispatcher checked).refCount primitives 14)
      typed meets rfl (callerExecution primitives) boundary
      (fun _ held => by
        obtain ⟨_, _, lookup⟩ := held
        first | cases lookup | simp [HeapImage.noLocals] at lookup)
      related casted
  obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := after.counts 2 stringObject rfl
  have encoded : 0 < 1 ∧ rc.toInt = 1 := encodes
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, after, result, rfl, rc,
    count, encoded.2⟩

/-! ## A call site of the module -/

/-- The primitive set `primitives` without primitive calls. -/
def noCalls (primitives : LeanCodegen.Runtime.Primitives) : LeanCodegen.Runtime.Primitives :=
  { primitives with call := fun _ _ _ _ _ => False }

/-- `firstExport` as a counted callee of cost 1 at the floor `entryFloor`, for every primitive set
with the concrete reference effects (`firstExport_countedRunReady`). -/
noncomputable def firstExportCounted (primitives : LeanCodegen.Runtime.Primitives) :
    CountedCallee programCertificate checked (LeanCodegen.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects where
  callee := firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)
  baseContext_eq := rfl
  cost := 1
  floor := entryFloor
  ready :=
    firstExport_countedRunReady
      (LeanCodegen.EndToEnd.dataRuntimeIncludes_dispatcher checked).refCount primitives

/-- The module `[internalDeclaration]` over the primitives without primitive calls has
`firstExport` as a counted callee at every name. -/
theorem firstExport_countedCallees (primitives : LeanCodegen.Runtime.Primitives) :
    CountedCallees [internalDeclaration]
      (fun _ => some (firstExportCounted (noCalls primitives))) where
  input_eq := checked_input
  declaration_eq := by
    intro _ _ counted_eq d member _
    cases counted_eq
    exact List.mem_singleton.mp member
  primitive := fun _ _ _ _ _ call => (call : False).elim

/--
**A counted call at a call site of the module (claim level 1).** In the module
`[internalDeclaration]` over the primitives without primitive calls, the call of `firstExport` on
the pair from `callerState` is a closed call (`Source.closedCall_body`), and some world and memory
carry the `HeapBoundary` of `callerState` at headroom 15, from which every closed call of
`firstExport` on the pair from `callerState` steps on Clight from every caller frame back to it,
in a world extending the caller's, where the `HeapBoundary` holds at headroom 14 with the
caller's state after the call and the result is related (`CountedModule.heapBoundary_of_closedCall`
via `CountedCallees.countedModule`).
-/
theorem module_call (primitives : LeanCodegen.Runtime.Primitives) :
    Source.closedCall
        (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
        LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave internalDeclaration.name
        [.heap 1] callerState (LeanCodegen.Source.Model.leave callerState releasedState)
        (.heap 0) ∧
      ∃ (allocation : BlockAllocation) (memory : Memory.State),
        HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
            (LocalBlock HeapImage.noLocals) (fun _ => none) 15 allocation callerState memory ∧
          ∀ (finalState : LeanCodegen.Runtime.State) (result : LeanCodegen.Runtime.Value),
            Source.closedCall
                (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
                [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
                LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave
                internalDeclaration.name [.heap 1] callerState finalState result →
            ∀ (caller : Clight.Function)
              (callerLocals :
                ClightSemantics.LocalEnvironment
                  (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
              (callerTemps :
                ClightSemantics.TempEnvironment
                  (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
              (continuation :
                ClightSemantics.Continuation
                  (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
              (temporary : Clight.Ident),
              ∃ resultValue finalMemory finalAllocation traces,
                ClightSemantics.Steps
                    (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked))
                    (Clight1FunctionEntry checked (LeanCodegen.EndToEnd.dispatcher checked))
                    (.calling (.internal lowered.function)
                      [.pointer (allocation.embedding 1) Offset.zero]
                      (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                    traces
                    (.executing caller .skip continuation callerLocals
                      (callerTemps.set temporary resultValue) finalMemory) ∧
                  allocation.Extends finalAllocation ∧
                  HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
                    (LocalBlock HeapImage.noLocals) (fun _ => none) 14 finalAllocation finalState
                    finalMemory ∧
                  finalAllocation.ValueRelation result resultValue := by
  refine ⟨Source.closedCall_body (List.mem_singleton_self _) rfl rfl
    (Source.exec_mono (fun _ _ _ _ _ call => (call : False).elim)
      (callerExecution (noCalls primitives))), ?_⟩
  obtain ⟨allocation, memory, boundary⟩ :=
    caller_boundary Program.GeneratedMainInlineHeader.identifiers.projection
  refine ⟨allocation, memory, boundary,
    fun finalState result call caller callerLocals callerTemps continuation temporary => ?_⟩
  have below : 1 < allocation.sourceNext := by
    rw [← boundary.relation.sourceNext_eq]
    decide
  have related :
      allocation.ArgumentsRelation [.heap 1] [.pointer (allocation.embedding 1) Offset.zero] :=
    .cons (EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩) .nil
  have casted :
      ArgumentsCasted checked (LeanCodegen.EndToEnd.dispatcher checked) memory
        ((firstExportCallee
            (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function.parameters.map Prod.snd)
        [.pointer (allocation.embedding 1) Offset.zero] := by
    show ArgumentsCasted checked (LeanCodegen.EndToEnd.dispatcher checked) memory
      (lowered.function.parameters.map Prod.snd) _
    rw [lowered_parameters]
    exact
      .cons
        (Scalar.cast_canonical (Memory.scalarContext checked.composites) (memory := memory)
          (show Scalar.CanonicalFor LeanCodegen.EndToEnd.objectType
              (.pointer (allocation.embedding 1) Offset.zero) from trivial))
        .nil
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
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, after, resultRelated,
      -⟩ :=
    (firstExport_countedCallees primitives).countedModule.heapBoundary_of_closedCall
      (signature := (firstExportCounted (noCalls primitives)).toSignature) (headroom := 14)
      (caller := caller) (callerLocals := callerLocals) (callerTemps := callerTemps)
      (continuation := continuation) (temporary := temporary) rfl call typed meets boundary
      (fun _ held => by
        obtain ⟨_, _, lookup⟩ := held
        first | cases lookup | simp [HeapImage.noLocals] at lookup)
      related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, after, resultRelated⟩

end LeanCodegenTest.Heap.Run
