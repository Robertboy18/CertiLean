/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Counted
import LeanCodegen.Simulation.Entry.Ordinary
import LeanCodegen.EndToEnd.KeepOpt.Certificate
import LeanCodegen.EndToEnd.ObjectArgument
import LeanCodegen.EndToEnd.SingleParameter

/-!
# End to end: `keepOpt` on `Option UInt32`

`keepOpt : @& Option UInt32 → Option UInt32` returns its borrowed argument.
Lean 4.35 compiles it to the impure LCNF body `inc p.1; return p.1`, a
checked, nonpersistent increment of the borrowed `tobj` parameter followed by
its return, and Lean's C emitter turns the one-declaration call
`emitCForDecls Source #[keepOpt]` into the C file `output`, whose function
body is `lean_inc(v_p_1_); return v_p_1_;` (`EndToEnd.KeepOpt.Source` checks
both against the real compiler and emitter while it is built).
`EndToEnd.KeepOpt.Certificate` lowers that file, with the source-stage
`lean.h` slice `header`, to the CompCert program `checked`.

`execution` is the closed theorem: for every base runtime interface `base`,
every primitive set, every `o : Option UInt32` and initial memory, and every
source execution of the body from the entry state binding the parameter to
the source representation `(objectSource o).2` of `o`, the Clight function
that `checked` defines for `keepOpt`, called on the C representation
`(objectArgument initialMemory o).2` from the memory
`(objectArgument initialMemory o).1` in the concrete model with the runtime
`RefCountRuntimeLayer.extend base`, runs to a state related to the same
source result by `ResultRelation`, rooted at a world in which
the C argument represents the source argument. `returns` reads off the
concrete conclusion: the call returns its argument
`(objectArgument initialMemory o).2`, the C representation of `keepOpt o`.
`returns_count` adds the final count on `some n`: the `m_rc` field of the
returned block holds 2 in the final memory.

The proof composes the step lemmas
`LocatedEntryRelation.countedIncRecursive` (at no reserved block,
`FactLocatedRecursive.of_countedLocatedRecursiveWith`) and
`LocatedRecursiveWith.returnLocal` and closes the root
with `LocatedRoot.body_of_factRecursive` at `CountsAbove fun _ => 0`. The entry
premise `CountsReady 1` of the increment holds at the function entry
(`entryCounts`): for `none` the source heap is empty, and for `some n` the
only object is a constructor with count 1, which has room for one increment,
and byte 0 of the fresh block of `lean_alloc_ctor` is writable and kept by
`function_entry1`.

Kept while `lake exe certify` proves `keepOpt` only at claim level (1)
(`keepOpt.codegen.refines`, fragment `counted`): this module is the sole
evidence for the reference count of the returned object in the final memory.
-/

namespace LeanCodegen.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The parameter of the internalized declaration, with binder name `p.1`. -/
abbrev internalParameter : Param .impure := parameter (.num `p 1)

codegen_certificate value_eq

codegen_certificate declaration_mem

abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime)
    internalDeclaration

def parameterName : String := "v_p_1_"

def parameterBinding : ToClight.LocalBinding where
  sourceName := parameterName
  identifier := LP64ClightContext.sourceIdentifier parameterName
  type := objectType
  kind := .variable

def parameterLowering :
    List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

abbrev startState : ToClight.State := parameterLowering.2

codegen_certificate startState_locals

def body : Surface.Statement :=
  okValue (Direct.emitCode directContext code) (by decide +kernel)

def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [body]).run startState)
    (by decide +kernel)

def placement
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement directContext code clightContext lowered
      continuation where
  definition := definition
  stringTable := {}
  parameters := parameterLowering.1
  parameterState := startState
  bodyInitialLoweringState := startState
  bodyFinalLoweringState := bodyLowering.2
  surfaceOuterBefore := []
  body := body
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := bodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := lowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

theorem lowered_parameters :
    lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier parameterName, objectType)] := by
  kernel_rfl

codegen_certificate lowered_variables

theorem directContext_local :
    directContext.local internalParameter.fvarId =
      .ok (.local parameterName (.pointer .leanObject)) := by
  kernel_rfl

theorem directContext_localType :
    directContext.localType internalParameter.fvarId = some tobj := by
  kernel_rfl

theorem directContext_target :
    directContext.target = Surface.TargetModel.lp64 := by
  kernel_rfl

codegen_certificate emitJoinPoints_eq

/-! ## The entry state -/

def entryState (o : Option UInt32) : LeanCodegen.Runtime.State :=
  (objectSource o).1.write internalParameter.fvarId (objectSource o).2

theorem entryState_read {o : Option UInt32} {fvarId : FVarId}
    {value : LeanCodegen.Runtime.Value}
    (read : (entryState o).read fvarId = some value) :
    fvarId = internalParameter.fvarId ∧ value = (objectSource o).2 := by
  simp only [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read] at read
  split at read
  · next sameName =>
      refine ⟨?_, (Option.some.inj read).symm⟩
      cases fvarId
      exact congrArg FVarId.mk sameName
  · rw [objectSource_locals] at read
    cases read

theorem entryState_read_parameter (o : Option UInt32) :
    (entryState o).read internalParameter.fvarId = some (objectSource o).2 := by
  simp [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read]

theorem entryState_heap (o : Option UInt32) :
    (entryState o).heap = (objectSource o).1.heap := rfl

theorem entryState_next (o : Option UInt32) :
    (entryState o).next = (objectSource o).1.next := rfl

/-- The only object of the entry state on `some n` is the `Option.some` cell at address 0. -/
theorem entryState_lookup (n : UInt32) :
    (entryState (some n)).heap 0 =
      some
        (LeanCodegen.Runtime.HeapObject.initialConstructor someInfo
          [.tagged n.toNat]) := by
  simp [entryState_heap, objectSource,
    LeanCodegen.Runtime.State.allocateConstructor,
    LeanCodegen.Runtime.State.allocate, LeanCodegen.Runtime.State.empty]

theorem entryState_typed (o : Option UInt32) :
    SourceStateTyped directContext (entryState o) := by
  intro localId sourceValue read
  obtain ⟨rfl, rfl⟩ := entryState_read read
  exact ⟨tobj, directContext_localType, objectSource_typed o⟩

theorem objectType_casted
    {runtime : Concrete.Runtime.Interface} (o : Option UInt32)
    (initialMemory : Memory.State) :
    ClightSemantics.CastedValue (clightModel checked runtime) objectType
      (objectArgument initialMemory o).2 := by
  cases o <;> intro memory <;> rfl

/--
The increment premise `CountsReady 1` holds at the function entry on `o`: in
every world in which the C argument represents the source argument and the
entry state is related to the entry memory, and at every memory that
preserves the blocks of the argument memory, the source heap is empty
(`none`) or its only object, at address 0, is a constructor whose count 1 has
room for one increment and whose block is writable at byte 0 (`some n`); its
count word comes from the relation (`CountsReady.of_constructors`).
-/
theorem entryCounts (o : Option UInt32)
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {initialMemory entryMemory : Memory.State}
    {allocation : BlockAllocation}
    (relation : AllocationStateRelation ids reserved allocation (entryState o) entryMemory)
    (preservation :
      (objectArgument initialMemory o).1.PreservesExistingBlocks entryMemory)
    (represented :
      allocation.ValueRelation (objectSource o).2
        (objectArgument initialMemory o).2) :
    CountsReady 1 allocation (entryState o) entryMemory := by
  refine CountsReady.of_constructors relation fun address object lookup => ?_
  cases o with
  | none => cases lookup
  | some n =>
      have address_eq : address = 0 := by
        refine Classical.byContradiction fun different => ?_
        simp [entryState_heap, objectSource,
          LeanCodegen.Runtime.State.allocateConstructor,
          LeanCodegen.Runtime.State.allocate,
          LeanCodegen.Runtime.State.empty, LeanCodegen.Runtime.Heap.insert,
          LeanCodegen.Runtime.Heap.empty, different] at lookup
      subst address_eq
      rw [entryState_lookup] at lookup
      injection lookup with object_eq
      subst object_eq
      have target_eq :=
        (EmbeddedValueRelation.heap_iff.mp
          (show
            EmbeddedValueRelation allocation.embedding (.heap 0)
              (.pointer initialMemory.nextBlock Offset.zero) from
            represented)).2
      injection target_eq with block_eq
      obtain ⟨allocatedMemory, transition, store⟩ :=
        exists_objectArgument_allocation initialMemory n
      have valid :
          (objectArgument initialMemory (some n)).1.validBlock
            initialMemory.nextBlock := by
        unfold Memory.State.validBlock
        rw [Memory.State.nextBlock_store store]
        exact transition.validBlock
      refine ⟨⟨_, _, _, rfl⟩, by show 1 + 1 < 2 ^ 31; decide, ?_⟩
      · rw [← block_eq, ← (preservation.agrees _ valid).validAccess,
          Memory.State.validAccess_store store,
          transition.validAccess_nextBlock]
        exact
          Memory.State.allocate_validAccess initialMemory (-8) _ .int32 0
            .writable (by decide) (by rw [optionSome_blockBytes]; decide)
            (by decide)

/-! ## The root -/

theorem codeReady :
    CodeReady (.ofConstructorTags fun _ => [0, 1]) RuntimeLimits.lean64
      (Scope.empty.addParams [internalParameter]) code :=
  .increment (Or.inl rfl) (.return (Or.inl rfl))

codegen_certificate parameterLookup

codegen_certificate parameterTypeTranslation (type := .pointer .leanObject)

/-- The checked binding of the parameter at `_start`. -/
def parameterOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState internalParameter.fvarId where
  sourceName := parameterName
  sourceSurfaceType := .pointer .leanObject
  binding := parameterBinding
  localEmission := directContext_local
  bindingLookup := parameterLookup
  typeTranslation := parameterTypeTranslation
  variableKind := rfl

/-- The source parameter is read from its generated local at entry. -/
def parameterReads
    {runtime : Concrete.Runtime.Interface}
    (o : Option UInt32)
    (initialMemory : Memory.State)
    {allocation : BlockAllocation}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State}
    (represented :
      allocation.ValueRelation (objectSource o).2
        (objectArgument initialMemory o).2)
    (block : Block)
    (lookup :
      entryLocals parameterBinding.identifier =
        some (block, parameterBinding.type))
    (stored :
      Memory.dereference objectType entryMemory block Offset.zero .full
        (objectArgument initialMemory o).2) :
    ScopedCapturedReadBoundary checked runtime directContext
      (Scope.empty.addParams [internalParameter]) startState entryLocals
      entryTemps allocation entryMemory (entryState o) where
  capture {fvarId} {sourceValue} _ sourceRead := by
    obtain ⟨rfl, rfl⟩ := entryState_read sourceRead
    exact {
      sourceName := parameterName
      sourceSurfaceType := .pointer .leanObject
      sourceBinding := parameterBinding
      readBlock := block
      targetValue := (objectArgument initialMemory o).2
      argumentEmission := directContext_local
      sourceBindingLookup := parameterLookup
      sourceTypeTranslation := parameterTypeTranslation
      sourceKind := rfl
      sourceLocalLookup := lookup
      valueRelated := represented
      targetObjectCasted := fun _ => objectType_casted o initialMemory
      evaluation := .lvalue (.local lookup) stored }

/--
The root runtime invariant of `keepOpt` at its function entry on `o`, in a
world in which the increment premise `CountsReady` holds and the C argument
represents the source argument.
-/
theorem rootInvariant
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [(objectArgument initialMemory o).2]
        (objectArgument initialMemory o).1 entryLocals entryTemps
        entryMemory) :
    ∃ allocation,
      AllocationRootRuntimeInvariant checked runtime projectionIds
          directContext lowered.function startState entryLocals entryTemps
          allocation entryMemory JoinEnv.empty (entryState o) code ∧
        CountsReady 1 allocation (entryState o) entryMemory ∧
        allocation.ValueRelation (objectSource o).2
          (objectArgument initialMemory o).2 := by
  obtain ⟨allocation, state, represented⟩ :=
    GeneratedFunctionStateRelation.ofSingleObject projectionIds o
      (source := entryState o) (entryState_heap o) (entryState_next o) entry
  obtain ⟨block, lookup, stored⟩ :=
    FunctionEntry1.singleParameter_readback lowered_parameters rfl
      (objectArgument_canonical initialMemory o) entry
  refine ⟨allocation, ?_,
    entryCounts o state.runtime (functionEntry1_frame entry).1 represented, represented⟩
  exact
    AllocationRootRuntimeInvariant.ofFunctionEntry [internalParameter]
      state (.ofConstructorTags fun _ => [0, 1])
      (Readiness.ContextCoversGlobals.ofConstructorTags directContext _) codeReady
      (.cons parameterOrigin .nil)
      (parameterReads o initialMemory represented block lookup stored)
      { loweringIdentifiers := sourceIdentifiersAgree_of_check (by decide +kernel)
        localNamesInjective :=
          localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
            (by decide +kernel)
        localBlocksInjective :=
          Laws.functionEntryLocalBlocksInjective checked runtime entry
        functionAllocation :=
          ⟨allocator checked runtime, [(objectArgument initialMemory o).2],
            (objectArgument initialMemory o).1, entryTemps, entryMemory,
            entry⟩ }

codegen_certificate requireFunction_eq

/-- The body of `keepOpt` contains no self call. -/
theorem selfCallsReady :
    Readiness.CodeSelfCallsReady internalDeclaration.name
      internalDeclaration.params.toList code :=
  .increment .return

/-- The body of `keepOpt` contains no partial application, for every model. -/
def programPartialApplicationsReady
    (model : ClightSemantics.Model) :
    PartialApplicationReadiness.CodeReady model directContext
      LP64ClightContext.context code :=
  .increment .return

/-- Local partial-application readiness of the body of `keepOpt`. -/
def partialApplicationsReady :
    PartialApplicationLocalReadiness.CodeReady directContext
      LP64ClightContext.context lowered.function code :=
  .increment .return

/--
The exact located root of `keepOpt`'s generated body on `o`, in a world in
which the increment premise `CountsReady` holds and the C argument
represents the source argument.
-/
theorem locatedRoot
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    (o : Option UInt32)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [(objectArgument initialMemory o).2]
        (objectArgument initialMemory o).1 entryLocals entryTemps
        entryMemory) :
    ∃ allocation,
      Nonempty
          (LocatedRoot checked runtime projectionIds
            directContext lowered continuation entryLocals entryTemps allocation
            entryMemory JoinEnv.empty (entryState o) code
            (placement runtime continuation)) ∧
        CountsReady 1 allocation (entryState o) entryMemory ∧
        allocation.ValueRelation (objectSource o).2
          (objectArgument initialMemory o).2 := by
  obtain ⟨allocation, invariant, counts, represented⟩ :=
    rootInvariant projectionIds o entry
  let environment :
      RootEnvironment checked runtime projectionIds
        directContext lowered continuation entryLocals entryTemps allocation
        JoinEnv.empty (entryState o) code (placement runtime continuation)
        (fun memory => memory = entryMemory) :=
    { entryInvariant := fun _ atEntry => by
        subst atEntry
        exact invariant }
  exact ⟨allocation,
    environment.toLocatedEntry
      (outerMemory := entryMemory) rfl
      (baseContext := resolved.context KeepOpt.runtime)
      (declaration := internalDeclaration)
      rfl requireFunction_eq (by decide) value_eq definition_eq
      (functionSectionCertificate.functionParametersCNamesReady
        declaration_mem)
      (functionSectionCertificate.boxedEntryParametersReady declaration_mem)
      (functionSectionCertificate.codeGeneratedLabelsUnique declaration_mem
        value_eq)
      LP64ClightContext.sourceIdentifiersInjective
      (functionSectionCertificate.codeCNamesReady declaration_mem value_eq)
      (functionSectionCertificate.codeJoinResolutionReady declaration_mem
        value_eq)
      (functionSectionCertificate.codeJumpTypesReady declaration_mem
        value_eq)
      selfCallsReady
      ⟨programPartialApplicationsReady _⟩
      (functionSectionCertificate.codeObjectRepresentationsReady
        declaration_mem value_eq)
      (functionSectionCertificate.codeScalarBoxingReady declaration_mem
        value_eq)
      (functionSectionCertificate.codeReturnTypesReady declaration_mem
        value_eq)
      (PartialApplicationLocalReadiness.Environment.empty
        ⟨partialApplicationsReady⟩),
    counts, represented⟩

/--
The emitted function of `keepOpt`, with the emission and placement data from
which its separation from runtime helper names is derived.
-/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := code
  lowered := lowered
  continuation := continuation
  placement := placement runtime continuation
  function_eq := rfl
  baseContext := resolved.context KeepOpt.runtime
  declaration := internalDeclaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/-! ## The closed theorem -/

/--
For every source execution of `keepOpt`'s body from the entry state on `o`,
there is a root world, in which the C argument represents the source
argument, at which the generated function has an exact body certificate at
its entry locals and memory, under the runtime
`RefCountRuntimeLayer.extend base`.
-/
theorem bodyCertificate
    {base : Concrete.Runtime.Interface}
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (o : Option UInt32)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment
        (clightModel checked (RefCountRuntimeLayer.extend base))}
    {entryTemps :
      ClightSemantics.TempEnvironment
        (clightModel checked (RefCountRuntimeLayer.extend base))}
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel checked (RefCountRuntimeLayer.extend base))
        (allocator checked (RefCountRuntimeLayer.extend base))
        lowered.function [(objectArgument initialMemory o).2]
        (objectArgument initialMemory o).1 entryLocals entryTemps
        entryMemory)
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ rootAllocation,
      rootAllocation.ValueRelation (objectSource o).2
          (objectArgument initialMemory o).2 ∧
        Nonempty
          (BodyCertificate
            (ResultRelation checked
              (RefCountRuntimeLayer.extend base) primitives projectionIds
              continuation.callContinuation entryLocals rootAllocation)
            directContext LP64ClightContext.context
            (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
            lowered continuation entryLocals entryTemps entryMemory
            JoinEnv.empty (entryState o) code sourceResult
            (placement (RefCountRuntimeLayer.extend base) continuation)) := by
  obtain ⟨allocation, ⟨root⟩, counts, represented⟩ :=
    locatedRoot projectionIds continuation o entry
  obtain ⟨header⟩ := ownershipHeader
  exact ⟨allocation, represented,
    root.body_of_factRecursive emitJoinPoints_eq
      (FactLocatedRecursive.of_countedLocatedRecursiveWith
        (LocatedEntryRelation.countedIncRecursive (certified := programCertificate)
          (RefCountRuntimeLayer.includes_extend base) checked_input header
          directContext_target (functionNames _ continuation)
          (count := 1) (fact := CountsAbove fun _ => 0) (nextFact := CountsAbove fun _ => 0)
          (by decide) (fun above _ step room => CountsAbove.increment above step room)
          (FactLocatedRecursive.countedLocatedRecursiveWith
            (CountedLocatedRecursive.of_locatedRecursive 0 (fun _ => 0)
              (LocatedRecursiveWith.returnLocal (frame := none) (invariant := none)
                (fvarId := internalParameter.fvarId) trivial))
            _ _)))
      counts (CountsAbove.zero _) (entryState_typed o) (BlockAllocation.Extends.refl _)
      sourceExecution⟩

/--
**The generated C function of `keepOpt` refines its impure LCNF body.**

`lowered.function` is the Clight function that the complete program
`checked`, assembled from the C file Lean emits for `keepOpt`, defines at
`identifier` (`function_mem`). For every base runtime interface `base`, every
primitive set, every `o : Option UInt32`, initial memory and continuation,
and every source execution of the body from the entry state binding the
parameter to the source representation `(objectSource o).2` of `o`, the call
of that function on the C representation `(objectArgument initialMemory o).2`
of `o`, from the memory `(objectArgument initialMemory o).1` (for `some n`, a
fresh 16-byte block with reference count 1, header word `0x01010010` and
field `lean_box(n)`), in the concrete Clight model
`clightModel checked (RefCountRuntimeLayer.extend base)` takes Clight steps
to a state related to the same source result by
`ResultRelation`: the returned C value represents the returned
source value, and the final memory is related to the final source state. The
root world of the relation is one in which the C argument represents the
source argument. The theorem holds for every choice of the projection-helper
identifiers.
-/
theorem execution
    (base : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (RefCountRuntimeLayer.extend base))
          (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory o).2] continuation
            (objectArgument initialMemory o).1)
          traces targetState ∧
        ResultRelation checked
          (RefCountRuntimeLayer.extend base) primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState ∧
        rootAllocation.ValueRelation (objectSource o).2
          (objectArgument initialMemory o).2 := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty checked (RefCountRuntimeLayer.extend base)
      lowered.function [(objectArgument initialMemory o).2]
      (objectArgument initialMemory o).1
      (by
        rw [lowered_parameters, lowered_variables]
        simp)
      (by
        rw [lowered_parameters]
        intro parameter member
        simp only [List.mem_singleton] at member
        subst member
        exact .pointer _ _)
      (by rw [lowered_parameters]; rfl)
  obtain ⟨rootAllocation, represented, ⟨certificate⟩⟩ :=
    bodyCertificate primitives projectionIds continuation o entry
      sourceExecution
  obtain ⟨traces, steps⟩ := certificate.internalExecution rfl entry
  exact
    ⟨entryLocals, rootAllocation, traces, _, steps, certificate.resultRelated,
      represented⟩

/--
The body of `keepOpt` on `o` increments the argument and returns it, for
every primitive set: the checked increment of the boxed `none` leaves the
state unchanged, and the increment of the `some n` cell updates its count.
-/
theorem exists_sourceExecution
    (primitives : LeanCodegen.Runtime.Primitives) (o : Option UInt32) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState o) code (.returned (objectSource o).2 finalState) := by
  cases o with
  | none =>
      exact ⟨_,
        .increment (entryState_read_parameter none)
          (LeanCodegen.Runtime.Increment.taggedChecked 0 1 _)
          (.return (entryState_read_parameter none))⟩
  | some n =>
      exact ⟨_,
        .increment (entryState_read_parameter (some n))
          (LeanCodegen.Runtime.Increment.heap (entryState_lookup n))
          (.return (entryState_read_parameter (some n)))⟩

/--
The call of `keepOpt`'s generated C function on the C representation
`(objectArgument initialMemory o).2` of any `o : Option UInt32`, from the
memory `(objectArgument initialMemory o).1` (for `some n`, a fresh 16-byte
block with reference count 1, header word `0x01010010` and field
`lean_box(n)`) and any continuation of the concrete Clight model with the
runtime `RefCountRuntimeLayer.extend base`, returns
`(objectArgument initialMemory o).2`, the C representation of `keepOpt o`.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns
    (base : Concrete.Runtime.Interface)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel checked (RefCountRuntimeLayer.extend base))
        (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
        (.calling (.internal lowered.function)
          [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces
        (.returning (objectArgument initialMemory (keepOpt o)).2
          continuation.callContinuation finalMemory) := by
  let primitives : LeanCodegen.Runtime.Primitives := {
    byteOrder := .little
    literal := LeanCodegen.Runtime.LiteralEvaluation RuntimeLimits.lean64
    call _ _ _ _ _ := False
    partialApply _ _ _ _ _ := False
    applyClosure _ _ _ _ _ := False
    reset _ _ _ _ _ := False
    reuse _ _ _ _ _ _ _ := False
    box _ _ _ _ _ := False
    unbox _ _ _ _ _ := False
    decrement _ _ _ _ _ _ _ := False
    delete _ _ _ := False }
  let projectionIds : ProjectionHeaderClight.Identifiers :=
    ⟨.one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one,
      .one, .one, .one, .one, .one, .one, .one, .one, .one, .one⟩
  obtain ⟨finalState, sourceExecution⟩ := exists_sourceExecution primitives o
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related,
    represented⟩ :=
    execution base primitives projectionIds o initialMemory continuation
      sourceExecution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, extension, _, valueRelated⟩ := related
      have value_eq :=
        EmbeddedValueRelation.target_unique
          (represented.transport extension) valueRelated
      subst value_eq
      exact ⟨traces, finalMemory, steps⟩
  | _ => cases related

/--
The final count of `keepOpt` on `some n`: the call of the generated C
function on the C representation of `some n`, from the memory
`(objectArgument initialMemory (some n)).1`, returns that representation, a
pointer to the fresh block `initialMemory.nextBlock`, and in the final memory
the 32-bit `m_rc` field at byte 0 of that block holds 2: the count 1 that
`lean_alloc_ctor` stored, incremented once by the body.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns_count
    (base : Concrete.Runtime.Interface)
    (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
          (clightModel checked (RefCountRuntimeLayer.extend base))
          (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory (some n)).2] continuation
            (objectArgument initialMemory (some n)).1)
          traces
          (.returning (objectArgument initialMemory (some n)).2
            continuation.callContinuation finalMemory) ∧
        finalMemory.load .int32 initialMemory.nextBlock 0 =
          some (.int (2 : Int32).toUInt32) := by
  let primitives : LeanCodegen.Runtime.Primitives := {
    byteOrder := .little
    literal := LeanCodegen.Runtime.LiteralEvaluation RuntimeLimits.lean64
    call _ _ _ _ _ := False
    partialApply _ _ _ _ _ := False
    applyClosure _ _ _ _ _ := False
    reset _ _ _ _ _ := False
    reuse _ _ _ _ _ _ _ := False
    box _ _ _ _ _ := False
    unbox _ _ _ _ _ := False
    decrement _ _ _ _ _ _ _ := False
    delete _ _ _ := False }
  let projectionIds : ProjectionHeaderClight.Identifiers :=
    ⟨.one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one,
      .one, .one, .one, .one, .one, .one, .one, .one, .one, .one⟩
  let cell :=
    LeanCodegen.Runtime.HeapObject.initialConstructor someInfo
      [.tagged n.toNat]
  have sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState (some n)) code
        (.returned (objectSource (some n)).2
          ((entryState (some n)).replaceObject 0
            (cell.withReferences
              (cell.header.references.increment 1)))) :=
    .increment (entryState_read_parameter (some n))
      (LeanCodegen.Runtime.Increment.heap (entryState_lookup n))
      (.return (entryState_read_parameter (some n)))
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related,
    represented⟩ :=
    execution base primitives projectionIds (some n) initialMemory
      continuation sourceExecution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, extension, state, valueRelated⟩ := related
      have value_eq :=
        EmbeddedValueRelation.target_unique
          (represented.transport extension) valueRelated
      subst value_eq
      refine ⟨traces, finalMemory, steps, ?_⟩
      have target_eq :=
        (EmbeddedValueRelation.heap_iff.mp
          (show
            EmbeddedValueRelation finalAllocation.embedding (.heap 0)
              (.pointer initialMemory.nextBlock Offset.zero) from
            valueRelated)).2
      injection target_eq with block_eq
      obtain ⟨rc, read, encodes⟩ :=
        (state.constructors 0 _ _ _ _
          (LeanCodegen.Runtime.Heap.insert_self (entryState (some n)).heap 0
            (cell.withReferences (cell.header.references.increment 1)))
          rfl).headerRead.rcRead
      have value : rc.toInt = 2 := encodes.2
      have rc_eq : rc = 2 := by
        apply Int32.toInt_inj.mp
        rw [value]
        decide
      subst rc_eq
      first
        | rw [block_eq]
        | rw [← block_eq]
      exact read
  | _ => cases related

end LeanCodegen.EndToEnd.KeepOpt
