/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FirstExport.Entry
import LeanCodegen.Simulation.Entry.Ordinary
import LeanCodegen.Runtime.RefCount.KeptRelease
import LeanCodegen.EndToEnd.SingleParameter

/-!
# The closed theorem of `firstExport`

The entry facts, the root and the closed refinement theorem of `firstExport`, whose generated
body is `let fst := p.0; inc fst; dec p; return fst` on the pair argument `argumentImage o n`.

* `parameterReads`: after `function_entry1`, the block of `v_p_1_` holds the C argument
  (`FunctionEntry1.singleParameter_readback`), from which the source parameter `p` is read.
* `rootInvariant` and `locatedRoot`: the root runtime invariant and the exact located root of
  the generated body at the entry on the image of `(o, n)`, in a world in which `CountsReady 1`
  holds and the C values of the argument and of its first field represent their source values.
* `bodyCertificate`: `bodyRecursive` at the fact `CountsAbove (fun _ => 0) ∧ PairObject p
  (objectImage o).2.source 1` (`entryState_pairObject`), attached to the root by
  `LocatedRoot.body_of_factRecursive`.
* `execution`: for every base runtime `base`, primitive set, `(o, n)`, initial memory and
  continuation, and every source execution of the body under the concrete reference effects
  from `entryState o n`, the call of the generated function on the C argument of the image, in
  `clightModel checked (RefCountRuntimeLayer.extend base)`, takes Clight steps to a state
  related to the source result by `ResultRelation`, in a root world in which the
  C values of the argument and of its first field represent their source values; its
  statement at `dispatcher checked` is an example in `LeanCodegenTest.EndToEnd.DispatcherForms`.
* `exists_sourceExecution`: for every primitive set, the body returns the first field
  `(objectImage o).2.source` from `entryState o n` under the concrete reference effects; the
  final `dec p` frees the pair (`PairCell.exists_release`).
* `returns`: the call of the generated function on the C argument of the image returns the C
  value `(objectImage (firstExport (o, n))).2.target` of the result in the image, with the
  continuation `continuation.callContinuation`; its statement at `dispatcher checked` is an
  example in `LeanCodegenTest.EndToEnd.DispatcherForms`.

Kept while `lake exe certify` does not certify `firstExport` (the body validator
leaves the hole `let fst.2 := proj[0] p.1`): this module is the sole evidence
for a projection followed by `dec` of an owned argument.
-/

namespace LeanCodegen.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The C argument of the image of `(o, n)` is a pointer at offset 0. -/
theorem argumentImage_target_pointer (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State) :
    ∃ block, (argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2 =
      .pointer block Offset.zero := by
  have length_eq := HeapImage.length_target (argumentImage o n).1 initialMemory
  have below : (objectImage o).1.length < ((argumentImage o n).1.target initialMemory).2.length := by
    rw [length_eq]; simp [argumentImage]
  obtain ⟨block, pointer_eq, -, -⟩ :=
    HeapImage.writable_target (argumentImage o n).1 initialMemory _ (List.getElem_mem below)
  exact ⟨block, by
    show (((argumentImage o n).1.target initialMemory).2[(objectImage o).1.length]?).getD
      .undefined = _
    rw [List.getElem?_eq_getElem below, Option.getD_some, pointer_eq]⟩

/-- The C parameter list of `firstExport` is the `lean_object *` local `v_p_1_`. -/
theorem lowered_parameters :
    lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_p_1_", objectType)] := by
  kernel_rfl

/-- The emitter context gives `p` the `lean_object *` local `v_p_1_`. -/
theorem directContext_local :
    directContext.local (uniqFVarId 1) = .ok (.local "v_p_1_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The lowering state after the parameters holds the one binding of `v_p_1_`. -/
theorem parameterLowering_locals :
    parameterLowering.2.locals =
      [{ sourceName := "v_p_1_", identifier := LP64ClightContext.sourceIdentifier "v_p_1_",
         type := objectType, kind := .variable }] := by
  kernel_rfl

/-- `lean_object *` lowers to `objectType`. -/
theorem parameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context (.pointer .leanObject) = .ok objectType := by
  kernel_rfl

/-- The checked binding of the parameter `p` after the parameter lowering. -/
def parameterOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      parameterLowering.2 (uniqFVarId 1) where
  sourceName := "v_p_1_"
  sourceSurfaceType := .pointer .leanObject
  binding :=
    { sourceName := "v_p_1_", identifier := LP64ClightContext.sourceIdentifier "v_p_1_",
      type := objectType, kind := .variable }
  localEmission := directContext_local
  bindingLookup := by rw [parameterLowering_locals]; simp [ToClight.findLocal?]
  typeTranslation := parameterTypeTranslation
  variableKind := rfl

/-- The source parameter `p` is read from its generated local `v_p_1_` at entry. -/
def parameterReads
    {runtime : Concrete.Runtime.Interface}
    (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State)
    {allocation : BlockAllocation}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State}
    (represented :
      allocation.ValueRelation (argumentImage o n).2.source
        ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2))
    (block : Block)
    (lookup :
      entryLocals (LP64ClightContext.sourceIdentifier "v_p_1_") = some (block, objectType))
    (stored :
      Memory.dereference objectType entryMemory block Offset.zero .full
        ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2)) :
    ScopedCapturedReadBoundary checked runtime directContext
      (Scope.empty.addParams [parameter 1 (.num `p 1) obj]) parameterLowering.2 entryLocals
      entryTemps allocation entryMemory (entryState o n) where
  capture {fvarId} {sourceValue} _ sourceRead := by
    obtain ⟨rfl, rfl⟩ := entryState_read sourceRead
    exact {
      sourceName := "v_p_1_"
      sourceSurfaceType := .pointer .leanObject
      sourceBinding := parameterOrigin.binding
      readBlock := block
      targetValue :=
        (argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2
      argumentEmission := directContext_local
      sourceBindingLookup := parameterOrigin.bindingLookup
      sourceTypeTranslation := parameterTypeTranslation
      sourceKind := rfl
      sourceLocalLookup := lookup
      valueRelated := represented
      targetObjectCasted := fun _ => by
        obtain ⟨pointerBlock, pointer_eq⟩ := argumentImage_target_pointer o n initialMemory
        rw [pointer_eq]
        intro memory
        rfl
      evaluation := .lvalue (.local lookup) stored }

/-- The body of `firstExport` is ready for every global information: it calls no function. -/
theorem codeReady (globals : GlobalInfo) :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams [parameter 1 (.num `p 1) obj]) internalCode :=
  .letDecl (Or.inl rfl)
    (by
      simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable, Scope.empty,
        parameter, projectionDecl])
    (.increment (Or.inl rfl)
      (.decrement (Or.inr (Or.inl rfl)) rfl (.return (Or.inl rfl))))

/--
The root runtime invariant of `firstExport` at its function entry on the image of `(o, n)`, in
a world in which `CountsReady 1` holds and the C values of the argument and of its first field
represent their source values.
-/
theorem rootInvariant
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32) (n : UInt32)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
        ((argumentImage o n).1.target initialMemory).1 entryLocals entryTemps entryMemory) :
    ∃ allocation,
      AllocationRootRuntimeInvariant checked runtime projectionIds
          directContext lowered.function parameterLowering.2 entryLocals entryTemps
          allocation entryMemory JoinEnv.empty (entryState o n) internalCode ∧
        CountsReady 1 allocation (entryState o n) entryMemory ∧
        allocation.ValueRelation (argumentImage o n).2.source
          ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        allocation.ValueRelation (objectImage o).2.source
          ((objectImage o).2.target ((argumentImage o n).1.target initialMemory).2) := by
  obtain ⟨allocation, state, represented, counts, field⟩ :=
    exists_entryRelation projectionIds o n entry
  obtain ⟨pointerBlock, pointer_eq⟩ := argumentImage_target_pointer o n initialMemory
  obtain ⟨block, lookup, stored⟩ :=
    FunctionEntry1.singleParameter_readback lowered_parameters rfl
      (argument := (argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2)
      (by rw [pointer_eq]; trivial) entry
  refine ⟨allocation, ?_, counts, represented, field⟩
  exact
    AllocationRootRuntimeInvariant.ofFunctionEntry [parameter 1 (.num `p 1) obj]
      state { functionArity := fun _ => none, constructorTags := fun _ => [] }
      ⟨fun _ _ found => by cases found⟩ (codeReady _)
      (.cons parameterOrigin .nil)
      (parameterReads o n initialMemory represented block lookup stored)
      { loweringIdentifiers := sourceIdentifiersAgree_of_check (by decide +kernel)
        localNamesInjective :=
          localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
            (by decide +kernel)
        localBlocksInjective :=
          Laws.functionEntryLocalBlocksInjective checked runtime entry
        functionAllocation :=
          ⟨allocator checked runtime, _, _, entryTemps, entryMemory, entry⟩ }

/-- The internalized declaration of `firstExport` is the one of its function section. -/
codegen_certificate declaration_mem

/-- The body of `firstExport` contains no self call. -/
theorem selfCallsReady :
    Readiness.CodeSelfCallsReady internalDeclaration.name
      internalDeclaration.params.toList internalCode :=
  .letDecl trivial (.increment (.decrement .return))

/-- The body of `firstExport` contains no partial application, for every model. -/
def programPartialApplicationsReady
    (model : ClightSemantics.Model) :
    PartialApplicationReadiness.CodeReady model directContext
      LP64ClightContext.context internalCode :=
  .letDecl () (.increment (.decrement .return))

/-- Local partial-application readiness of the body of `firstExport`. -/
def partialApplicationsReady :
    PartialApplicationLocalReadiness.CodeReady directContext
      LP64ClightContext.context lowered.function internalCode :=
  .letDecl () (.increment (.decrement .return))

/--
The exact located root of the generated body of `firstExport` on the image of `(o, n)`, in a
world in which `CountsReady 1` holds and the C values of the argument and of its first field
represent their source values.
-/
theorem locatedRoot
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    (o : Option UInt32) (n : UInt32)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
        ((argumentImage o n).1.target initialMemory).1 entryLocals entryTemps entryMemory) :
    ∃ allocation,
      Nonempty
          (LocatedRoot checked runtime projectionIds
            directContext lowered continuation entryLocals entryTemps allocation
            entryMemory JoinEnv.empty (entryState o n) internalCode
            (placement runtime continuation)) ∧
        CountsReady 1 allocation (entryState o n) entryMemory ∧
        allocation.ValueRelation (argumentImage o n).2.source
          ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        allocation.ValueRelation (objectImage o).2.source
          ((objectImage o).2.target ((argumentImage o n).1.target initialMemory).2) := by
  obtain ⟨allocation, invariant, counts, represented, field⟩ :=
    rootInvariant projectionIds o n entry
  let environment :
      RootEnvironment checked runtime projectionIds
        directContext lowered continuation entryLocals entryTemps allocation
        JoinEnv.empty (entryState o n) internalCode (placement runtime continuation)
        (fun memory => memory = entryMemory) :=
    { entryInvariant := fun _ atEntry => by
        subst atEntry
        exact invariant }
  exact ⟨allocation,
    environment.toLocatedEntry
      (outerMemory := entryMemory) rfl
      (baseContext := resolved.context FirstExport.runtime)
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
    counts, represented, field⟩

/-! ## The closed theorem -/

/-- The body of `firstExport` emits no join points. -/
codegen_certificate emitJoinPoints_eq (code := internalCode)

/-- The C local variable of `firstExport` is the `lean_object *` local `v_fst_2_`. -/
theorem lowered_variables :
    lowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v_fst_2_", objectType)] := by
  kernel_rfl

/--
For every source execution of the body of `firstExport` from the entry state on `(o, n)`, under
the concrete reference effects, there is a root world, in which the C values of the argument and
of its first field represent their source values, at which the generated function has an exact
body certificate at its entry
locals and memory, under the runtime `RefCountRuntimeLayer.extend base`.
-/
theorem bodyCertificate
    {base : Concrete.Runtime.Interface}
    (primitives : LeanCodegen.Runtime.Primitives)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (o : Option UInt32) (n : UInt32)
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
        (allocator checked (RefCountRuntimeLayer.extend base)) lowered.function
        [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
        ((argumentImage o n).1.target initialMemory).1 entryLocals entryTemps entryMemory)
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        (entryState o n) internalCode sourceResult) :
    ∃ rootAllocation,
      rootAllocation.ValueRelation (argumentImage o n).2.source
          ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        rootAllocation.ValueRelation (objectImage o).2.source
          ((objectImage o).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        Nonempty
          (BodyCertificate
            (ResultRelation checked
              (RefCountRuntimeLayer.extend base) primitives.withConcreteReferenceEffects
              Program.GeneratedMainInlineHeader.identifiers.projection continuation.callContinuation
              entryLocals rootAllocation)
            directContext LP64ClightContext.context
            (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
            lowered continuation entryLocals entryTemps entryMemory
            JoinEnv.empty (entryState o n) internalCode sourceResult
            (placement (RefCountRuntimeLayer.extend base) continuation)) := by
  obtain ⟨allocation, ⟨root⟩, counts, represented, field⟩ :=
    locatedRoot Program.GeneratedMainInlineHeader.identifiers.projection continuation o n entry
  exact ⟨allocation, represented, field,
    root.body_of_factRecursive emitJoinPoints_eq
      (bodyRecursive base primitives (objectImage o).2.source continuation continuation
        entryLocals allocation JoinEnv.empty sourceResult)
      counts ⟨CountsAbove.zero _, entryState_pairObject o n⟩ (entryState_typed o n)
      (BlockAllocation.Extends.refl _) sourceExecution⟩

/--
**The generated C function of `firstExport` refines its impure LCNF body.**

`lowered.function` is the Clight function that the complete program `checked`, assembled from
the C file Lean emits for `firstExport`, defines at `identifier` (`function_mem`). For every base
runtime interface `base`, every primitive set, every `(o, n) : Option UInt32 × UInt32`, initial
memory and continuation, and every source execution of the body under the concrete reference
effects from `entryState o n`, which binds `p` to the source pair of the heap image
`argumentImage o n`, the call of that function on the C argument of the image, from the memory
of the image, in the concrete Clight model `clightModel checked (RefCountRuntimeLayer.extend
base)` takes Clight steps to a state related to the same source result by
`ResultRelation` at the projection identifiers of the generated-main inline
header. The root world of the relation is one in which the C values of the argument and of its
first field `(objectImage o).2` represent their source values.
-/
theorem execution
    (base : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        (entryState o n) internalCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (RefCountRuntimeLayer.extend base))
          (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
          (.calling (.internal lowered.function)
            [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
            continuation ((argumentImage o n).1.target initialMemory).1)
          traces targetState ∧
        ResultRelation checked
          (RefCountRuntimeLayer.extend base) primitives.withConcreteReferenceEffects
          Program.GeneratedMainInlineHeader.identifiers.projection continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState ∧
        rootAllocation.ValueRelation (argumentImage o n).2.source
          ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        rootAllocation.ValueRelation (objectImage o).2.source
          ((objectImage o).2.target ((argumentImage o n).1.target initialMemory).2) := by
  obtain ⟨pointerBlock, pointer_eq⟩ := argumentImage_target_pointer o n initialMemory
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty checked (RefCountRuntimeLayer.extend base)
      lowered.function
      [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
      ((argumentImage o n).1.target initialMemory).1
      (by
        rw [lowered_parameters, lowered_variables]
        simp [sourceIdentifier_eq_iff])
      (by
        rw [lowered_parameters]
        intro parameter member
        simp only [List.mem_singleton] at member
        subst member
        exact .pointer _ _)
      (by rw [lowered_parameters]; rfl)
  obtain ⟨rootAllocation, represented, field, ⟨certificate⟩⟩ :=
    bodyCertificate primitives continuation o n entry sourceExecution
  obtain ⟨traces, steps⟩ := certificate.internalExecution rfl entry
  exact
    ⟨entryLocals, rootAllocation, traces, _, steps, certificate.resultRelated, represented, field⟩

/--
The body of `firstExport` on `(o, n)` returns the first field `(objectImage o).2.source` of the
pair, for every primitive set under the concrete reference effects: the projection reads the
field, the checked increment raises the field's count (a tagged field is left as it is), and
the unchecked decrement of `p`, whose count is 1, frees the pair and decrements the field again
(`ReferenceDecrement.genericHeap` with the release of `PairCell.exists_release`).
-/
theorem exists_sourceExecution
    (primitives : LeanCodegen.Runtime.Primitives) (o : Option UInt32) (n : UInt32) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        (entryState o n) internalCode (.returned (objectImage o).2.source finalState) := by
  obtain ⟨address, object, tag, usizeFields, scalarBytes, objectRead, lookup, _, payload, _⟩ :=
    id (entryState_pairObject o n)
  have projection :
      LeanCodegen.Runtime.ObjectProjection 0 (.heap address) (entryState o n) (entryState o n)
        (objectImage o).2.source :=
    .constructor lookup payload rfl
  have cell := (entryState_pairObject o n).write (fieldId := uniqFVarId 2) (by decide)
  have fieldRead :
      ((entryState o n).write (uniqFVarId 2) (objectImage o).2.source).read (uniqFVarId 2) =
        some (objectImage o).2.source := by
    simp [LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read]
  obtain ⟨incremented, increment⟩ := cell.exists_increment fieldRead
  obtain ⟨pairAddress, released, pairRead, release⟩ :=
    (cell.increment fieldRead increment (by decide)).exists_release (by decide)
  have decrement :
      LeanCodegen.Runtime.ReferenceDecrement (.heap pairAddress) 1 false false none incremented
        released :=
    .genericHeap rfl release
  have resultRead : released.read (uniqFVarId 2) = some (objectImage o).2.source :=
    ((decrement.preserves_read (uniqFVarId 2)).trans
      (LeanCodegen.Runtime.Increment.preserves_read _ _ _ _ _ _ increment (uniqFVarId 2))).trans
          fieldRead
  exact ⟨released,
    .letStep (.objectProjection objectRead projection)
      (.increment fieldRead increment (.decrement pairRead decrement (.return resultRead)))⟩

/--
**The generated C function of `firstExport` returns the C value of `firstExport (o, n)`.**

The call of `lowered.function`, the Clight function that `checked` defines for `firstExport`,
on the C argument of the heap image `argumentImage o n` of any `(o, n) : Option UInt32 ×
UInt32`, from the memory of the image and with any continuation of the concrete Clight model
with the runtime `RefCountRuntimeLayer.extend base`, returns
`(objectImage (firstExport (o, n))).2.target` of the image's object pointers: `lean_box(0)`
for `o = none` and the pointer to the image's `Option.some` cell for `o = some m`. The
returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns
    (base : Concrete.Runtime.Interface)
    (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel checked (RefCountRuntimeLayer.extend base))
        (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
        (.calling (.internal lowered.function)
          [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
          continuation ((argumentImage o n).1.target initialMemory).1)
        traces
        (.returning
          ((objectImage (firstExport (o, n))).2.target
            ((argumentImage o n).1.target initialMemory).2)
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
  obtain ⟨finalState, sourceExecution⟩ := exists_sourceExecution primitives o n
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related, _, field⟩ :=
    execution base primitives o n initialMemory continuation sourceExecution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, extension, _, valueRelated⟩ := related
      have value_eq :=
        EmbeddedValueRelation.target_unique (field.transport extension) valueRelated
      subst value_eq
      exact ⟨traces, finalMemory, steps⟩
  | _ => cases related

end LeanCodegen.EndToEnd.FirstExport
