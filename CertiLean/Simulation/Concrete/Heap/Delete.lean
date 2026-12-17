/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.DecrementKnown

/-!
# `lean_del_object` calls of the reference-count layer

The counted step of a direct deletion `del x; next`, as `LCNF.EmitC` emits it: the void call
`lean_del_object(x)` of the runtime header followed by the statements of `next`, under any runtime
that includes the reference-count layer (`RefCountRuntimeLayer.Includes`), whose rules are
`Call.taggedDel` and `Call.heapDel`:

* `CodeReadinessTransition.deleteNext`: the static readiness facts move from `del x; next` to
  `next`; `AllocationLexicalEntry.advance`: a lexical entry moves along any such transition, given
  the restrictions of scalar-boxing readiness and of the lexical spine and the captured reads at the
  later world;
* `BasicBlockEmissionReady.delete`: the emitted block is the call of the prototyped designator of
  `lean_del_object` on the local of `x`, before the statements of `next`;
* `GeneratedFunctionStateRelation.exists_deleteValueCall`: the call `lean_del_object(v)` against
  every source deletion of a value `v` that is no unboxed scalar: `Call.taggedDel` with the memory
  unchanged for a tagged scalar, and `Call.heapDel` (`exists_deleteCall`) for a counted
  constructor;
* `LocatedEntryRelation.countedDeleteRecursive`: the step at `CountedLocatedRecursiveWith`, at
  every result relation, headroom, frame, lexical root, Clight tail and pair of facts, when every
  heap object that `x` names at a state of the fact is a counted constructor (`DeleteLive`);
  `countedDeleteRecursiveWith`: the same step under one further entry premise that survives the
  source erasure and the free of a block of no live object (`KeepsErase`, `KeepsFree`).

All results are operational refinement statements for every program (claim level (1)).
-/

namespace CertiLean

open Lean.Compiler.LCNF

/--
`single_continuation_transition` is the `CodeReadinessTransition` from an instruction node to its
one continuation, for a node (`del`, `setTag`) whose readiness predicates each have one
constructor at that node, carrying the predicate of the continuation.
-/
macro "single_continuation_transition" : term =>
  `({ source := fun ready => by cases ready; assumption
      cNames := fun ready => by cases ready; assumption
      joinResolution := fun ⟨ready⟩ => ⟨by cases ready; assumption⟩
      jumpTypes := fun ready => by cases ready; assumption
      objectRepresentations := fun ready => by cases ready; assumption
      selfCalls := fun ready => by cases ready; assumption
      partialApplications := fun ⟨ready⟩ => ⟨by cases ready; assumption⟩
      partialApplicationLocals := fun ⟨ready⟩ => ⟨by cases ready; assumption⟩ })

/-- The readiness facts move from a `del` to its continuation (`CodeReadinessTransition`). -/
theorem CodeReadinessTransition.deleteNext
    {directContext : EmitC.Direct.Context}
    {objectId : Lean.FVarId}
    {next : Code .impure} :
    CodeReadinessTransition directContext (.del objectId next) next :=
  single_continuation_transition

end CertiLean

namespace CertiLean.Runtime

/--
`DeleteLive objectId source`: every heap object that the local `objectId` names in `source` is a
counted constructor, the objects that `lean_del_object` frees with `lean_free_object`.
-/
def DeleteLive (objectId : Lean.FVarId) (source : State) : Prop :=
  ∀ {address : Address} {object : HeapObject},
    source.read objectId = some (.heap address) → source.heap address = some object →
      object.header.references ≠ .uncounted ∧
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes

/-- `DeleteLive` holds at a state whose local names a single-threaded constructor. -/
example (objectId : Lean.FVarId) :
    DeleteLive objectId
      { locals := fun _ => some (.heap 0)
        heap := Heap.empty.insert 0 ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
        next := 1 } := by
  intro address object read lookup
  cases read
  cases lookup
  exact ⟨nofun, [], [], [], rfl⟩

end CertiLean.Runtime

namespace CertiLean.EmitC.Simulation.BasicBlockEmissionReady

open Lean.Compiler.LCNF

/--
Invert successful emission of `del objectId; next` into the emitted local of `objectId`, the
emitted statements of `next`, and the block: the void call of the prototyped designator of
`lean_del_object` on that local, before the statements of `next`.
-/
theorem delete
    {context : Direct.Context}
    {objectId : Lean.FVarId}
    {next : Code .impure}
    (ready : BasicBlockEmissionReady context (.del objectId next)) :
    ∃ object childStatements,
      context.local objectId = .ok object ∧
        Direct.emitBasicBlock context next = .ok childStatements ∧
        Direct.emitBasicBlock context (.del objectId next) =
          .ok
            (.expression
                (Direct.runtimeCallWithPrototype "lean_del_object" .void
                  Direct.objectParameterTypes [object]) ::
              childStatements) := by
  rcases ready with ⟨statements, emission⟩
  cases objectEmission : context.local objectId with
  | error error =>
      simp only [Direct.emitBasicBlock, objectEmission, Bind.bind, Except.bind] at emission
      cases emission
  | ok object =>
      cases childEmission : Direct.emitBasicBlock context next with
      | error error =>
          simp only [Direct.emitBasicBlock, objectEmission, childEmission, Bind.bind,
            Except.bind] at emission
          cases emission
      | ok childStatements =>
          exact
            ⟨object, childStatements, rfl, rfl, by
              simp only [Direct.emitBasicBlock, objectEmission, childEmission, Bind.bind,
                Except.bind, Pure.pure, Except.pure]⟩

end CertiLean.EmitC.Simulation.BasicBlockEmissionReady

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

namespace AllocationLexicalEntry

/--
Advance the lexical certificate of `code` to `next` along a readiness transition
(`CodeReadinessTransition`), given the restriction of scalar-boxing readiness and of the lexical
spine at the root `root` from `code` to `next`, and the captured reads at a later lowering state
`laterLoweringState` with the same locals (`localsEqual`), later temporaries `laterTemps` and a
later world `laterAllocation`, `laterMemory`, `laterState`. The target locals and the lexical
tables are unchanged.
-/
noncomputable def advance
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState laterLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps laterTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation laterAllocation : BlockAllocation}
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {code next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
    (transition : CodeReadinessTransition directContext code next)
    (scalarBoxing :
      ScalarBoxingReadiness.CodeReady code → ScalarBoxingReadiness.CodeReady next)
    (spine :
      LexicalSpine root entry.history code → LexicalSpine root entry.history next)
    (capturedReads :
      ScopedCapturedReadBoundary program runtime directContext
        entry.scope laterLoweringState targetLocals laterTemps laterAllocation laterMemory
        laterState)
    (localsEqual : laterLoweringState.locals = loweringState.locals) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType laterLoweringState targetLocals laterTemps laterAllocation
      laterMemory sourceJoins laterState next root where
  globals := entry.globals
  globalsCovered := entry.globalsCovered
  limits := entry.limits
  limits_eq_lean64 := entry.limits_eq_lean64
  scope := entry.scope
  lexicalJoins := entry.lexicalJoins
  ready := transition.source entry.ready
  cNamesReady := transition.cNames entry.cNamesReady
  joinResolutionReady := transition.joinResolution entry.joinResolutionReady
  jumpTypesReady := transition.jumpTypes entry.jumpTypesReady
  selfCallsReady := transition.selfCalls entry.selfCallsReady
  partialApplicationsReady := transition.partialApplications entry.partialApplicationsReady
  objectRepresentationsReady := transition.objectRepresentations entry.objectRepresentationsReady
  scalarBoxingReady := scalarBoxing entry.scalarBoxingReady
  history := entry.history
  spine := spine entry.spine
  localOrigins :=
    entry.localOrigins.rebase fun {_ _} lookup => by simpa only [localsEqual] using lookup
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  scalarJoinReadiness := entry.scalarJoinReadiness
  returnJoinReadiness := entry.returnJoinReadiness
  joinLocals :=
    entry.joinLocals.rebaseLoweringState fun {_ _} lookup => by
      simpa only [localsEqual] using lookup
  capturedReads := capturedReads

end AllocationLexicalEntry

namespace GeneratedFunctionStateRelation

/--
`lean_del_object(v)` against every source deletion of a value `v` that is no unboxed scalar
(`object`), from a memory related to `source` with `CountsReady headroom`, where `targetValue`
represents `v` (`related`) and every heap object that `v` names is a counted constructor (`live`):
the call is the reference-count call `RefCountRuntimeLayer.Call.taggedDel`, with the memory and
the state unchanged, for a tagged scalar, and `RefCountRuntimeLayer.Call.heapDel` with the final
memory of `exists_deleteCall` for a heap object. The final memory is related to the final source
state with `CountsReady headroom`, keeps every entry premise that is `KeepsErase` and
`KeepsFree`, agrees with `memory` on every local block and preserves every reserved family that
holds the block of no live object of `source`.
-/
theorem exists_deleteValueCall
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {value : SourceValue}
    {targetValue : Value}
    (base : Runtime.Interface)
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (related : EmbeddedValueRelation allocation.embedding value targetValue)
    (object : ∀ scalar, value ≠ .scalar scalar)
    (live :
      ∀ {address : SourceAddress} {heapObject : CertiLean.Runtime.HeapObject},
        value = .heap address → source.heap address = some heapObject →
          heapObject.header.references ≠ .uncounted ∧
            ∃ objectFields usizeFields scalarBytes,
              heapObject.payload = .constructor objectFields usizeFields scalarBytes)
    (delete : CertiLean.Runtime.DeleteObject value source later) :
    ∃ finalMemory,
      RefCountRuntimeLayer.Call base
          (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_del_object")
          [targetValue] memory base.emptyTrace .undefined finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsErase premise → KeepsFree premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory := by
  cases delete with
  | tagged payload =>
      rw [ValueRelation.eq_long_of_tagged related.representation]
      exact ⟨memory, .taggedDel (taggedWord_mod_two payload), relation, counts,
        fun _ _ _ holds => holds, fun _ _ => Memory.State.AgreesAt.refl memory _,
        fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory⟩
  | scalar scalar => exact absurd rfl (object scalar)
  | heap lookup =>
      obtain ⟨counted, objectFields, usizeFields, scalarBytes, payload⟩ := live rfl lookup
      rw [(EmbeddedValueRelation.heap_iff.mp related).2]
      exact relation.exists_deleteCall base counts lookup payload counted (.heap lookup)

end GeneratedFunctionStateRelation

namespace LocatedEntryRelation

/--
A direct deletion `del x; next`, emitted as `lean_del_object(x)` and lowered to the external
declaration of the runtime header `header`, extends a counted simulation of its continuation
`next` at `headroom` and the fact `nextFact` to one of `del x; next` at `headroom` and the fact
`fact`, at every result relation `resultRelation`, frame, lexical root `root` and Clight tail
`clightTail`, under any runtime that includes the reference-count layer (`includes`). At every
state with `fact`, every heap object that `x` names is a counted constructor (`live`,
`DeleteLive`), and every source deletion of the value of `x` from a state with `fact` reaches a
state with `nextFact` (`transport`). The value of `x` is no unboxed scalar, since the type of `x`
is an object type (`ObjectRepresentationReadiness`), and the target call is
`GeneratedFunctionStateRelation.exists_deleteValueCall`: `Call.taggedDel` for a tagged scalar and
`Call.heapDel`, the free of the block, for a heap object; the final memory keeps every reserved
block of the frame, since the caller reserves no block of a live object. The primitive deletion
refines the concrete one (`decrementRefinement`), `checkedProgramInput` fixes the checked
program and `functionNames` the function's emitted names. It holds under one further entry
premise `extra` when `extra` survives the source erasure (`KeepsErase`, `extraErase`) and the free
of a block of no live object (`KeepsFree`, `extraFree`), the steps of `Call.heapDel`.
-/
theorem countedDeleteRecursiveWith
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
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (live :
      ∀ {source : Runtime.State}, fact source → CertiLean.Runtime.DeleteLive objectId source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.DeleteObject value source later → nextFact later)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.del objectId next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, deleteStep, nextExecution⟩ :=
    (Exec.delete_iff _ _ _ _ _ _).mp sourceExecution
  have delete := decrementRefinement.delete deleteStep
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId := by
    intro fvarId
    cases delete <;> rfl
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  obtain ⟨sourceType, sourceTypeLookup, sourceObjectType⟩ :
      ObjectRepresentationReadiness.ObjectLocalReady directContext objectId := by
    cases lexicalEntry.objectRepresentationsReady
    assumption
  have notScalar : ∀ scalar, value ≠ .scalar scalar := by
    rintro scalar rfl
    have scalarType := sourceTyped.localType_of_scalar valueRead
    rw [sourceTypeLookup] at scalarType
    cases scalarType
    cases scalar <;> cases sourceObjectType
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain ⟨objectExpression, childStatements, objectEmission, childEmission, parentEmission⟩ :=
    located.entry.emissionReady.delete
  have objectExpression_eq :
      objectExpression = .local read.sourceName read.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans read.argumentEmission)
  subst objectExpression_eq
  let localRead := read.toCapturedLocalRead (primitives := primitives)
  have objectType : localRead.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType read.argumentEmission sourceTypeLookup
      sourceObjectType
  let lowering := Delete.loweringCertificate_of_emission header localRead
  obtain ⟨⟨values, evaluates, callArguments⟩⟩ :=
    DeleteExecution.argumentsExecute localRead lowering objectType
  cases callArguments
  have relation := located.entry.invariant.state
  obtain ⟨finalMemory, call, finalRelation, finalCounts, keeps, agree, frame⟩ :=
    relation.exists_deleteValueCall runtime counts read.valueRelated notScalar
      (fun same lookup => live holds (by rw [← same]; exact valueRead) lookup) delete
  have parentCall :
      Direct.emitBasicBlock directContext (.del objectId next) =
        .ok
          (.expression
              (.call
                (Direct.runtimeFunctionWithPrototype DeleteHeaderClight.name .void
                  Direct.objectParameterTypes)
                [.local read.sourceName read.sourceSurfaceType] .void) ::
            childStatements) := by
    simpa [Direct.runtimeCallWithPrototype, DeleteHeaderClight.name] using parentEmission
  have childLocated :=
    located.afterSetter finalRelation
      (fun lexicalEntry =>
        lexicalEntry.advance CodeReadinessTransition.deleteNext
          (fun ready => by cases ready; assumption) (fun spine => .deleteNext spine)
          (lexicalEntry.capturedReads.frameAgrees reads agree) rfl)
      (fun ⟨sourceType, resultReady, codeReady⟩ =>
        ⟨sourceType, resultReady, by cases codeReady; assumption⟩)
      (fun ready => ready.mapCurrent CodeReadinessTransition.deleteNext.partialApplicationLocals)
      (fun locals =>
        ⟨by
          intro target spine
          exact locals.joinParameters (.deleteNext _ _ spine),
        by
          intro target spine
          exact locals.lets (.deleteNext _ _ spine)⟩)
      (by simp only [Direct.emitJoinPoints])
      parentCall childEmission lowering.lowerFunction lowering.lowerArguments
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated finalCounts
      (transport holds valueRead delete) (keeps extra extraErase extraFree extraHolds)
      (sourceTyped.ofReads reads)
      rootExtension
      (rootFrame.trans (frame reserved (relation.runtime.avoidsLive allocationAvoids)))
      nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let target :=
    DeleteExecution.resolvedTarget (temps := targetTemps) certified header
      globalLaws (functionClassification program runtime)
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (functionNames.runtimeIdentifierAbsent DeleteHeaderClight.name header.identifier
          (RuntimeFunctionNames.generatedNameSeparation DeleteHeaderClight.name (by decide))
          header.identifier_eq)))
  have classify :
      (clightModel program runtime).classifyFunction
          (Delete.functionExpression header).typeOf =
        some
          (Delete.clightParameters LP64ClightContext.context, .void,
            Clight.defaultCallingConvention) := by
    simpa [Delete.functionExpression, CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType, Clight.Expr.typeOf] using
      target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps
        targetMemory (Delete.functionExpression header) target.target.functionValue := by
    simpa [Delete.functionExpression, CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType] using
      target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some
          (.external
            (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_del_object")
            (Delete.clightParameters LP64ClightContext.context) .void
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
    rfl
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall child.simulation
      (.delete valueRead deleteStep child.simulation.sourceExecution)
      parentCall lowering.lowerFunction lowering.lowerArguments classify evaluateFunction
      evaluates findFunction (includes.call call)
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .delete resources
    }⟩

/--
`countedDeleteRecursiveWith` at no further entry premise: a direct deletion `del x; next` extends a
counted simulation of `next` at `headroom` and `nextFact` to one of `del x; next` at `headroom` and
`fact`, at every result relation, frame, lexical root and Clight tail, under the premises of
`countedDeleteRecursiveWith` (`live`, `transport`).
-/
theorem countedDeleteRecursive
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
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (live :
      ∀ {source : Runtime.State}, fact source → CertiLean.Runtime.DeleteLive objectId source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.DeleteObject value source later → nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.del objectId next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedDeleteRecursiveWith includes decrementRefinement checkedProgramInput header
      functionNames live transport (by unfold KeepsErase; intros; trivial)
      (by unfold KeepsFree; intros; trivial) (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
