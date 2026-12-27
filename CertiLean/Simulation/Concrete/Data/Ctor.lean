/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Ctor.Edge
public import CertiLean.Simulation.Concrete.Data.ScalarSet
public import CertiLean.Simulation.Concrete.Layers.Includes

/-!
# Reference constructors in recursive generated-body simulations

`LocatedEntryRelation.referenceConstructorLetRecursive` extends
a writable recursive simulation (`WritableLocatedRecursive readback` for `x`)
of a continuation `next` to a `DataLocatedRecursive readback` simulation of
`let x := ctor info arguments; next` for a constructor with at least one
field, under any runtime `runtime` that includes the constructor layer
(`ConstructorRuntimeLayer.Includes`); when `readback` is `true`, the
constructor also has no `size_t` field and fewer than eight scalar bytes.
The emitted prefix is the `lean_alloc_ctor` assignment followed by one
`lean_ctor_set` per object argument; its execution is the world-indexed
reference-constructor edge
`ReferenceConstructorProgramEnvironment.referenceConstructorEdge`.
After the prefix the `size_t` and scalar area of the new object is writable
(`ScalarAreaWritable` for `x`), from the pending constructor relation's
`scalarSuffixWritable`, and, when `readback` is `true`, the scalar heap
relation (`EmbeddedConstructorScalarHeapRelation`) holds of the allocated
source heap, from the edge's `scalarHeap`: `lean_alloc_ctor` zeroes the
scalar area of the fresh block, which then reads back the source object's
zero scalar bytes, and the setters only store object fields.

That edge is stated at the fixed runtime
`ConstructorRuntimeLayer.extend base program projectionIds`.  The step is
proved there first and then transported to `runtime`: when `runtime` already
includes the constructor rules, `ConstructorRuntimeLayer.extend runtime
program projectionIds = runtime` (`extend_eq_of_includes`). The step itself,
for every result relation, is
`LocatedEntryRelation.exists_referenceConstructorStep`; it also
keeps every reserved block set of older blocks that holds no local, which the
framed form in `Heap/ScalarSet.lean` uses.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A `let` of a constructor is never selected as a self tail call. -/
theorem isTailCall_let_constructor
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (value : declaration.value = .ctor info arguments) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

namespace LocatedEntryRelation

/--
The step of `let x := ctor info arguments; next` for a constructor with at
least one field and every result relation, at the fixed runtime
`ConstructorRuntimeLayer.extend base program projectionIds` of the
constructor edge: from a located entry of the `let`, anchored at any lexical
root `root`, with a typed source state and a source evaluation of the constructor from
`sourceState` to `evaluatedState` and `value`, the emitted `lean_alloc_ctor` assignment and
`lean_ctor_set` stores run from `targetMemory` to a memory `laterMemory`, in a
world `laterAllocation` that `allocation` extends to, at which `next` has a located entry at
the source state that binds `x` to `value`. That source state is typed, and
the `size_t` and scalar area of the new object is writable
(`ScalarAreaWritable` for `x`). When the constructor has no `size_t` field
and fewer than eight scalar bytes, the step carries the scalar heap relation
(`EmbeddedConstructorScalarHeapRelation`). The step keeps every block set
`reserved` whose blocks are valid in `targetMemory`, differ from the target
frontier `allocation.targetNext` and hold no local of `targetLocals`. Every
recursive simulation of `next` from the later entry, for any result relation,
extends to one of the `let` from the original entry.
-/
theorem exists_referenceConstructorStepFilled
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {sourceJoins : JoinEnv}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState evaluatedState : Runtime.State}
    {value : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState value) :
    ∃ (laterLoweringState : ToClight.State)
      (laterTemps :
        ClightSemantics.TempEnvironment
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)))
      (laterAllocation : BlockAllocation) (laterMemory : Memory.State),
      LocatedEntryRelation program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          projectionIds directContext lowered.function lowered.stringTable
          functionContinuation laterLoweringState targetLocals laterTemps
          laterAllocation laterMemory sourceJoins
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            value)
          next clightTail root ∧
        allocation.Extends laterAllocation ∧
        SourceStateTyped directContext
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            value) ∧
        ScalarAreaWritable laterAllocation
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            value)
          laterMemory declaration.fvarId ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory →
          ScalarsBut declaration.fvarId info (.initial info.ssize) laterAllocation
            ((Runtime.model primitives).write evaluatedState declaration.fvarId value) laterMemory) ∧
        (info.usize = 0 → info.ssize < 8 →
          EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
              targetMemory →
            EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
              ((Runtime.model primitives).write evaluatedState
                declaration.fvarId value).heap
              laterMemory) ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block →
            targetMemory.validBlock block ∧ block ≠ allocation.targetNext) →
          (∀ {identifier block type},
            targetLocals identifier = some (block, type) → ¬ reserved block) →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State
                (clightModel program
                  (ConstructorRuntimeLayer.extend base program projectionIds)) →
                Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context laterLoweringState
              (Clight1FunctionEntry program
                (ConstructorRuntimeLayer.extend base program projectionIds))
              lowered.function executionContinuation targetLocals laterTemps
              laterMemory sourceJoins
              ((Runtime.model primitives).write evaluatedState
                declaration.fvarId value)
              next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program
                  (ConstructorRuntimeLayer.extend base program projectionIds))
                lowered.function executionContinuation targetLocals targetTemps
                targetMemory sourceJoins sourceState (.let declaration next)
                sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_constructor valueShape
  obtain ⟨edge⟩ :=
    environment.referenceConstructorEdge setterHeader sourceTyped located
      valueShape reference valueStep notTail
  have constructorStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.ctor info arguments) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨sourceArguments, argumentsEvaluated, evaluatedState_eq, value_eq⟩ :=
    EvalLet.referenceConstructor_eq reference constructorStep
  obtain rfl : sourceArguments = edge.sourceArguments :=
    EvalArgs.values_eq argumentsEvaluated edge.argumentsEvaluated
  subst evaluatedState
  subst value
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectType : Direct.isObjectType declaration.type = true :=
    lexicalEntry.objectRepresentationsReady.letDecl_value
      |>.referenceConstructorResult valueShape reference
  have allocatedTyped :
      SourceStateTyped directContext
        (sourceState.allocateConstructor info edge.sourceArguments).1 :=
    sourceTyped.ofReads fun fvarId =>
      CertiLean.Runtime.State.read_allocateConstructor sourceState info
        edge.sourceArguments fvarId
  have childTyped :
      SourceStateTyped directContext
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2) :=
    allocatedTyped.writeEmitted edge.destination.localEmission
      edge.destination.typeEmission
      (GeneratedValueType.heap sourceState.next declaration.type
        (Direct.ofImpureType_of_isObjectType declaration.type objectType))
  have childWritable :
      ScalarAreaWritable edge.outcome.finalCursor.allocation
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2)
        edge.outcome.finalCursor.memory declaration.fvarId := by
    intro address object objectFields usizeFields scalarBytes read lookup
      payload
    have address_eq : sourceState.next = address := by
      simpa [CertiLean.Runtime.State.read, CertiLean.Runtime.State.write,
        CertiLean.Runtime.State.allocateConstructor,
        CertiLean.Runtime.State.allocate] using read
    subst address_eq
    have heapLookup :
        (sourceState.allocateConstructor info edge.sourceArguments).1.heap
            sourceState.next =
          some object :=
      lookup
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at heapLookup
    cases heapLookup
    simp only [CertiLean.Runtime.HeapObject.initialConstructor] at payload
    injection payload with fields_eq usize_eq scalar_eq
    subst fields_eq usize_eq scalar_eq
    rw [List.length_replicate, List.length_replicate,
      edge.outcome.finalCursor.pending.arity]
    have resultRelation :
        EmbeddedValueRelation edge.outcome.finalCursor.allocation.embedding
          (.heap sourceState.next)
          (.pointer targetMemory.nextBlock Offset.zero) :=
      edge.outcome.finalCursor.pending.resultRelation
    have pointer_eq := (EmbeddedValueRelation.heap_iff.mp resultRelation).2
    injection pointer_eq with block_eq
    have block_eq' :
        edge.outcome.finalCursor.allocation.embedding sourceState.next =
          allocation.targetNext :=
      block_eq.symm.trans located.entry.invariant.state.runtime.targetNext_eq
    rw [block_eq']
    exact edge.outcome.finalCursor.pending.scalarSuffixWritable
  refine
    ⟨_, _, _, _, edge.child, edge.outcome.allocationExtension, childTyped,
      childWritable, ?_, fun noUSize small scalars =>
        edge.outcome.scalarHeap noUSize small scalars,
      fun reserved older localsUnreserved =>
        edge.outcome.preservation older localsUnreserved,
      ?_⟩
  · intro ready
    let p := edge.outcome.finalCursor.pending
    have addr : edge.outcome.finalCursor.allocation.embedding sourceState.next =
        allocation.targetNext := by
      rw [p.baseNext_eq, p.allocationExtension.toBlock_eq
        (show allocation.sourceNext < allocation.extend.sourceNext by simp [BlockAllocation.extend])]
      exact allocation.extend_new
    refine ScalarsBut.of_constructor ready p.arity ?_ edge.outcome.allocationExtension ?_
    · rw [addr]
      exact edge.outcome.initializedReads
    intro other o found
    have rel := located.entry.invariant.state.runtime
    refine ⟨rel.heapAddressBelow found, ?_⟩
    refine (edge.outcome.preservation (reserved := (· = allocation.embedding other)) ?_ ?_).agrees _ rfl
    · intro block eq
      subst block
      have valid := rel.heapBlockValid found
      refine ⟨valid, fun eq => ?_⟩
      unfold Memory.State.validBlock at valid
      rw [eq, ← rel.targetNext_eq] at valid
      exact Nat.lt_irrefl _ valid
    · intro id block ty localEq eq
      subst block
      exact rel.heapBlock_not_reserved found ⟨id, ty, localEq⟩
  intro resultRelation sourceResult child
  obtain ⟨statementPrefix⟩ :=
    edge.outcome.statementPrefix lowered.function executionContinuation
      (child.simulation.clightStatements ++ clightTail)
      (fun statements =>
        Clight.Statement.sourceSeq_append_ne_skip_of_right statements _
          (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child))
  have targetPrefix := statementPrefix.execution
  rw [← List.append_assoc] at targetPrefix
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      edge.outcome.emission statementPrefix.lowering valueStep
      child.simulation targetPrefix
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

theorem exists_referenceConstructorStep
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {sourceJoins : JoinEnv}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState evaluatedState : Runtime.State}
    {value : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState value) :
    ∃ (laterLoweringState : ToClight.State)
      (laterTemps :
        ClightSemantics.TempEnvironment
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)))
      (laterAllocation : BlockAllocation) (laterMemory : Memory.State),
      LocatedEntryRelation program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          projectionIds directContext lowered.function lowered.stringTable
          functionContinuation laterLoweringState targetLocals laterTemps
          laterAllocation laterMemory sourceJoins
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            value)
          next clightTail root ∧
        allocation.Extends laterAllocation ∧
        SourceStateTyped directContext
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            value) ∧
        ScalarAreaWritable laterAllocation
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            value)
          laterMemory declaration.fvarId ∧
        (info.usize = 0 → info.ssize < 8 →
          EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
              targetMemory →
            EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
              ((Runtime.model primitives).write evaluatedState
                declaration.fvarId value).heap
              laterMemory) ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block →
            targetMemory.validBlock block ∧ block ≠ allocation.targetNext) →
          (∀ {identifier block type},
            targetLocals identifier = some (block, type) → ¬ reserved block) →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State
                (clightModel program
                  (ConstructorRuntimeLayer.extend base program projectionIds)) →
                Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context laterLoweringState
              (Clight1FunctionEntry program
                (ConstructorRuntimeLayer.extend base program projectionIds))
              lowered.function executionContinuation targetLocals laterTemps
              laterMemory sourceJoins
              ((Runtime.model primitives).write evaluatedState
                declaration.fvarId value)
              next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program
                  (ConstructorRuntimeLayer.extend base program projectionIds))
                lowered.function executionContinuation targetLocals targetTemps
                targetMemory sourceJoins sourceState (.let declaration next)
                sourceResult clightTail) := by
  obtain ⟨a, b, c, d, l, e, t, w, _, rest⟩ :=
    exists_referenceConstructorStepFilled (executionContinuation := executionContinuation)
      environment setterHeader valueShape reference located sourceTyped valueStep
  exact ⟨a, b, c, d, l, e, t, w, rest⟩

/-- The constructor step at the fixed runtime of the constructor edge. -/
private theorem referenceConstructorLetRecursive_extend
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
    {readback : Bool}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (noUSize : readback = true → info.usize = 0)
    (small : readback = true → info.ssize < 8)
    (nextRecursive :
      WritableLocatedRecursive readback program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        declaration.fvarId next) :
    DataLocatedRecursive readback program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      (.let declaration next) := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    scalars sourceTyped rootExtension sourceExecution
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, _, _, childLocated, allocationExtension, childTyped, childWritable,
      scalarHeap, -, extend⟩ :=
    exists_referenceConstructorStep (executionContinuation := executionContinuation)
      environment setterHeader valueShape reference located sourceTyped
      valueStep
  obtain ⟨child⟩ :=
    nextRecursive childLocated
      (fun readback_eq =>
        scalarHeap (noUSize readback_eq) (small readback_eq)
          (scalars readback_eq))
      childWritable childTyped (rootExtension.trans allocationExtension)
      nextExecution
  exact extend child

/--
A `let x := ctor info arguments` of a constructor with at least one field
extends a writable recursive simulation for `x` of its continuation code
(`WritableLocatedRecursive readback`) to a recursive simulation of the `let`
(`DataLocatedRecursive readback`), under the same execution continuation, for
any runtime that includes the constructor layer; when `readback` is `true`
the constructor has no `size_t` field and fewer than eight scalar bytes
(`noUSize`, `small`) and the simulation keeps the scalar heap relation.  The
step allocates the object with `lean_alloc_ctor` and stores every object
argument with `lean_ctor_set`; afterwards the object's `size_t` and scalar
area is writable and, when `readback` is `true`, the scalar heap relation
holds of the allocated source heap.  `checkedProgramInput`,
`directContext_eq` and `functionNames` identify the checked program, the
function's compiler context and its emitted names, as in
`ReferenceConstructorProgramEnvironment`.
-/
theorem referenceConstructorLetRecursive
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
    {readback : Bool}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (noUSize : readback = true → info.usize = 0)
    (small : readback = true → info.ssize < 8)
    (nextRecursive :
      WritableLocatedRecursive readback program runtime primitives
        projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        declaration.fvarId next) :
    DataLocatedRecursive readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (.let declaration next) := by
  have runtime_eq := ConstructorRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals functionNames
    nextRecursive loweringState targetTemps allocation targetMemory sourceState
    located scalars sourceTyped rootExtension sourceExecution
  exact
    referenceConstructorLetRecursive_extend
      ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader
      valueShape reference noUSize small nextRecursive located scalars
      sourceTyped rootExtension sourceExecution

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
