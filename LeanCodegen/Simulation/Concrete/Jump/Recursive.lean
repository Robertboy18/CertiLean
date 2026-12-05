/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Jump.Edge
import LeanCodegen.Simulation.Concrete.StraightLine

/-!
# Join declarations and jumps in the located recursion

A join declaration `jp j xs := body; next` emits nothing into the current
basic block: the emitter places `body` under a label of the
enclosing function, and the block of `.jp j xs body next` is the block of
`next`. The source semantics runs `next` with `j` added to the join
environment (`Exec.joinPoint_iff`).

* `AllocationEntryRelation.joinPoint` and
  `LocatedEntryRelation.joinPoint` move the recursive and the
  located world-indexed relations from `.jp declaration next` to `next`, with
  `declaration` added to the source join environment, at the same lowering
  state, target state, world, Clight tail and lexical root.
* `LocatedEntryRelation.joinPointRecursive` is the `jp` step of
  `LocatedRecursive`: a recursive simulation of `next` under the extended join
  environment gives one of `.jp declaration next`, under the same function and
  execution continuations, Clight tail and lexical root.
* `JumpStructuralEnvironment.jumpStep` is the `jmp` step at every result
  relation, given a simulation of each join body that the jump enters;
  `JumpStructuralEnvironment.jumpRecursive` is its instance for
  `LocatedRecursive` under lexical entries anchored at a root: the jump
  assignments and the `goto` to the join label move the located entry to the
  join body, under the continuation of the label, whose call continuation is
  the one of the jump (`Continuation.callContinuation_callContinuation`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationEntryRelation

/--
The recursive world-indexed relation at `.jp declaration next` gives the same
relation at `next`, with `declaration` added to the source join environment,
at the same lowering state, target state, world and lexical root.
-/
theorem joinPoint
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function loweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState (.jp declaration next) root) :
    AllocationEntryRelation program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      (sourceJoins.insert declaration) sourceState next root where
  invariant :=
    entry.invariant.afterJoinPoint
      (DeclaredJoinParameterLocals.joinPointHead
        entry.declaredLocals.joinParameters)
  checkedLowering := entry.checkedLowering.joinPoint
  declaredLocals :=
    DeclaredLocals.joinPointNext entry.declaredLocals

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
The located world-indexed relation at `.jp declaration next` gives the same
relation at `next`, with `declaration` added to the source join environment,
at the same lowering state, target state, world, Clight tail and lexical root:
the region of `next` is the region of `.jp declaration next` without the
labeled join body.
-/
theorem joinPoint
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState (.jp declaration next) clightTail root) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation targetMemory
      (sourceJoins.insert declaration) sourceState next clightTail root where
  entry := located.entry.joinPoint
  codeRegion := by
    rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
    rcases region.joinPoint with ⟨childRegion⟩
    exact ⟨⟨regionContinuation, childRegion⟩⟩

/--
A join declaration extends a recursive simulation of its continuation code,
under the join environment that contains the declaration, to the declaration,
under the same function and execution continuations, Clight tail and lexical
root. The emitted block is the block of `next`, and the simulation runs exactly
the steps of `next`.
-/
theorem joinPointRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation (sourceJoins.insert declaration) sourceResult next clightTail
        root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.jp declaration next) clightTail root := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    sourceTyped rootExtension sourceExecution
  rcases
      nextRecursive located.joinPoint sourceTyped rootExtension
        ((Exec.joinPoint_iff _ _ _ _ _ _).mp sourceExecution) with
    ⟨child⟩
  exact ⟨RecursiveBasicBlockSimulation.joinPoint child⟩

end LocatedEntryRelation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace JumpStructuralEnvironment

/--
The `jmp` step of a located recursion at every result relation, under lexical entries anchored at
`root`. From a located entry at `.jmp fvarId arguments` and a source execution of it, the exact
complete-program jump arguments and the structural setup of the selected join `declaration` give
a located entry at `declaration.value` after the parameter assignments, followed by the lowered
join points of the emitted lowering of the body, in a world that the entry world extends and a
memory that keeps every set of valid blocks disjoint from the local blocks that the entry memory
keeps. A simulation of the join body from that entry, under a continuation with the call
continuation of `executionContinuation`, composes with the jump edge into one of the jump.
-/
theorem jumpStep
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState : Runtime.State}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.jmp fvarId arguments) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.jmp fvarId arguments) sourceResult)
    (bodySimulation :
      ∀ {declaration : FunDecl .impure} {values : List Runtime.Value}
        {boundState : Runtime.State},
        sourceJoins fvarId = some declaration →
        bindParams (Runtime.model primitives) declaration.params.toList values
            sourceState = some boundState →
        ∀ {bodyContinuation :
            ClightSemantics.Continuation (clightModel program runtime)},
          bodyContinuation.callContinuation =
              executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context declaration.value surfaceBody
                bodyInitialState bodyFinalState clightBodies)
            {bodyTemps :
              ClightSemantics.TempEnvironment (clightModel program runtime)}
            {bodyAllocation : BlockAllocation}
            {bodyMemory : Memory.State},
            LocatedEntryRelation program runtime projectionIds
                directContext lowered.function lowered.stringTable
                functionContinuation bodyLowering.lowering.basicInitialState targetLocals
                bodyTemps bodyAllocation bodyMemory sourceJoins boundState
                declaration.value bodyLowering.lowering.clightJoins root →
            SourceStateTyped directContext boundState →
            allocation.Extends bodyAllocation →
            (∀ {reserved : Block → Prop} {earlier : Memory.State},
              (∀ block, reserved block → earlier.validBlock block) →
              (∀ {identifier block type},
                targetLocals identifier = some (block, type) → ¬ reserved block) →
              earlier.PreservesReservedBlocks reserved targetMemory →
              earlier.PreservesReservedBlocks reserved bodyMemory) →
            Exec (Runtime.model primitives) sourceJoins boundState
                declaration.value sourceResult →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation
                (PinnedResultRelation resultRelation sourceResult) directContext LP64ClightContext.context
                bodyLowering.lowering.basicInitialState
                (Laws.Clight1FunctionEntry program runtime) lowered.function
                bodyContinuation targetLocals bodyTemps bodyMemory sourceJoins
                boundState declaration.value sourceResult
                bodyLowering.lowering.clightJoins)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult) directContext LP64ClightContext.context loweringState
        (Laws.Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.jmp fvarId arguments) sourceResult clightTail) := by
  obtain
      ⟨declaration, sourceArguments, boundState, sourceJoin,
        argumentsEvaluated, binding, bodyExecution⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp sourceExecution
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  rcases lexicalEntry.selectJoin sourceJoin with ⟨selected⟩
  let argumentReads :=
    ScopedCapturedReadBoundary.evalArgsRemainingFVarReads
      selected.argumentsReady lexicalEntry.capturedReads argumentsEvaluated
  let entryReads :=
    ScopedCapturedReadBoundary.restrict
      selected.selection.captureExtends lexicalEntry.capturedReads
  rcases
      structural.setup (executionContinuation := executionContinuation)
        located sourceJoin lexicalEntry selected with
    ⟨structuralSetup⟩
  let destinations :=
    structuralSetup.destinations selected
      located.entry.invariant.localEntry.loweringIdentifiers
  have suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
            (clightStatements ++
              Clight.Statement.goto structuralSetup.label :: clightTail) ≠
          .skip := by
    intro clightStatements
    exact
      Clight.Statement.sourceSeq_append_ne_skip_of_right
        clightStatements
        (Clight.Statement.goto structuralSetup.label :: clightTail)
        (Clight.Statement.sourceSeq_cons_ne_skip_of_head
          (Clight.Statement.goto structuralSetup.label) clightTail
          (by
            intro equality
            cases equality))
  rcases
      argumentsEnvironment.jumpArguments header projectionIds sourceTyped
        argumentsEvaluated
        selected.cNamesStable
        selected.jumpTypesReady
        binding located.entry.invariant.state argumentReads
        entryReads destinations
        located.entry.invariant.localEntry suffixNonempty with
    ⟨result⟩
  have callContinuation_eq :
      structuralSetup.bodyContinuation.callContinuation =
        executionContinuation.callContinuation := by
    rw [structuralSetup.bodyContinuation_eq,
      ClightSemantics.Continuation.callContinuation_afterSourceSeq,
      ClightSemantics.Continuation.callContinuation_afterSourceSeq,
      ClightSemantics.Continuation.callContinuation_callContinuation]
  rcases
      bodySimulation sourceJoin binding callContinuation_eq structuralSetup.bodyLowering
        (result.bodyLocatedRelation located lexicalEntry selected
          structuralSetup sourceJoin)
        result.finalTyped result.allocationExtension result.reservedPreservation
        bodyExecution with
    ⟨body⟩
  exact
    ⟨RecursiveBasicBlockSimulation.jump body
      (result.toJumpEdgeResources sourceJoin argumentsEvaluated binding
        selected.resolution selected.selection.declarationId
        structuralSetup body).resources⟩

/--
The `jmp` step of `LocatedRecursive` under lexical entries anchored at `root`.
The exact complete-program jump arguments and the structural setup of the
selected join `declaration` move a located entry at `.jmp fvarId arguments` to
a located entry at `declaration.value` after the parameter assignments, under
the continuation of the join label, followed by the lowered join points of the
emitted lowering of the body. A recursive simulation of the join body under
every continuation with the call continuation of `executionContinuation`,
followed by the lowered join points of every emitted lowering of the body,
then composes with the jump edge into one of the jump.
-/
theorem jumpRecursive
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (bodyRecursive :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {bodyContinuation :
              ClightSemantics.Continuation (clightModel program runtime)},
            bodyContinuation.callContinuation =
                executionContinuation.callContinuation →
              ∀ {surfaceBody : Surface.Statement}
                {bodyInitialState bodyFinalState : ToClight.State}
                {clightBodies : List Clight.Statement}
                (bodyLowering :
                  SingletonEmittedCodeLowering directContext
                    LP64ClightContext.context declaration.value surfaceBody
                    bodyInitialState bodyFinalState clightBodies),
                LocatedRecursive program runtime primitives projectionIds
                  directContext lowered functionContinuation bodyContinuation
                  targetLocals rootAllocation sourceJoins sourceResult
                  declaration.value bodyLowering.lowering.clightJoins root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.jmp fvarId arguments) clightTail root := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    sourceTyped rootExtension sourceExecution
  refine structural.jumpStep argumentsEnvironment header located sourceTyped sourceExecution
    fun {_} {_} {_} sourceJoin _ {_} callContinuation_eq {_} {_} {_} {_} bodyLowering {_} {_} {_}
      bodyLocated bodyTyped allocationExtension _ bodyExecution => ?_
  rcases
      bodyRecursive sourceJoin callContinuation_eq bodyLowering bodyLocated bodyTyped
        (BlockAllocation.Extends.trans rootExtension allocationExtension) bodyExecution with
    ⟨body⟩
  rw [callContinuation_eq] at body
  exact ⟨body⟩

end JumpStructuralEnvironment

end LeanCodegen.CompCert.V318.Concrete.Runtime
