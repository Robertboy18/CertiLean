/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarProjLet

/-!
# Literal `let`s under entry premises

A `let` whose value is computed by no call, or by a call that preserves every existing block, and
then assigned into the block of a local, keeps every entry premise that survives such an
assignment (`KeepsLetAssign`): `ScalarHeapReady` (the related scalar areas of the constructor
objects) and `CountsReady` (the reference counts of the heap objects) are such premises.

* `LocatedRecursiveWith.premisedLet`: such a `let` step, at the root frame of `reserved`,
  `rootMemory` and `returnType`, the invariant `invariant` (kept by the `let`, `LetPreserves`),
  every result relation and every list of entry premises that survive it.
* `LocatedRecursiveWith.premisedScalarLet`: its instance at the scalar literal `let`s (`uint8` to
  `usize`), whose assignment follows no call.

They hold for every program, literal `let`, root frame, invariant, result relation, continuation
and list of such premises. The small natural literal `let`s, the call of `lean_unsigned_to_nat`
and the assignment of its result, are `premisedLet` at `LocatedEntryRelation.naturalLetSimulation`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace LocatedRecursiveWith

/--
**A `let` run as a call and an assignment into a local block, under entry premises**, at the root
frame of `reserved`, `rootMemory` and `returnType`, the invariant `invariant`, every result
relation `resultRelation`, Clight tail `clightTail`, lexical root `root` and list of entry premises
`premises` that survive such a step (`keeps`, `KeepsLetAssign`). `step` simulates the `let` from
every located entry with a typed source state and a source execution, when the continuation `next`
has a simulation from every located entry after a target activity that preserves every existing
block in a world that extends the entry world (for a literal: none, the same world and memory),
followed by an assignment into the block of a local of `targetLocals`, with the value of a source
evaluation of the `let` written to its destination. The source write keeps the heap and the `let`
keeps the invariant (`preserves`), so the premises and the frame reach the continuation. The scalar
literal edge (`LocatedEntryRelation.scalarLiteralLetSimulation`) and the small natural edge
(`LocatedEntryRelation.naturalLetSimulation`) are such steps (the first is `premisedScalarLet`),
with `ScalarHeapReady.keepsLetAssign` and `CountsReady.keepsLetAssign` as premises that survive
them.
-/
theorem premisedLet
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {invariant : Runtime.State → Prop}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (preserves : LetPreserves invariant primitives declaration)
    (step :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
          lowered.stringTable functionContinuation loweringState targetLocals targetTemps
          allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root →
        SourceStateTyped directContext sourceState →
        Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
          sourceResult →
        (∀ {value : Runtime.Value} {laterAllocation : BlockAllocation}
          {callMemory finalMemory : Memory.State} {identifier : Clight.Ident} {block : Block}
          {type localType : Clight.CType} {targetValue : (clightModel program runtime).Value}
          {offset : (clightModel program runtime).Offset}
          {bitfield : (clightModel program runtime).Bitfield} {childLowering : ToClight.State}
          {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)},
          allocation.Extends laterAllocation →
          targetMemory.PreservesExistingBlocks callMemory →
          targetLocals identifier = some (block, localType) →
          Memory.assign program.composites type callMemory block offset bitfield targetValue
            finalMemory →
          EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
            sourceState value →
          LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation childLowering targetLocals childTemps
            laterAllocation finalMemory sourceJoins (sourceState.write declaration.fvarId value)
            next clightTail root →
          SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
          Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
            next sourceResult →
          Nonempty
            (RecursiveSimulation.RecursiveBasicBlockSimulation
              (PinnedResultRelation resultRelation sourceResult) directContext
              LP64ClightContext.context childLowering (Laws.Clight1FunctionEntry program runtime)
              lowered.function executionContinuation targetLocals childTemps finalMemory
              sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
              clightTail)) →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult) directContext
            LP64ClightContext.context loweringState (Laws.Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState (.let declaration next) sourceResult clightTail))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) clightTail root (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame sourceExecution
  have frame : RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
      rootAllocation := ⟨reservedValid, rootAvoids, rootBelow, localsUnreserved⟩
  exact
    step located sourceTyped sourceExecution
      fun extension preservation lookup assignment valueStep childLocated childTyped
        nextExecution =>
        withEntryPremises_iff.mp
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated)
          (fun premise member =>
            keeps premise member located.entry.invariant.state.runtime
              childLocated.entry.invariant.state.runtime rfl extension preservation lookup
              assignment (held premise member))
          childTyped (preserves _ _ _ sourceInvariant valueStep) (rootExtension.trans extension)
          (RootFrame.Preserves.assignLocation frame
            (RootFrame.Preserves.existing frame rootFrame preservation) lookup assignment)
          nextExecution

/-- **A scalar literal `let` under entry premises**: `premisedLet` at the scalar literal edge
(`LocatedEntryRelation.scalarLiteralLetSimulation`), whose assignment follows no call, so the
world and the memory before it are those of the step. For every program, scalar literal, root
frame, invariant kept by the `let` (`preserves`), result relation and list of entry premises that
survive the assignment (`keeps`). -/
theorem premisedScalarLet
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {invariant : Runtime.State → Prop}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (preserves : LetPreserves invariant primitives declaration)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) clightTail root (entryPremises := premises) :=
  premisedLet keeps preserves
    (fun located sourceTyped sourceExecution simulateNext =>
      LocatedEntryRelation.scalarLiteralLetSimulation environment literalRefinement valueShape
        scalarLiteral located sourceTyped sourceExecution
        fun edge valueStep childTyped nextExecution =>
          simulateNext (BlockAllocation.Extends.refl _)
            (Memory.State.PreservesExistingBlocks.refl _)
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment valueStep edge.child childTyped
            nextExecution)
    nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
