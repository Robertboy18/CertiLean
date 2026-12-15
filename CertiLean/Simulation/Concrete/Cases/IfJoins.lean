/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Cases.If

/-!
# Optimized `if` on a `uint8` discriminant, with arms that declare join points

`LocatedEntryRelation.scalarIfJoinsSimulationSelected` (Cases/If.lean) is the step for the
block, for every result relation, Clight tail and lexical root, with arms that run followed by the
join points their lowering declares (`EmittedCodeLowering.clightJoins`), as the arms of the object
`if` of `Body/ObjTag.lean` do. `LocatedRecursiveWith.scalarIfJoins` here is the recursion step of
the located relation at every root frame, invariant and result relation, for arms that declare
join points (a reset block in each arm of a `cases` on a `Bool` field, for example). At arms
without join points it is `LocatedRecursiveWith.scalarIf`.
-/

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

namespace LocatedRecursiveWith

/--
**Optimized `if` on a byte with arms that declare join points, followed by a Clight tail.** A
`cases` block on a discriminant of LCNF type `UInt8` that the emitter lowers to an `if`
(`caseAlternativesUseSwitch alternatives = false`, that is `[ctor, ctor]` or `[ctor, default]`),
followed by the Clight statements `clightTail`, has the recursive simulation property
`LocatedRecursiveWith` at every root frame `frame`, invariant `invariant`, result relation
`resultRelation` and lexical root `root` when every arm has it followed by the join points of each
of its lowerings (`EmittedCodeLowering.clightJoins`), at the same frame, invariant, result relation
and root, under the continuation of the `if` followed by `clightTail`,
`afterSourceSeq clightTail executionContinuation` (`scalarIfJoinsSimulationSelected`), at every
list `premises` of entry premises: the dispatch keeps the world, the source state and the target
memory, so the premises of the entry hold at the arm.
-/
theorem scalarIfJoins
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody),
          LocatedRecursiveWith frame invariant program runtime primitives projectionIds
            directContext lowered functionContinuation
            (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
            targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode
            lowering.clightJoins root (entryPremises := premises)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root
      (entryPremises := premises) :=
  introWith fun rootPremises located held sourceTyped holds rootExtension preserved execution => by
    obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
    exact LocatedEntryRelation.scalarIfJoinsSimulationSelected shape compatibility
      discriminantType located sourceTyped execution
      fun alt mem _ _ _ _ _ _ lowering armLocated armExecution => by
        have arm := armsRecursive alt mem lowering
        rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
          rcases invariant with _ | invariant
        · exact withEntryPremises_iff.mp (arm armLocated) held sourceTyped rootExtension
            armExecution
        · exact withEntryPremises_iff.mp (arm armLocated) held sourceTyped holds rootExtension
            armExecution
        · exact withEntryPremises_iff.mp
            (arm rootPremises.1 rootPremises.2.1 rootPremises.2.2.1 rootPremises.2.2.2
              armLocated)
            held sourceTyped rootExtension preserved armExecution
        · exact withEntryPremises_iff.mp
            (arm rootPremises.1 rootPremises.2.1 rootPremises.2.2.1 rootPremises.2.2.2
              armLocated)
            held sourceTyped holds rootExtension preserved armExecution

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
