/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.If

/-!
# Optimized `if` on a `uint8` discriminant, with arms that declare join points

`LocatedEntryRelation.scalarIfJoinsSimulationSelected` (Cases/If.lean) is the step for the
block, for every result relation, Clight tail and lexical root, with arms that run followed by the
join points their lowering declares (`EmittedCodeLowering.clightJoins`), as the arms of the object
`if` of `Body/ObjTag.lean` do. `LocatedRecursiveWith.scalarIfJoins` here is the recursion step of
the located relation at every root frame, invariant and result relation, for arms that declare
join points (a reset block in each arm of a `cases` on a `Bool` field, for example), and
`LocatedRecursiveWith.scalarIfJoinsSelected` the same step whose arms may use the byte that selects
them. At arms without join points it is `LocatedRecursiveWith.scalarIf`.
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

namespace LocatedRecursiveWith

/--
**Optimized `if` on a byte with arms that declare join points, each arm at the fact of its
selection.** `scalarIfJoins` with an invariant `armInvariant alt` for each arm: it holds at every
source state of `invariant` whose discriminant reads a byte that selects the code of the arm
(`selectAlt?`, `selected`), so an arm may use which byte brought the run to it. The dispatch keeps
the world, the source state and the target memory. Every frame, result relation, Clight tail,
lexical root and list of entry premises.
-/
theorem scalarIfJoinsSelected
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
    {armInvariant : Alt .impure → Option (Runtime.State → Prop)}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (selected :
      ∀ alt ∈ alternatives, ∀ ⦃state : Runtime.State⦄ ⦃byte : UInt8⦄,
        InvariantHolds invariant state →
          state.read discriminant = some (.scalar (.uint8 byte)) →
            selectAlt? byte.toNat alternatives = some alt.getCode →
              InvariantHolds (armInvariant alt) state)
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody),
          LocatedRecursiveWith frame (armInvariant alt) program runtime primitives projectionIds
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
      fun alt mem ⟨_, byteRead, selection⟩ _ _ _ _ _ lowering armLocated armExecution => by
        have arm := armsRecursive alt mem lowering
        have armHolds := selected alt mem holds byteRead selection
        generalize armInvariant alt = armFact at arm armHolds
        rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
          rcases armFact with _ | armFact
        · exact withEntryPremises_iff.mp (arm armLocated) held sourceTyped rootExtension
            armExecution
        · exact withEntryPremises_iff.mp (arm armLocated) held sourceTyped armHolds rootExtension
            armExecution
        · exact withEntryPremises_iff.mp
            (arm rootPremises.1 rootPremises.2.1 rootPremises.2.2.1 rootPremises.2.2.2
              armLocated)
            held sourceTyped rootExtension preserved armExecution
        · exact withEntryPremises_iff.mp
            (arm rootPremises.1 rootPremises.2.1 rootPremises.2.2.1 rootPremises.2.2.2
              armLocated)
            held sourceTyped armHolds rootExtension preserved armExecution

/--
**Optimized `if` on a byte with arms that declare join points, followed by a Clight tail.** A
`cases` block on a discriminant of LCNF type `UInt8` that the emitter lowers to an `if`
(`caseAlternativesUseSwitch alternatives = false`, that is `[ctor, ctor]` or `[ctor, default]`),
followed by the Clight statements `clightTail`, has the recursive simulation property
`LocatedRecursiveWith` at every root frame `frame`, invariant `invariant`, result relation
`resultRelation` and lexical root `root` when every arm has it followed by the join points of each
of its lowerings (`EmittedCodeLowering.clightJoins`), at the same frame, invariant, result relation
and root, under the continuation of the `if` followed by `clightTail`,
`afterSourceSeq clightTail executionContinuation`, at every list `premises` of entry premises:
`scalarIfJoinsSelected` at the same invariant for every arm.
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
  scalarIfJoinsSelected (armInvariant := fun _ => invariant) compatibility discriminantType route
    (fun _ _ _ _ holds _ _ => holds) armsRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
