/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Unbox
public import CertiLean.Simulation.Concrete.Heap.Run

/-!
# The counted scalar unbox `let`

`LocatedEntryRelation.countedUnboxLetRecursiveWith` is `LocatedRecursiveWith.unboxLet`
(`Data/Unbox.lean`) with the counts, a source-state fact, the frame of
`CountedLocatedRecursiveWith` and one further entry premise: a `let y := unbox x` at a scalar
unbox type (`ScalarUnbox`: `UInt8`, `UInt16`, `UInt32`) extends a simulation of its continuation
at the same headroom. `countedUnboxLetRecursive` is its case at the further premise `True`, and
`closureUnboxLetRecursive` (`Closure/Unbox.lean`) its case at the closure heap relation. The source
unbox leaves the state unchanged (`LocatedEntryRelation.unboxLetSimulation`), the call of
`lean_unbox` or `lean_unbox_uint32` keeps every existing block, and the assignment writes the
destination local, whose block is not reserved; the counts carry over by
`LetCallOutcome.countsReady`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

section CountedUnbox

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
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
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {type : Expr} {surface : Surface.CType} {destinationClightType : Clight.CType}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}

/--
`LocatedRecursiveWith.unboxLet` with the counts, a source-state fact, the frame and one further
entry premise `extra`, at every result relation `resultRelation`, Clight tail `clightTail` and
lexical root `root`: a `let y := unbox x` at a scalar unbox type (`scalar`, `ScalarUnbox`) extends a
simulation of its continuation `next` under the entry premises `CountsReady headroom`, `nextFact`
and `extra` to one of the `let` under `CountsReady headroom`, `fact` and `extra`, at the projection
identifiers of the generated-main inline header, when every write of `y` with a value of the source
unbox to a state with `fact` gives a state with `nextFact` (`transport`) and `extra` carries over
every call outcome of the `let` from a located entry whose call memory keeps the existing blocks
(`extraTransport`). `certificate`, `functionNames` and `boxing` are the premises of
`unboxLetSimulation`. The source unbox keeps the state, the call of the runtime function of `scalar`
(`ScalarUnbox.name`) keeps every existing block and the assignment writes the destination local,
whose block is not reserved, so the counts carry over (`LetCallOutcome.countsReady`).
-/
theorem countedUnboxLetRecursiveWith
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (scalar : ScalarUnbox type surface destinationClightType)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = type)
    (transport :
      ∀ {source : Runtime.State} {result : Runtime.Value},
        fact source →
          EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              result →
            nextFact (source.write declaration.fvarId result))
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
        {value : Runtime.Value}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration},
        LocatedEntryRelation program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection directContext
            lowered.function lowered.stringTable functionContinuation loweringState targetLocals
            targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
            clightTail root →
          ∀ outcome : LetCallOutcome program runtime
              Program.GeneratedMainInlineHeader.identifiers.projection targetLocals allocation
              sourceState sourceState targetMemory destination value,
            targetMemory.PreservesExistingBlocks outcome.callMemory →
              extra allocation sourceState targetMemory →
                extra outcome.laterAllocation (sourceState.write declaration.fvarId value)
                  outcome.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail (root := root)
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail (root := root)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  exact
    unboxLetSimulation certificate functionNames boxing scalar valueShape declarationType located
      sourceTyped sourceExecution
      fun outcome evaluation preservation childLocated childTyped nextExecution =>
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          (outcome.countsReady preservation counts rfl) (transport holds evaluation)
          (extraTransport located outcome preservation extraHolds) childTyped
          (rootExtension.trans outcome.allocationExtension)
          ((rootFrame.trans
              (preservation.preservesReservedBlocks fun block member =>
                rootFrame.validBlock (reservedValid block member))).assignLocation
            (assignedMemory := outcome.finalMemory)
            (localsUnreserved outcome.destinationLookup) outcome.assignment)
          nextExecution

/--
`countedUnboxLetRecursiveWith` at the further entry premise `True`: a `let y := unbox x` at a scalar
unbox type (`scalar`, `ScalarUnbox`) extends a counted simulation (`CountedLocatedRecursiveWith`) of
its continuation `next` at `headroom` and the fact `nextFact` to one of the `let` at the same
headroom and the fact `fact`, at every Clight tail and lexical root, at the projection identifiers
of the generated-main inline header, when every write of `y` with a value of the source unbox to a
state with `fact` gives a state with `nextFact` (`transport`).
-/
theorem countedUnboxLetRecursive
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (scalar : ScalarUnbox type surface destinationClightType)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = type)
    (transport :
      ∀ {source : Runtime.State} {result : Runtime.Value},
        fact source →
          EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              result →
            nextFact (source.write declaration.fvarId result))
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  exact
    countedUnboxLetRecursiveWith certificate functionNames boxing scalar valueShape
      declarationType (extra := fun _ _ _ => True) transport (fun _ _ _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

end CountedUnbox

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
