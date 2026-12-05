/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.Unbox
import LeanCodegen.Simulation.Concrete.Heap.Run

/-!
# The counted `UInt32` unbox `let`

`LocatedEntryRelation.countedUnboxUInt32LetRecursive` is `LocatedRecursiveWith.unboxUInt32Let`
(`Data/Unbox.lean`) with the counts, a source-state fact and the frame of
`CountedLocatedRecursiveWith`: a `let y : UInt32 := unbox x` extends a counted simulation of its
continuation at the same headroom. The source unbox leaves the state unchanged
(`UnboxEvaluation.tagged_of_uint32` and `unboxUInt32Assignment`), the call of `lean_unbox_uint32`
keeps every existing block, and the assignment writes the destination local, whose block is not
reserved; the counts carry over by `LetCallOutcome.countsReady`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.OwnershipIncrement
open LeanCodegen.EmitC.OwnershipIncrementExecution
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace LocatedEntryRelation

/--
`LocatedRecursiveWith.unboxUInt32Let` with the counts, a source-state fact and the frame, at every
result relation `resultRelation`: a `let y : UInt32 := unbox x` extends a counted simulation of its
continuation `next` at `headroom` and the fact `nextFact` to one of the `let` at the same headroom
and the fact `fact`, at the projection identifiers of the generated-main inline header, when every
write of `y` to a state with `fact` gives a state with `nextFact` (`transport`). `certificate`,
`functionNames` and `boxing` are the premises of `LocatedRecursiveWith.unboxUInt32Let`. The source
unbox leaves the state unchanged, the call of `lean_unbox_uint32` keeps every existing block and the
assignment writes the destination local, whose block is not reserved.
-/
theorem countedUnboxUInt32LetRecursive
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
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = ImpureType.uint32)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source : Runtime.State} {result : Runtime.Value},
        fact source → nextFact (source.write declaration.fvarId result))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  exact
    unboxUInt32LetSimulation certificate functionNames boxing valueShape declarationType located
      sourceTyped sourceExecution
      fun outcome _ preservation childLocated childTyped nextExecution =>
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          (outcome.countsReady preservation counts rfl) (transport holds) childTyped
          (rootExtension.trans outcome.allocationExtension)
          ((rootFrame.trans
              (preservation.preservesReservedBlocks fun block member =>
                rootFrame.validBlock (reservedValid block member))).assignLocation
            (assignedMemory := outcome.finalMemory)
            (localsUnreserved outcome.destinationLookup) outcome.assignment)
          nextExecution

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
