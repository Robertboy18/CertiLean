/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ProjLet
import LeanCodegen.Simulation.Concrete.Data.GetRc

/-!
# Object projection in counted recursive simulations

* `LetCallOutcome.countsReady_of_callMemory`: the store of the result of a `let` call outcome
  into the destination local keeps `CountsReady` of the memory after the call;
* `LetCallOutcome.countsReady`: the increment premise `CountsReady` holds after a `let`
  call outcome whose source evaluation leaves the heap unchanged, in the later world and the
  final memory, by `countsReady_of_callMemory` after `CountsReady.preserveTarget`.
* `LocatedEntryRelation.projectionLetFactRecursive`: the `oproj` step of
  `projectionLetSimulation` for `FactLocatedRecursive` simulations, carrying the counts and a
  source-state fact through the projection.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
`CountsReady headroom` at the evaluated state and the memory after the call of a `let` call
outcome holds after the store of the result into the destination local, at the evaluated state
with the destination written: the destination block is a local block, so no heap object lies in
it, and the store keeps the contents and permissions of every other block.
-/
theorem LetCallOutcome.countsReady_of_callMemory
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {sourceResult : Runtime.Value}
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    {headroom : Nat}
    (counts : CountsReady headroom outcome.laterAllocation evaluatedState outcome.callMemory) :
    CountsReady headroom outcome.laterAllocation
      (evaluatedState.write declaration.fvarId sourceResult) outcome.finalMemory := by
  intro address object finalLookup
  have lookup := finalLookup
  rw [LeanCodegen.Runtime.State.write_heap] at lookup
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts address object lookup
  have different : outcome.laterAllocation.embedding address ≠ outcome.block := fun equal =>
    outcome.finalRelation.runtime.heapBlock_not_reserved finalLookup
      (by rw [equal]; exact outcome.finalRelation.localBlock outcome.destinationLookup)
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← (Memory.assignLocation_agreesAt_of_ne different outcome.assignment).load]
    exact count
  · rw [Memory.validAccess_assignLocation outcome.assignment]
    exact writable

/--
After a `let` call outcome from `sourceState` whose call memory preserves every block of the
calling memory and whose source evaluation leaves the heap unchanged, `CountsReady headroom`
holds at the evaluated state with the destination written, in the later world and the final
memory: `CountsReady.preserveTarget` carries the counts through the call, whose memory preserves
every block, and `countsReady_of_callMemory` through the store of the result.
-/
theorem LetCallOutcome.countsReady
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {sourceResult : Runtime.Value}
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    (preservation : initialMemory.PreservesExistingBlocks outcome.callMemory)
    {headroom : Nat}
    (counts : CountsReady headroom allocation sourceState initialMemory)
    (heap_eq : evaluatedState.heap = sourceState.heap) :
    CountsReady headroom outcome.laterAllocation
      (evaluatedState.write declaration.fvarId sourceResult) outcome.finalMemory :=
  outcome.countsReady_of_callMemory fun address object lookup =>
    counts.preserveTarget outcome.initialRelation.runtime outcome.allocationExtension
      preservation address object (heap_eq ▸ lookup)

namespace LocatedEntryRelation

/--
`LocatedRecursiveWith.projectionLet` with counts and a source-state fact: a `let y := x.i` (`oproj`)
whose result type is an object type extends a `FactLocatedRecursive` simulation of its continuation
at headroom `headroom` and fact `nextFact` to the `let` at the same headroom and the fact `fact`,
when `transport` gives `nextFact` after the projection and the write of `y` from `fact` before it.
The counts carry over by `LetCallOutcome.countsReady`.
-/
theorem projectionLetFactRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read objectId = some object →
          LeanCodegen.Runtime.ObjectProjection index object source source result →
          nextFact (source.write declaration.fvarId result))
    (nextRecursive :
      FactLocatedRecursive program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult headroom nextFact next) :
    FactLocatedRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult headroom fact (.let declaration next) := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    counts holds sourceTyped rootExtension sourceExecution
  exact projectionLetSimulation certificate composites_eq functionNames compatibility valueShape
    objectType located sourceTyped sourceExecution
    fun outcome sourceRead projection _ preservation childLocated childTyped nextExecution =>
      nextRecursive childLocated (outcome.countsReady preservation counts rfl)
        (transport holds sourceRead projection) childTyped
        (rootExtension.trans outcome.allocationExtension) nextExecution

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
