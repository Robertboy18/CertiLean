/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ApplicationLet
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Simulation.Concrete.Heap.Unbox

/-!
# Scalar unboxes between closure applications

`LocatedEntryRelation.closureUnboxLetRecursive`: a `let y := unbox x` at a `ScalarUnbox` type
(`UInt8`, `UInt16`, `UInt32`), at the projection identifiers of the generated-main inline header,
followed by a body with a `ClosureCountedRecursive` simulation, has one too. A closure that returns
a `Bool` returns it boxed, and the body unboxes it to `UInt8` before it branches on it; this is
that step. The step is `LocatedEntryRelation.countedUnboxLetRecursiveWith` (`Heap/Unbox.lean`) at
the further entry premise of `ClosureCountedRecursive`; the closure blocks carry over
(`EmbeddedClosureHeapRelation.afterHeapKeepingCall`): the runtime call keeps every existing
block, the source heap is unchanged and the assignment to the destination local changes no block
of a source object. `LocatedEntryRelation.closureUnboxLetRecursiveWith` is the same step at
further entry premises `extra` (`ClosureCountedRecursiveWith`) that survive a block-preserving
call and a local assignment (`KeepsLetAssign`); `closureUnboxLetRecursive` is its case at
`extra := []`. The results hold for every program, runtime, primitives and code map and are
operational refinement statements (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
The closure blocks after a `let` whose generated statement is a runtime call that keeps every
existing block and whose source step leaves the heap unchanged: if `code` relates the closure
objects of the source heap to their blocks in `targetMemory` (`EmbeddedClosureHeapRelation`),
then it relates the closure objects of the written source state to their blocks in the final
memory of every `LetCallOutcome` of the `let` whose call memory preserves every existing block.
-/
theorem EmbeddedClosureHeapRelation.afterHeapKeepingCall
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {targetMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
    {value : Runtime.Value}
    {code : Name → Value}
    (relation :
      GeneratedFunctionStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites targetLocals allocation sourceState targetMemory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
    (outcome :
      LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        targetLocals allocation sourceState sourceState targetMemory destination value)
    (preservation : targetMemory.PreservesExistingBlocks outcome.callMemory) :
    EmbeddedClosureHeapRelation outcome.laterAllocation.embedding code
      (sourceState.write declaration.fvarId value).heap outcome.finalMemory := by
  rw [CertiLean.Runtime.State.write_heap]
  exact
    (closures.transport (fun _ _ lookup => relation.runtime.heapAddressBelow lookup)
        outcome.allocationExtension preservation).ofAgreesAt
      (Memory.nextBlock_assignLocation outcome.assignment)
      (fun address object lookup =>
        Memory.assignLocation_agreesAt_of_ne
          (fun same =>
            outcome.finalRelation.runtime.avoidsReserved address
              (outcome.finalRelation.runtime.heapAddressBelow (object := object)
                (by rw [CertiLean.Runtime.State.write_heap]; exact lookup))
              ⟨_, _, by
                rw [same]
                exact outcome.destinationLookup⟩)
          outcome.assignment)

namespace LocatedEntryRelation

/--
**A scalar unbox in front of closure applications, at further entry premises.** A
`let y := unbox x` at a `ScalarUnbox` type (`declarationType`, `valueShape`), followed by a body
with a closure simulation at the fact `nextFact` and the further entry premises `extra`
(`ClosureCountedRecursiveWith`), has one at every fact `fact` for which `transport` gives
`nextFact` after the source step of the `let`, and at the same premises, at the projection
identifiers of the generated-main inline header, when every member of `extra` survives a `let` run
as a call that preserves every existing block and the assignment of a local block (`letAssigns`,
`KeepsLetAssign`). The step is `countedUnboxLetRecursiveWith` at the bundle
`ClosureHeapAnd code extra` (`ClosureCountedRecursiveWith.iff_bundled`); the closure blocks carry
over (`EmbeddedClosureHeapRelation.afterHeapKeepingCall`).
-/
theorem closureUnboxLetRecursiveWith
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
    {code : Name → Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {type : Expr} {surface : Surface.CType} {destinationClightType : Clight.CType}
    (scalar : ScalarUnbox type surface destinationClightType)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = type)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source : Runtime.State} {result : Runtime.Value},
        fact source →
          EvalLet (Runtime.model primitives) source declaration.type declaration.value source
            result →
          nextFact (source.write declaration.fvarId result))
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact extra next) :
    ClosureCountedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra
      (.let declaration next) :=
  ClosureCountedRecursiveWith.iff_bundled.mpr <|
    countedUnboxLetRecursiveWith certificate functionNames boxing scalar valueShape
      declarationType (extra := ClosureHeapAnd code extra) transport
      (fun located outcome preservation held =>
        ⟨EmbeddedClosureHeapRelation.afterHeapKeepingCall located.entry.invariant.state held.1
            outcome preservation,
          fun premise member =>
            letAssigns premise member outcome.initialRelation.runtime
              outcome.finalRelation.runtime (CertiLean.Runtime.State.write_heap _ _ _)
              outcome.allocationExtension preservation outcome.destinationLookup
              outcome.assignment (held.2 premise member)⟩)
      (ClosureCountedRecursiveWith.iff_bundled.mp nextRecursive)

/--
**A scalar unbox in front of closure applications.** A `let y := unbox x` at a `ScalarUnbox` type
(`declarationType`, `valueShape`), followed by a body with a `ClosureCountedRecursive` simulation
at the fact `nextFact`, has one at every fact `fact` for which `transport` gives `nextFact` after
the source step of the `let`, at the projection identifiers of the generated-main inline header.
`certificate` gives the generated-main definitions of the program, `functionNames` the function's
emitted names, and `boxing` that the unbox field of `primitives` refines the concrete
`UnboxEvaluation`. The step is `countedUnboxLetRecursiveWith` at the closure heap relation; the
closure blocks carry over (`EmbeddedClosureHeapRelation.afterHeapKeepingCall`). It is
`closureUnboxLetRecursiveWith` at `extra := []`.
-/
theorem closureUnboxLetRecursive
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
    {code : Name → Value}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {type : Expr} {surface : Surface.CType} {destinationClightType : Clight.CType}
    (scalar : ScalarUnbox type surface destinationClightType)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = type)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source : Runtime.State} {result : Runtime.Value},
        fact source →
          EvalLet (Runtime.model primitives) source declaration.type declaration.value source
            result →
          nextFact (source.write declaration.fvarId result))
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact (.let declaration next) :=
  closureUnboxLetRecursiveWith certificate functionNames boxing scalar valueShape declarationType
    transport (fun _ => nofun) nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
