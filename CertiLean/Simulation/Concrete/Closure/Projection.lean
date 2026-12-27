/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ApplicationLet
public import CertiLean.Simulation.Concrete.Heap.Run

/-!
# Field projections in front of closure applications

* `ClosureCountedRecursiveWith.projectionLet`: a `let y := x.i` (`oproj`) with an
  object-represented destination, at the projection identifiers of the generated-main inline
  header, followed by a body with a closure simulation at the further entry premises `extra`
  (`ClosureCountedRecursiveWith`), has one at the same premises when every member of `extra`
  survives a `let` run as a call and the assignment of a local block (`KeepsLetAssign`).
* `LocatedEntryRelation.closureProjectionLetRecursive`: the same for `ClosureCountedRecursive`,
  its instance at `extra := []`.

The step is `projectionLetSimulation` (`Data/ProjLet.lean`) with the counts and the frame of
`countedProjectionLetRecursive` (`Heap/Run.lean`); the closure blocks carry over, since the call of
`lean_ctor_get` keeps every existing block (`EmbeddedClosureHeapRelation.transport`), the source
heap is unchanged and the assignment to the destination local changes no block of a source object
(`EmbeddedClosureHeapRelation.ofAgreesAt`, `Memory.assignLocation_agreesAt_of_ne`). The results
hold for every program, runtime, primitives, code map and list `extra` with that law, and are
operational refinement statements (compiler IR → C refinement).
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
**A field projection in the closure simulations at further entry premises.** A `let y := x.i`
(`oproj`) whose result type is an object type, followed by a body with a closure simulation at the
fact `nextFact` and the further entry premises `extra` (`ClosureCountedRecursiveWith`), has one at
every fact `fact` for which `transport` gives `nextFact` after the projection and the write of
`y`, and at the same premises, at the projection identifiers of the generated-main inline header,
when every member of `extra` survives a `let` run as a call that preserves every existing block
and the assignment of a local block (`keeps`, `KeepsLetAssign`). The closure blocks carry over:
the call of `lean_ctor_get` preserves every existing block
(`EmbeddedClosureHeapRelation.transport`), the source step writes only the local `y`, and the
assignment to the destination local changes no block of a source object, since the embedding
avoids the local blocks (`EmbeddedClosureHeapRelation.ofAgreesAt`).
-/
theorem ClosureCountedRecursiveWith.projectionLet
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
          CertiLean.Runtime.ObjectProjection index object source source result →
          nextFact (source.write declaration.fvarId result))
    (keeps : ∀ premise ∈ extra, KeepsLetAssign premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact extra next) :
    ClosureCountedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  have counts : CountsReady headroom allocation sourceState targetMemory :=
    held _ (List.mem_cons.mpr (.inl rfl))
  have holds : fact sourceState :=
    held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  have closures :
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory :=
    held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))
  intro sourceTyped rootExtension rootFrame sourceExecution
  exact LocatedEntryRelation.projectionLetSimulation certificate composites_eq functionNames
    compatibility valueShape objectType located sourceTyped sourceExecution
    fun outcome sourceRead projection _ preservation childLocated childTyped nextExecution =>
      withEntryPremises_iff.mp
        (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated)
        (fun premise member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact outcome.countsReady preservation counts rfl
          rcases List.mem_cons.mp member with rfl | member
          · exact transport holds sourceRead projection
          rcases List.mem_cons.mp member with rfl | member
          · show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact
              (closures.transport
                  (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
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
          · exact keeps premise member outcome.initialRelation.runtime
              outcome.finalRelation.runtime rfl outcome.allocationExtension preservation
              outcome.destinationLookup outcome.assignment
              (held premise (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
                (List.mem_cons.mpr (.inr member))))))))
        childTyped (rootExtension.trans outcome.allocationExtension)
        ((rootFrame.trans
            (preservation.preservesReservedBlocks fun block member =>
              rootFrame.validBlock (reservedValid block member))).assignLocation
          (assignedMemory := outcome.finalMemory)
          (localsUnreserved outcome.destinationLookup) outcome.assignment)
        nextExecution

namespace LocatedEntryRelation

/--
**A field projection in front of closure applications.** `countedProjectionLetRecursive` at the
further entry premise of `ClosureCountedRecursive`: a `let y := x.i` (`oproj`) whose result type
is an object type, followed by a body with a `ClosureCountedRecursive` simulation at the fact
`nextFact`, has one at every fact `fact` for which `transport` gives `nextFact` after the
projection and the write of `y`, at the projection identifiers of the generated-main inline
header. It is `ClosureCountedRecursiveWith.projectionLet` at no further entry premise.
-/
theorem closureProjectionLetRecursive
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
          CertiLean.Runtime.ObjectProjection index object source source result →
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
  ClosureCountedRecursiveWith.projectionLet certificate composites_eq functionNames compatibility
    valueShape objectType transport (fun _ member => nomatch member) nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
