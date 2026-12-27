/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.Simulation.Contract.Call

/-!
# The tagged box `let` of the contract routes

`LocatedRecursiveWith.taggedBoxLet_at`: a `let x := box y` of `UInt8`, `UInt16` or `UInt32`, whose
box is the tagged word of the value (`taggedBoxType?`), extends a recursive simulation of its
continuation at every entry premise `good` whose laws across a step that keeps every existing block
(`preserve`) and across the store of a local (`write`) are premises. The contract route
(`CalleeBodyReadyWith.framedLocatedRecursive_at`, Simulation/Contract/Route.lean) takes it at the laws
of `TieKeeps`, and the route with count steps (`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn`,
Simulation/Contract/Counted.lean) at the entry premise `WithCounts 0 good` with the laws at the counts.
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
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

namespace LocatedRecursiveWith

/-- A scalar box keeps the caller invariant. The source may allocate a fresh
constructor for a wide scalar. Existing blocks stay unchanged in both cases. -/
def KeepsBox (ids : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (heap : Bool) : Prop :=
  ∀ ⦃type : Correspondence.ScalarBoxingType⦄ ⦃input result : CertiLean.Runtime.Value⦄
    ⦃reserved : Block → Prop⦄ ⦃before after : BlockAllocation⦄
    ⦃s t : CertiLean.Runtime.State⦄ ⦃m m' : Memory.State⦄,
    (taggedBoxType? type.expr || heap) = true →
    CertiLean.Runtime.BoxEvaluation .little type.expr input s t result →
    good before s m → AllocationStateRelation ids reserved before s m →
    before.Extends after → m.PreservesExistingBlocks m' → good after t m'

/-- A tagged box never changes the source heap. -/
theorem KeepsBox.tagged {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        good allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          good laterAllocation state laterMemory) : KeepsBox projectionIds good false := by
  intro type input result reserved before after s t m m' accepted step tied rel ext same
  have eq := state_eq_of_taggedBoxType (by simpa using accepted) step
  exact eq.symm ▸ preserve tied rel ext same

/-- The scalar boxing simulation transports an entry premise through the
runtime call and the subsequent store of the local variable, before every Clight tail and at every
lexical root. -/
theorem boxStep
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
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant nextInvariant : Option (CertiLean.Runtime.State → Prop)}
    {heap : Bool}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (preserve : KeepsBox projectionIds good heap)
    (write :
      ∀ ⦃composites assignedComposites : CompositeEnvironment⦄
        ⦃locals : ClightSemantics.LocalEnvironmentData Block⦄ ⦃allocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄
        ⦃fvarId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄ ⦃identifier : Clight.Ident⦄
        ⦃block : Block⦄ ⦃localType assignedType : Clight.CType⦄ ⦃offset : Offset⦄
        ⦃bitfield : Bitfield⦄ ⦃assigned : Value⦄,
        good allocation state memory →
          GeneratedFunctionStateRelation projectionIds composites locals allocation
            (state.write fvarId value) laterMemory →
          locals identifier = some (block, localType) →
          Memory.assignLocation assignedComposites assignedType memory block offset bitfield
              assigned = some laterMemory →
          good allocation (state.write fvarId value) laterMemory)
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (allowed : (taggedBoxType? sourceType || heap) = true)
    (letSteps :
      ∀ ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((CertiLean.Runtime.model primitives).write evaluatedState declaration.fvarId
                value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) nextInvariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        [good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root [good] := by
  have runtime_eq := ScalarBoxingRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  exact LocatedRecursiveWith.intro_entryPremise
    fun premises located tied typed holds rootExtension preserved execution =>
      LocatedEntryRelation.boxLetSimulation (certified := certified) scalarBoxHeader
        checkedProgramInput functionNames boxingRefinement littleEndian valueShape located typed
        execution fun boxExecution type_eq childLocated childTyped nextExecution => by
          have childHolds := letSteps holds boxExecution.sourceEvaluation
          exact nextRecursive.elim_entryPremise premises childLocated
            (write
              (preserve (by rw [type_eq]; exact allowed) boxExecution.concreteEvaluation
                tied located.entry.invariant.state.runtime
                boxExecution.targetExecution.runtimeOutcome.allocationExtension
                boxExecution.targetExecution.runtimeOutcome.preservation)
              boxExecution.targetExecution.finalRelation
              boxExecution.targetExecution.destinationLookup
              boxExecution.targetExecution.assignment)
            childTyped childHolds
            (rootExtension.trans boxExecution.targetExecution.runtimeOutcome.allocationExtension)
            ((preserved.existing premises
                boxExecution.targetExecution.runtimeOutcome.preservation).assignLocation
              premises boxExecution.targetExecution.destinationLookup
              boxExecution.targetExecution.assignment)
            nextExecution


/--
`taggedBoxLet_at` from one source fact to another: at its premises other than `preserves`, with the
fact `invariant` at the `let` and the fact `nextInvariant` at its continuation, when every
evaluation of the value of the `let` from a source state of `invariant`, followed by the write of
the destination, ends in a source state of `nextInvariant` (`letSteps`), a recursive simulation of
the continuation at `nextInvariant` extends to the `let` at `invariant`. `taggedBoxLet_at` is its
instance `nextInvariant := invariant`, with `letSteps` from `LetPreservesWith.holds`.
-/
theorem taggedBoxLetStep_at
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
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant nextInvariant : Option (CertiLean.Runtime.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        good allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          good laterAllocation state laterMemory)
    (write :
      ∀ ⦃composites assignedComposites : CompositeEnvironment⦄
        ⦃locals : ClightSemantics.LocalEnvironmentData Block⦄ ⦃allocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄
        ⦃fvarId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄ ⦃identifier : Clight.Ident⦄
        ⦃block : Block⦄ ⦃localType assignedType : Clight.CType⦄ ⦃offset : Offset⦄
        ⦃bitfield : Bitfield⦄ ⦃assigned : Value⦄,
        good allocation state memory →
          GeneratedFunctionStateRelation projectionIds composites locals allocation
            (state.write fvarId value) laterMemory →
          locals identifier = some (block, localType) →
          Memory.assignLocation assignedComposites assignedType memory block offset bitfield
              assigned = some laterMemory →
          good allocation (state.write fvarId value) laterMemory)
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (tagged : taggedBoxType? sourceType = true)
    (letSteps :
      ∀ ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((CertiLean.Runtime.model primitives).write evaluatedState declaration.fvarId
                value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) nextInvariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        [good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root [good] :=
  boxStep (certified := certified) (KeepsBox.tagged preserve) write includes scalarBoxHeader
    checkedProgramInput functionNames boxingRefinement littleEndian valueShape
    (by simpa using tagged) letSteps nextRecursive

/--
**A tagged box `let` at an entry premise kept by the steps that keep the source state.** A `let x :=
box y` of a scalar type whose box is the tagged word of the value (`taggedBoxType?`: `UInt8`,
`UInt16`, `UInt32`) extends a recursive simulation of its continuation `next` at the root frame
`⟨reserved, rootMemory, returnType⟩`, every source invariant that the `let` keeps (`preserves`)
and the entry premise `good`, at every result relation, to the `let`, for every runtime that
includes the scalar-boxing layer (`includes`). The step is `LocatedEntryRelation.boxLetSimulation`:
the source state is unchanged (`state_eq_of_taggedBoxType`), the call of the `lean_box*` helper
keeps every existing block (`preserve`, the law `TieKeeps.preserve`) and the store of the result
assigns a local block (`write`, the law `TieKeeps.write`). The laws are premises, so that the
instance at the counts (`TieSteps.preserveCounts`, `TieSteps.writeCounts`) is the same lemma.
It is `taggedBoxLetStep_at` at `nextInvariant := invariant`.
-/
theorem taggedBoxLet_at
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
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        good allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          good laterAllocation state laterMemory)
    (write :
      ∀ ⦃composites assignedComposites : CompositeEnvironment⦄
        ⦃locals : ClightSemantics.LocalEnvironmentData Block⦄ ⦃allocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄
        ⦃fvarId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄ ⦃identifier : Clight.Ident⦄
        ⦃block : Block⦄ ⦃localType assignedType : Clight.CType⦄ ⦃offset : Offset⦄
        ⦃bitfield : Bitfield⦄ ⦃assigned : Value⦄,
        good allocation state memory →
          GeneratedFunctionStateRelation projectionIds composites locals allocation
            (state.write fvarId value) laterMemory →
          locals identifier = some (block, localType) →
          Memory.assignLocation assignedComposites assignedType memory block offset bitfield
              assigned = some laterMemory →
          good allocation (state.write fvarId value) laterMemory)
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (tagged : taggedBoxType? sourceType = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
        [good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      [] none [good] :=
  taggedBoxLetStep_at preserve write includes scalarBoxHeader checkedProgramInput functionNames
    boxingRefinement littleEndian valueShape tagged
    (fun _ _ _ holds step => preserves.holds holds step) nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
