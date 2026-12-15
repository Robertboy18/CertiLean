/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.ScalarRecursive
import CertiLean.Simulation.Concrete.Layers.Includes
import CertiLean.Simulation.Concrete.Let.Box

/-!
# Scalar boxing in recursive generated-body simulations

`LocatedEntryRelation.boxLetRecursive` extends a recursive
simulation (`DataLocatedRecursive readback`) of a continuation `next` to
`let x := box y; next`, for each of the seven scalar types the emitter boxes,
under any runtime `runtime` that includes the specialized-boxing layer
(`ScalarBoxingRuntimeLayer.Includes`). When `readback` is `true` the type is
one of the three scalar types whose box is a tagged word (`taggedBoxType?`:
`UInt8`, `UInt16` and `UInt32`). These boxes leave the source state unchanged
(`state_eq_of_taggedBoxType`), so the scalar readback relation
`EmbeddedConstructorScalarHeapRelation` survives the helper call and the
assignment of the destination local. The four allocating boxes (`UInt64`,
`USize`, `Float`, `Float32`) build a constructor object whose scalar area the
relation would have to read back, which needs the helper's memory effect on
the fresh block; they are covered only when `readback` is `false`.  The
emitted statement calls the
selected `lean_box*` helper into a fresh temporary and assigns it to the
destination local; its execution is
`ScalarBoxingExecution`, run under the statement continuation
by `ScalarBoxingAssignmentExecution.targetStepsAt`.  The located entry is
unframed: no complete-program frame is needed.

The helper rules are stated at the fixed runtime
`ScalarBoxingRuntimeLayer.extend base`.  `LocatedEntryRelation.boxLetSimulation`
proves the step there for every result relation, given a simulation of `next`
after the step; `boxLetRecursive` and the framed `boxLetFramedRecursive`
instantiate it.  `boxLetRecursive` transports it to `runtime`,
using `ScalarBoxingRuntimeLayer.extend runtime = runtime` (`extend_eq_of_includes`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A `let` of a box is never selected as a self tail call. -/
theorem isTailCall_let_box
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (value : declaration.value = .box sourceType valueId) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

/--
`taggedBoxType? type` holds for the scalar types whose box is the tagged word
of the value and allocates nothing: `UInt8`, `UInt16` and `UInt32`.
-/
def taggedBoxType? : Expr → Bool
  | ImpureType.uint8
  | ImpureType.uint16
  | ImpureType.uint32 => true
  | _ => false

/-- Boxing a scalar of a tagged-box type leaves the source state unchanged. -/
theorem state_eq_of_taggedBoxType
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {type : Correspondence.ScalarBoxingType}
    {input : CertiLean.Runtime.Value}
    {state evaluated : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (tagged : taggedBoxType? type.expr = true)
    (evaluation :
      CertiLean.Runtime.BoxEvaluation byteOrder type.expr input state
        evaluated value) :
    evaluated = state := by
  generalize typeExpr : type.expr = expr at evaluation tagged
  cases evaluation <;> first | rfl | exact absurd tagged (by decide)

namespace SourceStateTyped

/--
Concrete boxing keeps every local read, and writing its object result to a
local emitted at the object-pointer type preserves typing.
-/
theorem afterBox
    {directContext : Direct.Context}
    {sourceState evaluatedState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {sourceType resultType : Expr}
    {sourceValue sourceResult : Runtime.Value}
    {fvarId : FVarId}
    {name : String}
    {surfaceType : Surface.CType}
    (box :
      Runtime.BoxEvaluation .little sourceType sourceValue sourceState
        evaluatedState sourceResult)
    (localEmission :
      directContext.local fvarId = .ok (.local name surfaceType))
    (typeEmission : Direct.ofImpureType resultType = .ok surfaceType)
    (objectEmission :
      Direct.ofImpureType resultType = .ok Surface.CType.leanObjectPointer) :
    SourceStateTyped directContext
      (evaluatedState.write fvarId sourceResult) := by
  cases box with
  | uint8 =>
      exact typed.writeEmitted localEmission typeEmission
        (.tagged _ _ objectEmission)
  | uint16 =>
      exact typed.writeEmitted localEmission typeEmission
        (.tagged _ _ objectEmission)
  | uint32 =>
      exact typed.writeEmitted localEmission typeEmission
        (.tagged _ _ objectEmission)
  | uint64 =>
      exact writeEmitted (ofReads typed fun _ => rfl) localEmission
        typeEmission (.heap _ _ objectEmission)
  | usize =>
      exact writeEmitted (ofReads typed fun _ => rfl) localEmission
        typeEmission (.heap _ _ objectEmission)
  | float =>
      exact writeEmitted (ofReads typed fun _ => rfl) localEmission
        typeEmission (.heap _ _ objectEmission)
  | float32 =>
      exact writeEmitted (ofReads typed fun _ => rfl) localEmission
        typeEmission (.heap _ _ objectEmission)

end SourceStateTyped

namespace LocatedEntryRelation

/--
The `box` let step for every result relation: a `let x := box y`, for each of the seven scalar
types the emitter boxes, from a located entry of the `let` followed by the Clight statements
`clightTail`, with lexical entries anchored at `root`, at the runtime
`ScalarBoxingRuntimeLayer.extend base`, a source state typed by `directContext` and a source
execution of the `let`, has a recursive generated-body simulation followed by `clightTail` under
`resultRelation` and `executionContinuation` when its continuation `next` has one after the step
(`nextSimulation`).
`nextSimulation` receives the scalar-boxing execution of the step (`ScalarBoxingExecution`: the
source step, the box evaluation at the selected type `type`, the call of the selected `lean_box*`
helper and the assignment of its result to the destination local), the equation
`type.expr = sourceType`, the located entry of `next`, the typed written source state and the
execution of `next`. `scalarBoxHeader` gives the header certificate of the helper of each boxed
type, `checkedProgramInput` the checked program and `functionNames` the function's emitted
names; `boxingRefinement` states that every box step of the primitive set is a concrete box step.
-/
theorem boxLetSimulation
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (ScalarBoxingRuntimeLayer.extend base)) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (ScalarBoxingRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (located :
      LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend base) projectionIds
        directContext lowered.function lowered.stringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.let declaration next) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ {type : Correspondence.ScalarBoxingType}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        {fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
            (boxClightResult LP64ClightContext.context type)}
        {evaluatedState : Runtime.State} {sourceInput value : Runtime.Value}
        {read :
          AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend base)
            directContext loweringState targetLocals targetTemps allocation targetMemory
            valueId sourceInput}
        (execution :
          ScalarBoxingExecution base program primitives type (scalarBoxHeader type)
            projectionIds lowered.function executionContinuation targetLocals targetTemps
            allocation sourceState evaluatedState targetMemory destination fresh valueId
            sourceInput value read),
        type.expr = sourceType →
        LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend base) projectionIds
          directContext lowered.function lowered.stringTable functionContinuation
          fresh.finalState targetLocals
          (targetTemps.set fresh.identifier
            execution.targetExecution.runtimeOutcome.resultValue)
          execution.targetExecution.runtimeOutcome.laterAllocation
          execution.targetExecution.finalMemory sourceJoins
          (evaluatedState.write declaration.fvarId value) next clightTail root →
        SourceStateTyped directContext (evaluatedState.write declaration.fvarId value) →
        Exec (Runtime.model primitives) sourceJoins
          (evaluatedState.write declaration.fvarId value) next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context fresh.finalState
            (Clight1FunctionEntry program (ScalarBoxingRuntimeLayer.extend base))
            lowered.function executionContinuation targetLocals
            (targetTemps.set fresh.identifier
              execution.targetExecution.runtimeOutcome.resultValue)
            execution.targetExecution.finalMemory sourceJoins
            (evaluatedState.write declaration.fvarId value) next sourceResult clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState
        (Clight1FunctionEntry program (ScalarBoxingRuntimeLayer.extend base))
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_box valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        certified.program targetMemory := by
    rw [← checkedProgramInput]
    exact
      globalEnvironment program (ScalarBoxingRuntimeLayer.extend base)
        targetMemory
  obtain ⟨type, type_eq, _, _, destination, fresh, read, ⟨execution⟩⟩ :=
    located.boxLetExecution (executionContinuation := executionContinuation) scalarBoxHeader
      sourceTyped valueShape valueStep boxingRefinement littleEndian notTail
      fun type header =>
        Clight1.ScalarBoxingExecution.resolvedBoxTarget_of_function_entry
          (temps := targetTemps) certified type header globalLaws
          (functionClassification program (ScalarBoxingRuntimeLayer.extend base))
          located.entry.invariant.localEntry.functionAllocation
          (functionNames.runtimeIdentifierAbsent type.boxOperation
            (Clight1.ScalarBoxing.boxIdentifier type header)
            (ScalarBoxingFunctionNames.boxGeneratedNameSeparation type)
            (Clight1.ScalarBoxing.boxIdentifier_eq type header))
  have objectEmission :
      Direct.ofImpureType declaration.type =
        .ok Surface.CType.leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type execution.objectType
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    sourceTyped.afterBox execution.concreteEvaluation destination.localEmission
      destination.typeEmission objectEmission
  obtain ⟨child⟩ :=
    nextSimulation execution type_eq (located.afterScalarBoxing notTail execution)
      childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    execution.targetExecution.targetStepsAt execution.concreteEvaluation
      destination.generatedLocal.kind
      (letObjectDestinationType destination execution.objectType)
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail execution.lowering.prefixEmission
        child.simulation.emission)
      execution.lowering.statementLowering steps
      (by simp [scalarBoxingClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
A `let` of `box y`, for each of the seven scalar types the emitter boxes,
extends a `DataLocatedRecursive readback` simulation of its continuation code
to the `let`, under the same execution continuation, for any runtime that
includes the specialized-boxing layer; when `readback` is `true` the type is
one whose box is a tagged word (`tagged`, `taggedBoxType?`: `UInt8`,
`UInt16`, `UInt32`).  The step calls the selected `lean_box*` helper and
assigns its result to the destination local.  `scalarBoxHeader` gives the
header certificate of the helper of each boxed type, `checkedProgramInput`
the checked program and `functionNames`
the function's emitted names, as in
`ScalarBoxingProgramEnvironment`; `boxingRefinement`
states that every box step of the primitive set is a concrete box step.
-/
theorem boxLetRecursive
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
    {readback : Bool}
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
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (tagged : readback = true → taggedBoxType? sourceType = true)
    (nextRecursive :
      DataLocatedRecursive readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult next) :
    DataLocatedRecursive readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (.let declaration next) := by
  have runtime_eq := ScalarBoxingRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals functionNames
    nextRecursive loweringState targetTemps allocation targetMemory sourceState
    located scalars sourceTyped rootExtension sourceExecution
  exact
    boxLetSimulation (certified := certified) scalarBoxHeader checkedProgramInput
      functionNames boxingRefinement littleEndian valueShape located sourceTyped
      sourceExecution fun execution typeExpr childLocated childTyped nextExecution =>
        nextRecursive childLocated
          (fun readback_eq => by
            obtain rfl :=
              (state_eq_of_taggedBoxType (by rw [typeExpr]; exact tagged readback_eq)
                execution.concreteEvaluation).symm
            change EmbeddedConstructorScalarHeapRelation _ sourceState.heap _
            exact
              EmbeddedConstructorScalarHeapRelation.callAssignLocal
                (scalars readback_eq) located.entry.invariant.state.runtime
                execution.targetExecution.runtimeOutcome.allocationExtension
                execution.targetExecution.runtimeOutcome.preservation
                ⟨_, _, execution.targetExecution.destinationLookup⟩
                execution.targetExecution.assignment)
          childTyped (rootExtension.trans execution.targetExecution.allocationExtension)
          nextExecution

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
