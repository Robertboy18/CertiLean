/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Let.ObjectLiteral
import LeanCodegen.Simulation.Concrete.Layers

/-!
# Concrete large naturals

The `lean_cstr_to_nat` let on the concrete model: the argument and call outcomes,
the assignment, the exact execution and its object-literal facts
(`CstrNaturalLetExecution.toObjectLiteral`, through which Let/ObjectLiteral.lean
advances the recursive relation and entry), and the edge.
-/

/-!
## World-indexed outcome of `lean_cstr_to_nat`

This module composes the exact source literal evaluation with the concrete
decimal-natural runtime layer. It covers both representation regions reached
by the generated C call:

* a decimal value below `2^63` returns the exact tagged word without changing
  either state; and
* a decimal value at least `2^63` allocates one source MPZ and one target block,
  extends the block world, and returns related object pointers.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

/--
Source/target result of one exact generated decimal-natural call.
-/
structure CstrToNatOutcome
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    (pointerValue : Value)
    (value : Nat)
    (sourceValue : Runtime.Value) : Type where
  laterAllocation : BlockAllocation
  finalMemory : Memory.State
  resultValue : Value
  externalCall :
    (CstrToNatRuntimeLayer.extend base).externalCall
      (LiteralCallExecution.cstrExternal LP64ClightContext.context)
      [pointerValue] initialMemory base.emptyTrace resultValue finalMemory
  allocationExtension :
    allocation.Extends laterAllocation
  preservation :
    initialMemory.PreservesExistingBlocks finalMemory
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation evaluatedState finalMemory
  valueRelated :
    laterAllocation.ValueRelation sourceValue resultValue
  branch :
    (value < Runtime.smallNatBound RuntimeLimits.lean64 ∧
      laterAllocation = allocation ∧
      finalMemory = initialMemory ∧
      resultValue = .long (taggedWord value)) ∨
    (Runtime.smallNatBound RuntimeLimits.lean64 ≤ value ∧
      laterAllocation = allocation.extend ∧
      resultValue = .pointer initialMemory.nextBlock Offset.zero ∧
      ObjectAllocationMemory initialMemory finalMemory)

namespace CstrToNatOutcome

/--
Execute `lean_cstr_to_nat` from an exact generated decimal argument and a
world-related source state.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {pointerValue : Value}
    {value : Nat}
    {sourceValue : Runtime.Value}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (argumentMemory :
      LiteralStringArgumentMemory initialMemory pointerValue (toString value))
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
        sourceState evaluatedState sourceValue) :
    Nonempty
      (CstrToNatOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory pointerValue value
        sourceValue) := by
  cases evaluation with
  | natImmediate small =>
      exact ⟨{
        laterAllocation := allocation
        finalMemory := initialMemory
        resultValue := .long (taggedWord value)
        externalCall :=
          CstrToNatRuntimeLayer.immediate_external argumentMemory small
        allocationExtension := BlockAllocation.Extends.refl allocation
        preservation :=
          Memory.State.PreservesExistingBlocks.refl initialMemory
        finalRelation := relation
        valueRelated := {
          representation := .tagged value small
          allocated := trivial
        }
        branch := Or.inl ⟨small, rfl, rfl, rfl⟩
      }⟩
  | natMPZ large =>
      obtain ⟨finalMemory, transition⟩ :=
        ObjectAllocationMemory.exists_transition initialMemory
      have paired :=
        relation.allocateMPZ value transition
      exact ⟨{
        laterAllocation := allocation.extend
        finalMemory := finalMemory
        resultValue := .pointer initialMemory.nextBlock Offset.zero
        externalCall :=
          CstrToNatRuntimeLayer.mpz_external argumentMemory large transition
        allocationExtension := allocation.extend_extends
        preservation := transition.preservesExistingBlocks
        finalRelation := paired.1
        valueRelated := paired.2
        branch := Or.inr ⟨large, rfl, rfl, transition⟩
      }⟩

end CstrToNatOutcome

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Generated-argument outcome of `lean_cstr_to_nat`

This module connects the exact Clight argument emitted for a decimal natural
to the concrete `lean_cstr_to_nat` runtime outcome. The complete-program
memory baseline and exact generated-global membership recover the immutable
NUL-terminated decimal bytes behind the evaluated pointer.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

namespace CstrToNatOutcome

/--
Execute `lean_cstr_to_nat` from the exact generated Clight argument and the
complete program memory that contains its registered decimal string.
-/
theorem executeGeneratedArgument
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {value : Nat}
    {identifier : Clight.Ident}
    {sourceValue : Runtime.Value}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (argument :
      LiteralCallExecution.CstrArgumentExecution
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context locals temps initialMemory
        (toString value) identifier)
    (baseline :
      Global.ProgramMemoryBaseline program.input initialMemory)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context identifier
          (toString value) ∈
        program.input.definitions)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
        sourceState evaluatedState sourceValue) :
    Nonempty
      (CstrToNatOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory argument.pointerValue value
        sourceValue) :=
  execute relation
    (literalStringArgumentMemory_of_address
        program (CstrToNatRuntimeLayer.extend base) LP64ClightContext.context
        baseline namesNodup member argument.localAbsent argument.pointer)
    evaluation

end CstrToNatOutcome

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed `lean_cstr_to_nat` assignment

This module executes the exact Clight statement generated for a decimal
natural call and stores the returned Lean object in its generated local. Both
the tagged and allocating runtime outcomes use the same object-pointer cast
and assignment proof.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Concrete execution of one generated `lean_cstr_to_nat` call followed
by assignment of its result to the exact generated let local.
-/
structure CstrToNatAssignmentExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (value : Nat)
    (registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState (toString value))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (sourceValue : Runtime.Value) : Type where
  block : Block
  callMemory : Memory.State
  finalMemory : Memory.State
  laterAllocation : BlockAllocation
  resultValue : Value
  target :
    LiteralCallExecution.ResolvedCstrTarget
      (clightModel program (CstrToNatRuntimeLayer.extend base))
      locals temps initialMemory LP64ClightContext.context header
  argument :
    LiteralCallExecution.CstrArgumentExecution
      (clightModel program (CstrToNatRuntimeLayer.extend base))
      LP64ClightContext.context locals temps initialMemory
      (toString value) registration.identifier
  runtimeOutcome :
    CstrToNatOutcome base program projectionIds locals allocation
      sourceState evaluatedState initialMemory argument.pointerValue value
      sourceValue
  resultValue_eq :
    resultValue = runtimeOutcome.resultValue
  callMemory_eq :
    callMemory = runtimeOutcome.finalMemory
  later_eq :
    laterAllocation = runtimeOutcome.laterAllocation
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type callMemory block
      (clightModel program
        (CstrToNatRuntimeLayer.extend base)).zeroOffset
      (clightModel program
        (CstrToNatRuntimeLayer.extend base)).fullBitfield
      resultValue finalMemory
  targetSteps :
    ClightSemantics.Steps
      (clightModel program (CstrToNatRuntimeLayer.extend base))
      (Clight1FunctionEntry program (CstrToNatRuntimeLayer.extend base))
      (.executing caller
        (literalCallClightStatement destination
          (LiteralCallLowering.cstrFunctionExpression header)
          [LiteralStringLowering.clightExpr LP64ClightContext.context
            (toString value) registration.identifier]
          fresh)
        continuation locals temps initialMemory)
      [(clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace,
        base.emptyTrace,
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).emptyTrace]
      (.executing caller .skip continuation locals
        (temps.set fresh.identifier resultValue) finalMemory)
  allocationExtension :
    allocation.Extends laterAllocation
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation
      (evaluatedState.write declaration.fvarId sourceValue) finalMemory
  valueRelated :
    laterAllocation.ValueRelation sourceValue resultValue
  finalFrame :
    Global.ProgramLocalFrameBaseline program
      (CstrToNatRuntimeLayer.extend base) locals finalMemory

namespace CstrToNatAssignmentExecution

/--
The exact generated call and local assignment preserve both the world-indexed
source relation and the initialized complete-program memory below the local
frame.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {value : Nat}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState (toString value)}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {sourceValue : Runtime.Value}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (frame :
      Global.ProgramLocalFrameBaseline program
        (CstrToNatRuntimeLayer.extend base) locals initialMemory)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.CstrArgumentExecution
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context locals temps initialMemory
        (toString value) registration.identifier)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier (toString value) ∈
        program.input.definitions)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
        sourceState evaluatedState sourceValue)
    (destinationKind :
      destination.generatedLocal.binding.kind = .variable)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (CstrToNatAssignmentExecution base program header projectionIds
        caller continuation locals temps allocation sourceState evaluatedState
        initialMemory destination value registration fresh sourceValue) := by
  obtain ⟨runtimeOutcome⟩ :=
    CstrToNatOutcome.executeGeneratedArgument relation argument
      frame.toProgramMemoryBaseline namesNodup member evaluation
  have destinationByValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    runtimeOutcome.finalRelation.callerLocals.toStoresAvailable.scalar
      (value := runtimeOutcome.resultValue)
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type runtimeOutcome.finalMemory
        destinationBlock
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).zeroOffset
        (clightModel program
          (CstrToNatRuntimeLayer.extend base)).fullBitfield
        runtimeOutcome.resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have sourceValueObject : Runtime.Value.IsObject sourceValue := by
    cases evaluation <;> trivial
  have canonical :
      Scalar.CanonicalFor
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
        runtimeOutcome.resultValue := by
    exact
      runtimeOutcome.valueRelated.canonicalFor_objectPointer
        sourceValueObject _ _
  have castResult :
      (clightModel program
        (CstrToNatRuntimeLayer.extend base)).cast
          runtimeOutcome.resultValue
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          destination.generatedLocal.binding.type
          runtimeOutcome.finalMemory =
        some runtimeOutcome.resultValue := by
    rw [destinationType]
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have findFunction :
      (clightModel program
        (CstrToNatRuntimeLayer.extend base)).findFunction
          target.target.functionValue =
        some
          (.external
            (LiteralCallExecution.cstrExternal
              LP64ClightContext.context)
            [RuntimeHeaderClight.charPointerType
              LP64ClightContext.context]
            (RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context)
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq,
      LiteralCallExecution.cstrFundef_eq_external]
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destinationKind]
    rfl
  have call :
      ClightSemantics.CallResolution
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        locals temps initialMemory
        (LiteralCallLowering.cstrFunctionExpression header)
        [LiteralStringLowering.clightExpr LP64ClightContext.context
          (toString value) registration.identifier]
        [RuntimeHeaderClight.charPointerType LP64ClightContext.context]
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        Clight.defaultCallingConvention
        [argument.pointerValue]
        (.external (LiteralCallExecution.cstrExternal LP64ClightContext.context)
          [RuntimeHeaderClight.charPointerType LP64ClightContext.context]
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
          Clight.defaultCallingConvention) :=
    { functionValue := target.target.functionValue
      classify := by
        simpa [LiteralCallLowering.cstrFunctionExpression,
          LiteralCallLowering.cstrFunctionType,
          Clight.Expr.typeOf] using target.target.classify
      evaluateFunction := by
        simpa [LiteralCallLowering.cstrFunctionExpression,
          LiteralCallLowering.cstrFunctionType] using
          target.target.evaluateFunction
      evaluateArguments := argument.evaluates
      findFunction := findFunction
      functionType := rfl }
  have targetSteps :
      ClightSemantics.Steps
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        (Clight1FunctionEntry program (CstrToNatRuntimeLayer.extend base))
        (.executing caller
          (literalCallClightStatement destination
            (LiteralCallLowering.cstrFunctionExpression header)
            [LiteralStringLowering.clightExpr
              LP64ClightContext.context
              (toString value) registration.identifier]
            fresh)
          continuation locals temps initialMemory)
        [(clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace,
          base.emptyTrace,
          (clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (CstrToNatRuntimeLayer.extend base)).emptyTrace]
        (.executing caller .skip continuation locals
          (temps.set fresh.identifier runtimeOutcome.resultValue)
          finalMemory) := by
    simpa [literalCallClightStatement] using
      ClightSemantics.Steps.sequence_skip_external_call_result_assign
        (function := caller) (result := fresh.identifier)
        (left := ToClight.localExpr destination.generatedLocal.binding)
        (continuation := continuation)
        (memory' := runtimeOutcome.finalMemory) (memory'' := finalMemory)
        (resultValue := runtimeOutcome.resultValue)
        (converted := runtimeOutcome.resultValue)
        (trace := base.emptyTrace) (block := destinationBlock)
        (offset := (clightModel program
          (CstrToNatRuntimeLayer.extend base)).zeroOffset)
        (bitfield := (clightModel program
          (CstrToNatRuntimeLayer.extend base)).fullBitfield)
        call runtimeOutcome.externalCall
        (by
          simpa [ToClight.localExpr, destinationKind] using
            (ClightSemantics.EvalLValue.local
              (temps :=
                temps.set fresh.identifier runtimeOutcome.resultValue)
              (memory := runtimeOutcome.finalMemory)
              destinationLookup))
        (by
          rw [destinationExprType]
          exact castResult)
        (by
          simpa [ToClight.localExpr, destinationKind,
            Clight.Expr.typeOf, clightModel] using assignResult)
  have finalRelation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals runtimeOutcome.laterAllocation
        (evaluatedState.write declaration.fvarId sourceValue) finalMemory :=
    runtimeOutcome.finalRelation.writeAssignLocal destinationLookup
      declaration.fvarId sourceValue concreteAssignment
  have finalFrame :
      Global.ProgramLocalFrameBaseline program
        (CstrToNatRuntimeLayer.extend base) locals finalMemory :=
    (frame.preserve runtimeOutcome.preservation).assignLocal
      destinationLookup concreteAssignment
  exact ⟨{
    block := destinationBlock
    callMemory := runtimeOutcome.finalMemory
    finalMemory := finalMemory
    laterAllocation := runtimeOutcome.laterAllocation
    resultValue := runtimeOutcome.resultValue
    target := target
    argument := argument
    runtimeOutcome := runtimeOutcome
    resultValue_eq := rfl
    callMemory_eq := rfl
    later_eq := rfl
    destinationLookup := destinationLookup
    assignment := concreteAssignment
    targetSteps := targetSteps
    allocationExtension := runtimeOutcome.allocationExtension
    finalRelation := finalRelation
    valueRelated := runtimeOutcome.valueRelated
    finalFrame := finalFrame
  }⟩

end CstrToNatAssignmentExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of decimal naturals

This module joins the emitter's `lean_cstr_to_nat` branch to the
concrete external runtime layer. It retains the exact registered decimal
string, complete-program global, source literal evaluation, generated call,
destination assignment, allocation-world update, and local-frame baseline.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Source, lowering, concrete call, and target-assignment witness for
one natural emitted through `lean_cstr_to_nat`.
-/
structure CstrNaturalLetExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (sourceValue : Runtime.Value)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (value : Nat)
    (registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState (toString value))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)) : Type where
  lowering :
    NaturalCstrLiteralLowering
      header destination value registration fresh
  sourceEvaluation :
    EvalLet (Runtime.model primitives) sourceState declaration.type
      declaration.value evaluatedState sourceValue
  concreteEvaluation :
    Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
      sourceState evaluatedState sourceValue
  objectType :
    Direct.isObjectType declaration.type = true
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation sourceState initialMemory
  initialFrame :
    Global.ProgramLocalFrameBaseline program
      (CstrToNatRuntimeLayer.extend base) locals initialMemory
  targetExecution :
    CstrToNatAssignmentExecution base program header projectionIds
      caller continuation locals temps allocation sourceState evaluatedState
      initialMemory destination value registration fresh sourceValue

namespace CstrNaturalLetExecution

/--
The object-literal facts of one `lean_cstr_to_nat` let: its checked prefix,
the source evaluation (which returns an object in both representation regions
and changes no local), and the concrete call and assignment.
-/
def toObjectLiteral
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {value : Nat}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState (toString value)}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      CstrNaturalLetExecution base program primitives header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) :
    ObjectLiteralLetExecution program (CstrToNatRuntimeLayer.extend base)
      projectionIds locals temps allocation sourceState evaluatedState
      sourceValue initialMemory destination fresh where
  surfaceValue := naturalCstrSurfaceValue directContext value
  callFunction := LiteralCallLowering.cstrFunctionExpression header
  callArguments :=
    [LiteralStringLowering.clightExpr LP64ClightContext.context
      (toString value) registration.identifier]
  prefixEmission := execution.lowering.prefixEmission
  prefixLowering := execution.lowering.prefixLowering
  temporaryVariables := registration.finalVariables
  sourceValueIsObject := by
    cases execution.concreteEvaluation <;> trivial
  evaluatedRead_eq := by
    intro identifier
    cases execution.concreteEvaluation <;> rfl
  objectType := execution.objectType
  initialRelation := execution.initialRelation
  block := execution.targetExecution.block
  callMemory := execution.targetExecution.callMemory
  finalMemory := execution.targetExecution.finalMemory
  laterAllocation := execution.targetExecution.laterAllocation
  resultValue := execution.targetExecution.resultValue
  callPreservation := by
    rw [execution.targetExecution.callMemory_eq]
    exact execution.targetExecution.runtimeOutcome.preservation
  destinationLookup := execution.targetExecution.destinationLookup
  assignment := execution.targetExecution.assignment
  allocationExtension := execution.targetExecution.allocationExtension
  finalRelation := execution.targetExecution.finalRelation
  valueRelated := execution.targetExecution.valueRelated
  finalFrame := execution.targetExecution.finalFrame

end CstrNaturalLetExecution

/--
Assemble the cstr-natural edge from its checked lowering and
complete-program runtime evidence.
-/
theorem cstrNaturalLetExecution
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {value : Nat}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState (toString value)}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (lowering :
      NaturalCstrLiteralLowering
        header destination value registration fresh)
    (valueShape :
      declaration.value = .lit (.nat value))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (objectType :
      Direct.isObjectType declaration.type = true)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (frame :
      Global.ProgramLocalFrameBaseline program
        (CstrToNatRuntimeLayer.extend base) locals initialMemory)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.CstrArgumentExecution
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context locals temps initialMemory
        (toString value) registration.identifier)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier (toString value) ∈
        program.input.definitions)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (CstrNaturalLetExecution base program primitives header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) := by
  have literalStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.lit (.nat value)) evaluatedState sourceValue := by
    simpa only [valueShape] using valueStep
  have concrete :=
    concreteLiteralEvaluation literalRefinement literalStep
  have destinationType :=
    letObjectDestinationType destination objectType
  obtain ⟨targetExecution⟩ :=
    CstrToNatAssignmentExecution.execute relation frame target argument
      namesNodup member concrete destination.generatedLocal.kind
      destinationType destinationBlock destinationLookup
  exact ⟨{
    lowering := lowering
    sourceEvaluation := valueStep
    concreteEvaluation := concrete
    objectType := objectType
    initialRelation := relation
    initialFrame := frame
    targetExecution := targetExecution
  }⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed cstr-natural let edges

This module packages the edge used when a natural literal is
emitted through `lean_cstr_to_nat`. The checked basic-block lowering determines
the decimal-string registration and fresh result temporary. The enclosing
function occurrence supplies the generated string global and its address,
while the concrete runtime layer covers both immediate and allocating results.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
All source, lowering, concrete target-execution, and recursive-entry witnesses
for one non-tail natural emitted through `lean_cstr_to_nat`.
-/
structure CstrNaturalLetEdge
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (value : Nat)
    (clightTail : List Clight.Statement) : Type where
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  registration :
    LiteralStringLowering.Registration LP64ClightContext.context
      loweringState (toString value)
  fresh :
    ToClight.FreshTemporaryCertificate LP64ClightContext.context
      registration.finalState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  functionStringMember :
    (toString value, registration.identifier) ∈ functionStringTable.entries
  programStringMember :
    ToClight.stringGlobal LP64ClightContext.context registration.identifier
        (toString value) ∈
      program.input.definitions
  evaluatedState : Runtime.State
  sourceValue : Runtime.Value
  execution :
    CstrNaturalLetExecution base program primitives header
      projectionIds function executionContinuation targetLocals targetTemps
      allocation sourceState evaluatedState sourceValue initialMemory destination
      value registration fresh
  child :
    FramedLocatedEntryRelation program
      (CstrToNatRuntimeLayer.extend base) projectionIds directContext function
      functionStringTable functionContinuation fresh.finalState targetLocals
      (targetTemps.set fresh.identifier execution.targetExecution.resultValue)
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceValue)
      next clightTail

namespace CstrNaturalLetEdge

/--
Construct the complete cstr-natural edge from an exact framed located entry,
the complete-program string boundary, and the resolved concrete runtime call.
-/
theorem ofLocatedEntry
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : Nat}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program
        (CstrToNatRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (range : ¬ value < UInt32.size)
    (valueShape : declaration.value = .lit (.nat value))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (stringGlobal :
      LiteralStringGlobalAvailable program.input
        LP64ClightContext.context functionStringTable)
    (stringAddress :
      LiteralStringAddressAvailable
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context function functionStringTable)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup) :
    Nonempty
      (CstrNaturalLetEdge base program primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next value clightTail) := by
  rcases located.located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.located.letTargetLookup destination
  obtain
      ⟨surfacePrefix, _, prefixEmission, _, parentEmission⟩ :=
    located.located.entry.emissionReady.ordinaryLet notTail
  rcases
      located.located.entry.checkedLowering.prefixLoweringExists
        parentEmission with
    ⟨clightPrefix, finalLoweringState, prefixLowering⟩
  rcases
      NaturalCstrLiteralLowering.ofPrefixLowering
        compatibility header destination range valueShape prefixEmission
        prefixLowering with
    ⟨registration, fresh, ⟨lowering⟩⟩
  have functionStringMember :
      (toString value, registration.identifier) ∈
        functionStringTable.entries :=
    located.located.stringMemberAfterLetPrefixInFunctionTable notTail
      lowering.prefixEmission lowering.prefixLowering (by rfl)
      lowering.finalStringEntryMember
  have programStringMember :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier (toString value) ∈
        program.input.definitions :=
    stringGlobal functionStringMember
  rcases
      stringAddress functionStringMember
        located.located.entry.invariant.localEntry.functionAllocation with
    ⟨stringBlock, stringLocalAbsent, stringPointer⟩
  have stringPointerCast :
      (clightModel program (CstrToNatRuntimeLayer.extend base)).cast
          ((clightModel program
            (CstrToNatRuntimeLayer.extend base)).pointerValue
              stringBlock
              (clightModel program
                (CstrToNatRuntimeLayer.extend base)).zeroOffset)
          (RuntimeHeaderClight.charPointerType LP64ClightContext.context)
          (RuntimeHeaderClight.charPointerType LP64ClightContext.context)
          initialMemory =
        some
          ((clightModel program
            (CstrToNatRuntimeLayer.extend base)).pointerValue
              stringBlock
              (clightModel program
                (CstrToNatRuntimeLayer.extend base)).zeroOffset) :=
    (Concrete.Laws.pointerMemory program
      (CstrToNatRuntimeLayer.extend base)).pointerCasted
        _ _ stringBlock _ initialMemory
  rcases
      LiteralCallExecution.cstrArgumentsExecuteOfCast stringPointer
        stringLocalAbsent stringPointerCast with
    ⟨argument⟩
  rcases
      cstrNaturalLetExecution lowering valueShape valueStep
        literalRefinement objectType located.located.entry.invariant.state
        located.frame target argument namesNodup programStringMember
        destinationBlock destinationLookup with
    ⟨execution⟩
  exact ⟨{
    destination
    registration
    fresh
    functionStringMember
    programStringMember
    evaluatedState
    sourceValue
    execution
    child := located.afterObjectLiteralLet notTail execution.toObjectLiteral
  }⟩

end CstrNaturalLetEdge

end LeanCodegen.CompCert.V318.Concrete.Runtime
