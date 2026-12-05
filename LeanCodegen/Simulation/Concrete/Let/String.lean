/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Let.ObjectLiteral
import LeanCodegen.Simulation.Concrete.Layers

/-!
# Concrete string literals

The `lean_mk_string_unchecked` let on the concrete model: argument and call
outcomes, the assignment, the exact execution and its object-literal facts
(`StringLetExecution.toObjectLiteral`, through which Let/ObjectLiteral.lean
advances the recursive relation and entry), and the edge.
-/

/-!
## World-indexed outcome of `lean_mk_string_unchecked`

One exact generated string-construction call allocates the modeled source
string object and one concrete target block. The successor block world pairs
those fresh addresses and relates the returned Lean object pointers.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

/-- Source/target result of one exact generated string call. -/
structure StringLiteralOutcome
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    (pointerValue byteValue lengthValue : Value)
    (text : String)
    (sourceValue : Runtime.Value) : Type where
  finalMemory : Memory.State
  resultValue : Value
  externalCall :
    (LiteralRuntimeLayer.extend base).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [pointerValue, byteValue, lengthValue] initialMemory base.emptyTrace
      resultValue finalMemory
  allocationExtension :
    allocation.Extends allocation.extend
  preservation :
    initialMemory.PreservesExistingBlocks finalMemory
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation.extend evaluatedState finalMemory
  valueRelated :
    allocation.extend.ValueRelation sourceValue resultValue
  resultValue_eq :
    resultValue = .pointer initialMemory.nextBlock Offset.zero
  transition :
    ObjectAllocationMemory initialMemory finalMemory

namespace StringLiteralOutcome

/--
Execute `lean_mk_string_unchecked` from exact generated argument values and a
world-related source state.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {pointerValue byteValue lengthValue : Value}
    {text : String}
    {sourceValue : Runtime.Value}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (argumentMemory :
      LiteralStringArgumentMemory initialMemory pointerValue text)
    (argumentValues :
      StringArgumentValues text byteValue lengthValue)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.str text)
        sourceState evaluatedState sourceValue) :
    Nonempty
      (StringLiteralOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory pointerValue byteValue
        lengthValue text sourceValue) := by
  cases evaluation
  obtain ⟨finalMemory, transition⟩ :=
    ObjectAllocationMemory.exists_transition initialMemory
  have paired :=
    relation.allocateString text transition
  exact ⟨{
    finalMemory := finalMemory
    resultValue := .pointer initialMemory.nextBlock Offset.zero
    externalCall :=
      LiteralRuntimeLayer.string_external
        argumentMemory argumentValues transition
    allocationExtension := allocation.extend_extends
    preservation := transition.preservesExistingBlocks
    finalRelation := paired.1
    valueRelated := paired.2
    resultValue_eq := rfl
    transition := transition
  }⟩

end StringLiteralOutcome

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Generated-argument outcome of `lean_mk_string_unchecked`

This module connects the exact three Clight arguments emitted for a string
literal to the concrete allocating runtime outcome. The complete-program
baseline recovers the registered immutable bytes, while the
lowering proves the exact two `size_t` argument words.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

namespace StringLiteralOutcome

/--
Execute the string runtime from the exact generated Clight arguments and the
complete program memory containing their registered byte string.
-/
theorem executeGeneratedArgument
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {text : String}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState text}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {header :
      LiteralHeaderClight.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {sourceValue : Runtime.Value}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (lowering :
      StringLiteralLowering
        header destination text registration fresh)
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program (LiteralRuntimeLayer.extend base))
        LP64ClightContext.context locals temps initialMemory text
        registration.identifier)
    (baseline :
      Global.ProgramMemoryBaseline program.input initialMemory)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier text ∈
        program.input.definitions)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.str text)
        sourceState evaluatedState sourceValue) :
    Nonempty
      (StringLiteralOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory argument.pointerValue
        argument.byteValue argument.lengthValue text sourceValue) :=
  execute relation
    (literalStringArgumentMemory_of_address
      program (LiteralRuntimeLayer.extend base) LP64ClightContext.context
      baseline namesNodup member argument.localAbsent argument.pointer)
    (LiteralCallExecution.StringArgumentExecution.valuesOfLowering
      compatibility lowering argument)
    evaluation

end StringLiteralOutcome

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed string-literal assignment

This module executes the exact Clight statement generated for
`lean_mk_string_unchecked` and stores the returned Lean object pointer in its
generated local. The call allocates one paired source/target object; the
following scalar assignment preserves that successor world and the complete
program-memory frame.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/--
Concrete execution of one generated string-construction call
followed by assignment of its result to the exact generated let local.
-/
structure StringLiteralAssignmentExecution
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
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (text : String)
    (registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState text)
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
    LiteralCallExecution.ResolvedStringTarget
      (clightModel program (LiteralRuntimeLayer.extend base))
      locals temps initialMemory LP64ClightContext.context header
  argument :
    LiteralCallExecution.StringArgumentExecution
      (clightModel program (LiteralRuntimeLayer.extend base))
      LP64ClightContext.context locals temps initialMemory text
      registration.identifier
  runtimeOutcome :
    StringLiteralOutcome base program projectionIds locals allocation
      sourceState evaluatedState initialMemory argument.pointerValue
      argument.byteValue argument.lengthValue text sourceValue
  resultValue_eq :
    resultValue = runtimeOutcome.resultValue
  callMemory_eq :
    callMemory = runtimeOutcome.finalMemory
  later_eq :
    laterAllocation = allocation.extend
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type callMemory block
      (clightModel program
        (LiteralRuntimeLayer.extend base)).zeroOffset
      (clightModel program
        (LiteralRuntimeLayer.extend base)).fullBitfield
      resultValue finalMemory
  targetSteps :
    ClightSemantics.Steps
      (clightModel program (LiteralRuntimeLayer.extend base))
      (Clight1FunctionEntry program (LiteralRuntimeLayer.extend base))
      (.executing caller
        (literalCallClightStatement destination
          (LiteralCallLowering.stringFunctionExpression header)
          [LiteralStringLowering.clightExpr LP64ClightContext.context
              text registration.identifier,
            emittedNatLiteralClightExpr LP64ClightContext.context
              text.utf8ByteSize,
            emittedNatLiteralClightExpr LP64ClightContext.context
              text.length]
          fresh)
        continuation locals temps initialMemory)
      [(clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace,
        base.emptyTrace,
        (clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace,
        (clightModel program
          (LiteralRuntimeLayer.extend base)).emptyTrace]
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
      (LiteralRuntimeLayer.extend base) locals finalMemory

namespace StringLiteralAssignmentExecution

/--
The exact generated call and local assignment preserve the successor
world-indexed source relation and initialized complete-program memory.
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
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {text : String}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState text}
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
        (LiteralRuntimeLayer.extend base) locals initialMemory)
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (lowering :
      StringLiteralLowering
        header destination text registration fresh)
    (target :
      LiteralCallExecution.ResolvedStringTarget
        (clightModel program (LiteralRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program (LiteralRuntimeLayer.extend base))
        LP64ClightContext.context locals temps initialMemory text
        registration.identifier)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier text ∈
        program.input.definitions)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.str text)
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
      (StringLiteralAssignmentExecution base program header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState initialMemory destination text registration fresh
        sourceValue) := by
  obtain ⟨runtimeOutcome⟩ :=
    StringLiteralOutcome.executeGeneratedArgument relation compatibility
      lowering argument frame.toProgramMemoryBaseline namesNodup member
      evaluation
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
          (LiteralRuntimeLayer.extend base)).zeroOffset
        (clightModel program
          (LiteralRuntimeLayer.extend base)).fullBitfield
        runtimeOutcome.resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have sourceValueObject : Runtime.Value.IsObject sourceValue := by
    cases evaluation
    trivial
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
        (LiteralRuntimeLayer.extend base)).cast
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
        (LiteralRuntimeLayer.extend base)).findFunction
          target.target.functionValue =
        some
          (.external
            (LiteralCallExecution.stringExternal
              LP64ClightContext.context)
            [RuntimeHeaderClight.charPointerType
                LP64ClightContext.context,
              InitializationHeaderClight.sizeType
                LP64ClightContext.context,
              InitializationHeaderClight.sizeType
                LP64ClightContext.context]
            (RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context)
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq,
      LiteralCallExecution.stringFundef_eq_external]
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destinationKind]
    rfl
  have call :
      ClightSemantics.CallResolution
        (clightModel program (LiteralRuntimeLayer.extend base))
        locals temps initialMemory
        (LiteralCallLowering.stringFunctionExpression header)
        [LiteralStringLowering.clightExpr LP64ClightContext.context
            text registration.identifier,
          emittedNatLiteralClightExpr LP64ClightContext.context
            text.utf8ByteSize,
          emittedNatLiteralClightExpr LP64ClightContext.context text.length]
        [RuntimeHeaderClight.charPointerType LP64ClightContext.context,
          InitializationHeaderClight.sizeType LP64ClightContext.context,
          InitializationHeaderClight.sizeType LP64ClightContext.context]
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        Clight.defaultCallingConvention
        [argument.pointerValue, argument.byteValue, argument.lengthValue]
        (.external (LiteralCallExecution.stringExternal LP64ClightContext.context)
          [RuntimeHeaderClight.charPointerType LP64ClightContext.context,
            InitializationHeaderClight.sizeType LP64ClightContext.context,
            InitializationHeaderClight.sizeType LP64ClightContext.context]
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
          Clight.defaultCallingConvention) :=
    { functionValue := target.target.functionValue
      classify := by
        simpa [LiteralCallLowering.stringFunctionExpression,
          LiteralCallLowering.stringFunctionType,
          Clight.Expr.typeOf] using target.target.classify
      evaluateFunction := by
        simpa [LiteralCallLowering.stringFunctionExpression,
          LiteralCallLowering.stringFunctionType] using
          target.target.evaluateFunction
      evaluateArguments := argument.evaluates
      findFunction := findFunction
      functionType := rfl }
  have targetSteps :
      ClightSemantics.Steps
        (clightModel program (LiteralRuntimeLayer.extend base))
        (Clight1FunctionEntry program (LiteralRuntimeLayer.extend base))
        (.executing caller
          (literalCallClightStatement destination
            (LiteralCallLowering.stringFunctionExpression header)
            [LiteralStringLowering.clightExpr LP64ClightContext.context
                text registration.identifier,
              emittedNatLiteralClightExpr LP64ClightContext.context
                text.utf8ByteSize,
              emittedNatLiteralClightExpr LP64ClightContext.context
                text.length]
            fresh)
          continuation locals temps initialMemory)
        [(clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace,
          base.emptyTrace,
          (clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (LiteralRuntimeLayer.extend base)).emptyTrace]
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
          (LiteralRuntimeLayer.extend base)).zeroOffset)
        (bitfield := (clightModel program
          (LiteralRuntimeLayer.extend base)).fullBitfield)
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
        locals allocation.extend
        (evaluatedState.write declaration.fvarId sourceValue) finalMemory :=
    runtimeOutcome.finalRelation.writeAssignLocal destinationLookup
      declaration.fvarId sourceValue concreteAssignment
  have finalFrame :
      Global.ProgramLocalFrameBaseline program
        (LiteralRuntimeLayer.extend base) locals finalMemory :=
    (frame.preserve runtimeOutcome.preservation).assignLocal
      destinationLookup concreteAssignment
  exact ⟨{
    block := destinationBlock
    callMemory := runtimeOutcome.finalMemory
    finalMemory := finalMemory
    laterAllocation := allocation.extend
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

end StringLiteralAssignmentExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of string literals

This module joins the emitter's `lean_mk_string_unchecked` branch
to the concrete external runtime layer. It retains the exact registered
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
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/--
Source, lowering, concrete call, and target-assignment witness for
one string emitted through `lean_mk_string_unchecked`.
-/
structure StringLetExecution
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
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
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
    (value : String)
    (registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState value)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)) : Type where
  lowering :
    StringLiteralLowering
      header destination value registration fresh
  sourceEvaluation :
    EvalLet (Runtime.model primitives) sourceState declaration.type
      declaration.value evaluatedState sourceValue
  concreteEvaluation :
    Runtime.LiteralEvaluation RuntimeLimits.lean64 (.str value)
      sourceState evaluatedState sourceValue
  objectType :
    Direct.isObjectType declaration.type = true
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation sourceState initialMemory
  initialFrame :
    Global.ProgramLocalFrameBaseline program
      (LiteralRuntimeLayer.extend base) locals initialMemory
  targetExecution :
    StringLiteralAssignmentExecution base program header projectionIds
      caller continuation locals temps allocation sourceState evaluatedState
      initialMemory destination value registration fresh sourceValue

namespace StringLetExecution

/--
The object-literal facts of one `lean_mk_string_unchecked` let: its checked
prefix, the source evaluation (which allocates the string object and changes no
local), and the concrete call and assignment.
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
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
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
    {value : String}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState value}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      StringLetExecution base program primitives header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) :
    ObjectLiteralLetExecution program (LiteralRuntimeLayer.extend base)
      projectionIds locals temps allocation sourceState evaluatedState
      sourceValue initialMemory destination fresh where
  surfaceValue :=
    stringSurfaceValue directContext value
      execution.lowering.byteExpression
      execution.lowering.lengthExpression
  callFunction := LiteralCallLowering.stringFunctionExpression header
  callArguments :=
    [LiteralStringLowering.clightExpr LP64ClightContext.context
        value registration.identifier,
      emittedNatLiteralClightExpr LP64ClightContext.context
        value.utf8ByteSize,
      emittedNatLiteralClightExpr LP64ClightContext.context
        value.length]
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

end StringLetExecution

/--
Assemble the string-literal edge from its checked lowering and
complete-program runtime evidence.
-/
theorem stringLetExecution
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
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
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
    {value : String}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState value}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (lowering :
      StringLiteralLowering
        header destination value registration fresh)
    (valueShape :
      declaration.value = .lit (.str value))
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
        (LiteralRuntimeLayer.extend base) locals initialMemory)
    (target :
      LiteralCallExecution.ResolvedStringTarget
        (clightModel program (LiteralRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program (LiteralRuntimeLayer.extend base))
        LP64ClightContext.context locals temps initialMemory
        value registration.identifier)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier value ∈
        program.input.definitions)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (StringLetExecution base program primitives header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) := by
  have literalStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.lit (.str value)) evaluatedState sourceValue := by
    simpa only [valueShape] using valueStep
  have concrete :=
    concreteLiteralEvaluation literalRefinement literalStep
  have destinationType :=
    letObjectDestinationType destination objectType
  obtain ⟨targetExecution⟩ :=
    StringLiteralAssignmentExecution.execute relation frame compatibility
      lowering target argument namesNodup member concrete
      destination.generatedLocal.kind destinationType destinationBlock
      destinationLookup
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
## World-indexed string-literal let edges

This module packages the edge emitted through
`lean_mk_string_unchecked`. The checked basic-block lowering determines the
string registration, both size operands, and the fresh result temporary. The
enclosing function occurrence supplies the generated string global and its
address, while the concrete runtime layer allocates the corresponding object.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/--
All source, lowering, concrete target-execution, and recursive-entry witnesses
for one non-tail string-literal let.
-/
structure StringLetEdge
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
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (value : String)
    (clightTail : List Clight.Statement) : Type where
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  registration :
    LiteralStringLowering.Registration LP64ClightContext.context
      loweringState value
  fresh :
    ToClight.FreshTemporaryCertificate LP64ClightContext.context
      registration.finalState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  functionStringMember :
    (value, registration.identifier) ∈ functionStringTable.entries
  programStringMember :
    ToClight.stringGlobal LP64ClightContext.context registration.identifier
        value ∈
      program.input.definitions
  evaluatedState : Runtime.State
  sourceValue : Runtime.Value
  execution :
    StringLetExecution base program primitives header
      projectionIds function executionContinuation targetLocals targetTemps
      allocation sourceState evaluatedState sourceValue initialMemory destination
      value registration fresh
  child :
    FramedLocatedEntryRelation program
      (LiteralRuntimeLayer.extend base) projectionIds directContext function
      functionStringTable functionContinuation fresh.finalState targetLocals
      (targetTemps.set fresh.identifier execution.targetExecution.resultValue)
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceValue)
      next clightTail

namespace StringLetEdge

/--
Construct the complete string-literal edge from an exact framed located entry,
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
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : String}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program
        (LiteralRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (valueShape : declaration.value = .lit (.str value))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (stringGlobal :
      LiteralStringGlobalAvailable program.input
        LP64ClightContext.context functionStringTable)
    (stringAddress :
      LiteralStringAddressAvailable
        (clightModel program (LiteralRuntimeLayer.extend base))
        LP64ClightContext.context function functionStringTable)
    (target :
      LiteralCallExecution.ResolvedStringTarget
        (clightModel program (LiteralRuntimeLayer.extend base))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup) :
    Nonempty
      (StringLetEdge base program primitives header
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
      StringLiteralLowering.ofPrefixLowering
        compatibility header destination valueShape prefixEmission
        prefixLowering with
    ⟨registration, fresh, ⟨lowering⟩⟩
  have functionStringMember :
      (value, registration.identifier) ∈
        functionStringTable.entries :=
    located.located.stringMemberAfterLetPrefixInFunctionTable notTail
      lowering.prefixEmission lowering.prefixLowering (by rfl)
      lowering.finalStringEntryMember
  have programStringMember :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier value ∈
        program.input.definitions :=
    stringGlobal functionStringMember
  rcases
      stringAddress functionStringMember
        located.located.entry.invariant.localEntry.functionAllocation with
    ⟨stringBlock, stringLocalAbsent, stringPointer⟩
  have stringPointerCast :
      (clightModel program (LiteralRuntimeLayer.extend base)).cast
          ((clightModel program
            (LiteralRuntimeLayer.extend base)).pointerValue
              stringBlock
              (clightModel program
                (LiteralRuntimeLayer.extend base)).zeroOffset)
          (RuntimeHeaderClight.charPointerType LP64ClightContext.context)
          (RuntimeHeaderClight.charPointerType LP64ClightContext.context)
          initialMemory =
        some
          ((clightModel program
            (LiteralRuntimeLayer.extend base)).pointerValue
              stringBlock
              (clightModel program
                (LiteralRuntimeLayer.extend base)).zeroOffset) :=
    (Concrete.Laws.pointerMemory program
      (LiteralRuntimeLayer.extend base)).pointerCasted
        _ _ stringBlock _ initialMemory
  have byteCast :=
    emittedNatLiteralSizeCast_of_lt program
      (LiteralRuntimeLayer.extend base) initialMemory value.utf8ByteSize
      (Simulation.StringLiteralLowering.byteFit
        compatibility lowering)
  have lengthCast :=
    emittedNatLiteralSizeCast_of_lt program
      (LiteralRuntimeLayer.extend base) initialMemory value.length
      (Simulation.StringLiteralLowering.lengthFit
        compatibility lowering)
  rcases
      LiteralCallExecution.stringArgumentsExecuteOfCasts stringPointer
        stringLocalAbsent stringPointerCast byteCast lengthCast with
    ⟨argument⟩
  rcases
      stringLetExecution compatibility lowering valueShape
        valueStep literalRefinement objectType
        located.located.entry.invariant.state located.frame target argument
        namesNodup programStringMember destinationBlock destinationLookup with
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

end StringLetEdge

end LeanCodegen.CompCert.V318.Concrete.Runtime
