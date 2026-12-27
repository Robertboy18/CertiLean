/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.StringAllocation
public import CertiLean.Simulation.Concrete.Let.LiteralCall

/-!
# Concrete string literals

The `lean_mk_string_unchecked` let on the concrete model: argument and call
outcomes, the assignment, the exact execution and its object-literal facts
(`StringLetExecution.toObjectLiteral`, through which Let/ObjectLiteral.lean
advances the recursive relation and entry), and the edge.
-/

@[expose] public section

/-!
## World-indexed outcome of `lean_mk_string_unchecked`

One exact generated string-construction call allocates the modeled source
string object and one concrete target block. The successor block world pairs
those fresh addresses and relates the returned Lean object pointers.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- Source/target result of one exact generated string call. -/
structure StringLiteralOutcome
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    (pointerValue byteValue lengthValue : Value)
    (text : String)
    (sourceValue : Runtime.Value) : Type where
  finalMemory : Memory.State
  resultValue : Value
  externalCall :
    runtime.externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [pointerValue, byteValue, lengthValue] initialMemory runtime.emptyTrace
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
world-related source state, at a runtime that has its calls (`strings`).
-/
theorem execute
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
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
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    (strings : Includes StringRuntimeLayer.Call runtime)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.str text)
        sourceState evaluatedState sourceValue) :
    Nonempty
      (StringLiteralOutcome runtime program projectionIds locals allocation
        sourceState evaluatedState initialMemory pointerValue byteValue
        lengthValue text sourceValue) := by
  cases evaluation
  obtain ⟨finalMemory, transition, call⟩ := strings.string argumentMemory argumentValues fits
  have paired :=
    relation.allocateString text transition
  exact ⟨{
    finalMemory := finalMemory
    resultValue := .pointer initialMemory.nextBlock Offset.zero
    externalCall := call
    allocationExtension := allocation.extend_extends
    preservation := transition.preservesExistingBlocks
    finalRelation := paired.1
    valueRelated := paired.2
    resultValue_eq := rfl
    transition := transition
  }⟩

end StringLiteralOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Generated-argument outcome of `lean_mk_string_unchecked`

This module connects the exact three Clight arguments emitted for a string
literal to the concrete allocating runtime outcome. The complete-program
baseline recovers the registered immutable bytes, while the
lowering proves the exact two `size_t` argument words.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

namespace StringLiteralOutcome

/--
Execute the string runtime from the exact generated Clight arguments and the
complete program memory containing their registered byte string.
-/
theorem executeGeneratedArgument
    {runtime : Runtime.Interface}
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
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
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
        (clightModel program runtime)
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
    (strings : Includes StringRuntimeLayer.Call runtime)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.str text)
        sourceState evaluatedState sourceValue) :
    Nonempty
      (StringLiteralOutcome runtime program projectionIds locals allocation
        sourceState evaluatedState initialMemory argument.pointerValue
        argument.byteValue argument.lengthValue text sourceValue) :=
  execute relation
    (literalStringArgumentMemory_of_address
      program runtime LP64ClightContext.context
      baseline namesNodup member argument.localAbsent argument.pointer)
    (LiteralCallExecution.StringArgumentExecution.valuesOfLowering
      compatibility lowering argument)
    (by
      have size := Simulation.StringLiteralLowering.byteFit compatibility lowering
      simp only [stringDataOffset, UInt64.size]
      omega)
    strings evaluation

end StringLiteralOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed string-literal assignment

This module executes the exact Clight statement generated for
`lean_mk_string_unchecked` and stores the returned Lean object pointer in its
generated local. The call allocates one paired source/target object; the
following scalar assignment preserves that successor world and the complete
program-memory frame.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
Concrete execution of one generated string-construction call
followed by assignment of its result to the exact generated let local: the
`LiteralCallAssignment` of the call of `lean_mk_string_unchecked` on the
registered bytes, their byte count and their length, whose call memory, result
and successor allocation (`allocation.extend`) are those of the string runtime
outcome `runtimeOutcome`.
-/
structure StringLiteralAssignmentExecution
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime))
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
    (sourceValue : Runtime.Value) : Type
    extends LiteralCallAssignment program runtime
      projectionIds caller locals temps allocation evaluatedState
      initialMemory destination fresh
      (LiteralCallLowering.stringFunctionExpression header)
      [LiteralStringLowering.clightExpr LP64ClightContext.context
          text registration.identifier,
        emittedNatLiteralClightExpr LP64ClightContext.context
          text.utf8ByteSize,
        emittedNatLiteralClightExpr LP64ClightContext.context
          text.length]
      runtime.emptyTrace sourceValue where
  target :
    LiteralCallExecution.ResolvedStringTarget
      (clightModel program runtime)
      locals temps initialMemory LP64ClightContext.context header
  argument :
    LiteralCallExecution.StringArgumentExecution
      (clightModel program runtime)
      LP64ClightContext.context locals temps initialMemory text
      registration.identifier
  runtimeOutcome :
    StringLiteralOutcome runtime program projectionIds locals allocation
      sourceState evaluatedState initialMemory argument.pointerValue
      argument.byteValue argument.lengthValue text sourceValue
  resultValue_eq :
    resultValue = runtimeOutcome.resultValue
  callMemory_eq :
    callMemory = runtimeOutcome.finalMemory
  later_eq :
    laterAllocation = allocation.extend

namespace StringLiteralAssignmentExecution

/--
The exact generated call and local assignment preserve the successor
world-indexed source relation and initialized complete-program memory.
-/
theorem execute
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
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
        runtime locals initialMemory)
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (lowering :
      StringLiteralLowering
        header destination text registration fresh)
    (target :
      LiteralCallExecution.ResolvedStringTarget
        (clightModel program runtime)
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program runtime)
        LP64ClightContext.context locals temps initialMemory text
        registration.identifier)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier text ∈
        program.input.definitions)
    (strings : Includes StringRuntimeLayer.Call runtime)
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
      (StringLiteralAssignmentExecution runtime program header
        projectionIds caller locals temps allocation sourceState
        evaluatedState initialMemory destination text registration fresh
        sourceValue) := by
  obtain ⟨runtimeOutcome⟩ :=
    StringLiteralOutcome.executeGeneratedArgument relation compatibility
      lowering argument frame.toProgramMemoryBaseline namesNodup member
      strings evaluation
  have sourceValueObject : Runtime.Value.IsObject sourceValue := by
    cases evaluation
    trivial
  have findFunction :
      (clightModel program
        runtime).findFunction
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
  have call :
      ClightSemantics.CallResolution
        (clightModel program runtime)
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
  obtain ⟨assignment⟩ :=
    ObjectCallAssignment.execute (caller := caller) (fresh := fresh) call
      runtimeOutcome.externalCall runtimeOutcome.finalRelation
      runtimeOutcome.valueRelated sourceValueObject
      (frame.preserve runtimeOutcome.preservation) destinationKind
      destinationType destinationLookup
  exact ⟨{
    block := destinationBlock
    callMemory := runtimeOutcome.finalMemory
    finalMemory := assignment.finalMemory
    laterAllocation := allocation.extend
    resultValue := runtimeOutcome.resultValue
    target := target
    argument := argument
    runtimeOutcome := runtimeOutcome
    resultValue_eq := rfl
    callMemory_eq := rfl
    later_eq := rfl
    destinationLookup := destinationLookup
    assignment := assignment.assignment
    targetSteps := assignment.targetSteps
    allocationExtension := runtimeOutcome.allocationExtension
    finalRelation := assignment.finalRelation
    valueRelated := runtimeOutcome.valueRelated
    finalFrame := assignment.finalFrame
  }⟩

end StringLiteralAssignmentExecution

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of string literals

This module joins the emitter's `lean_mk_string_unchecked` branch
to the concrete external runtime layer. It retains the exact registered
string, complete-program global, source literal evaluation, generated call,
destination assignment, allocation-world update, and local-frame baseline.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
Source, lowering, concrete call, and target-assignment witness for
one string emitted through `lean_mk_string_unchecked`.
-/
structure StringLetExecution
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime))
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
      runtime locals initialMemory
  targetExecution :
    StringLiteralAssignmentExecution runtime program header projectionIds
      caller locals temps allocation sourceState evaluatedState
      initialMemory destination value registration fresh sourceValue

namespace StringLetExecution

/--
The object-literal facts of one `lean_mk_string_unchecked` let: its checked
prefix, the source evaluation (which allocates the string object and changes no
local), and the concrete call and assignment.
-/
def toObjectLiteral
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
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
      StringLetExecution runtime program primitives header
        projectionIds caller locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) :
    ObjectLiteralLetExecution program runtime
      projectionIds locals temps allocation sourceState evaluatedState
      sourceValue initialMemory destination fresh :=
  { execution.targetExecution.toLiteralCallAssignment with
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
    callPreservation := by
      rw [execution.targetExecution.callMemory_eq]
      exact execution.targetExecution.runtimeOutcome.preservation }

end StringLetExecution

/--
Assemble the string-literal edge from its checked lowering and
complete-program runtime evidence.
-/
theorem stringLetExecution
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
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
        runtime locals initialMemory)
    (target :
      LiteralCallExecution.ResolvedStringTarget
        (clightModel program runtime)
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program runtime)
        LP64ClightContext.context locals temps initialMemory
        value registration.identifier)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal LP64ClightContext.context
          registration.identifier value ∈
        program.input.definitions)
    (strings : Includes StringRuntimeLayer.Call runtime)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (StringLetExecution runtime program primitives header
        projectionIds caller locals temps allocation sourceState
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
      lowering target argument namesNodup member strings concrete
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

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed string-literal let edges

This module packages the edge emitted through
`lean_mk_string_unchecked`. The checked basic-block lowering determines the
string registration, both size operands, and the fresh result temporary. The
enclosing function occurrence supplies the generated string global and its
address, while the concrete runtime layer allocates the corresponding object.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
All source, lowering, concrete target-execution, and recursive-entry witnesses
for one non-tail string-literal let.
-/
structure StringLetEdge
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation :
      ClightSemantics.Continuation
        (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime))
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
    StringLetExecution runtime program primitives header
      projectionIds function targetLocals targetTemps
      allocation sourceState evaluatedState sourceValue initialMemory destination
      value registration fresh
  child :
    FramedLocatedEntryRelation program
      runtime projectionIds directContext function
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
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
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
        runtime projectionIds directContext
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
        (clightModel program runtime)
        LP64ClightContext.context function functionStringTable)
    (target :
      LiteralCallExecution.ResolvedStringTarget
        (clightModel program runtime)
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (strings : Includes StringRuntimeLayer.Call runtime) :
    Nonempty
      (StringLetEdge runtime program primitives header
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals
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
  have byteCast :=
    emittedNatLiteralSizeCast_of_lt program
      runtime initialMemory value.utf8ByteSize
      (Simulation.StringLiteralLowering.byteFit
        compatibility lowering)
  have lengthCast :=
    emittedNatLiteralSizeCast_of_lt program
      runtime initialMemory value.length
      (Simulation.StringLiteralLowering.lengthFit
        compatibility lowering)
  rcases
      LiteralCallExecution.stringArgumentsExecuteOfCasts stringPointer
        stringLocalAbsent
        ((Concrete.Laws.pointerMemory program _).pointerCasted _ _ stringBlock _ initialMemory) byteCast lengthCast with
    ⟨argument⟩
  rcases
      stringLetExecution compatibility lowering valueShape
        valueStep literalRefinement objectType
        located.located.entry.invariant.state located.frame target argument
        namesNodup programStringMember strings destinationBlock destinationLookup with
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

end CertiLean.CompCert.V318.Concrete.Runtime
