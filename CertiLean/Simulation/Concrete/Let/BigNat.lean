/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers
public import CertiLean.Simulation.Concrete.Let.LiteralCall

/-!
# Concrete large naturals

The `lean_cstr_to_nat` let on the concrete model: the argument and call outcomes,
the assignment, the exact execution and its object-literal facts
(`CstrNaturalLetExecution.toObjectLiteral`, through which Let/ObjectLiteral.lean
advances the recursive relation and entry), and the edge.
-/

@[expose] public section

/-!
## World-indexed outcome of `lean_cstr_to_nat`

This module composes the exact source literal evaluation with a call of
`lean_cstr_to_nat` that the runtime has (`CstrToNatCall`). It covers both
representation regions reached by the generated C call:

* a decimal value below `2^63` returns the exact tagged word without changing
  either state; and
* a decimal value at least `2^63` allocates one source MPZ and one target block,
  extends the block world, and returns related object pointers.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- **What a runtime does on the decimal digits of `value`** at the pointer `pointerValue`: it has a call
of `lean_cstr_to_nat`. Below `2^63` the call returns the tagged word and leaves the memory. From there
on it returns a new block, and the memory after it has `post`, for instance the count and the header
of the new number. -/
def CstrToNatCall (runtime : Runtime.Interface) (memory : Memory.State) (pointerValue : Value)
    (value : Nat) (post : Memory.State → Prop) : Prop :=
  ∃ result finalMemory,
    runtime.externalCall (LiteralCallExecution.cstrExternal LP64ClightContext.context)
      [pointerValue] memory runtime.emptyTrace result finalMemory ∧
    ((value < Runtime.smallNatBound RuntimeLimits.lean64 ∧
        result = .long (taggedWord value) ∧ finalMemory = memory) ∨
      (Runtime.smallNatBound RuntimeLimits.lean64 ≤ value ∧
        result = .pointer memory.nextBlock Offset.zero ∧
        ObjectAllocationMemory memory finalMemory ∧ post finalMemory))

/-- A weaker fact about the memory after the call. -/
theorem CstrToNatCall.mono {runtime : Runtime.Interface} {memory : Memory.State} {pointerValue : Value}
    {value : Nat} {post weaker : Memory.State → Prop}
    (call : CstrToNatCall runtime memory pointerValue value post)
    (sub : ∀ finalMemory, post finalMemory → weaker finalMemory) :
    CstrToNatCall runtime memory pointerValue value weaker := by
  obtain ⟨result, finalMemory, external, small | ⟨large, same, fresh, kept⟩⟩ := call
  · exact ⟨result, finalMemory, external, .inl small⟩
  · exact ⟨result, finalMemory, external, .inr ⟨large, same, fresh, sub _ kept⟩⟩

/--
Source/target result of one exact generated decimal-natural call.
-/
structure CstrToNatOutcome
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime))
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
    runtime.externalCall
      (LiteralCallExecution.cstrExternal LP64ClightContext.context)
      [pointerValue] initialMemory runtime.emptyTrace resultValue finalMemory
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

section

variable
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {pointerValue : Value}
    {value : Nat}
    {sourceValue : Runtime.Value}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (evaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
        sourceState evaluatedState sourceValue)

include relation evaluation

/-- Execute `lean_cstr_to_nat` from an exact generated decimal argument and a world-related source
state, by the call that the runtime has. The large branch keeps what this call says about the memory
after it, such as the count and the header of the new number. -/
theorem execute {post : Memory.State → Prop}
    (call : CstrToNatCall runtime initialMemory pointerValue value post) :
    ∃ outcome : CstrToNatOutcome runtime program projectionIds locals allocation
        sourceState evaluatedState initialMemory pointerValue value
        sourceValue,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.finalMemory := by
  obtain ⟨result, finalMemory, external, branch⟩ := call
  cases evaluation with
  | natImmediate small =>
      obtain ⟨-, rfl, rfl⟩ :=
        branch.resolve_right fun large => Nat.not_le.mpr small large.1
      exact ⟨{
        laterAllocation := allocation
        finalMemory := finalMemory
        resultValue := .long (taggedWord value)
        externalCall := external
        allocationExtension := BlockAllocation.Extends.refl allocation
        preservation := Memory.State.PreservesExistingBlocks.refl finalMemory
        finalRelation := relation
        valueRelated := {
          representation := .tagged value small
          allocated := trivial
        }
        branch := Or.inl ⟨small, rfl, rfl, rfl⟩
      }, fun large => False.elim (Nat.not_le.mpr small large)⟩
  | natMPZ large =>
      obtain ⟨-, rfl, transition, kept⟩ :=
        branch.resolve_left fun small => Nat.not_le.mpr small.1 large
      have paired := relation.allocateMPZ value transition
      exact ⟨{
        laterAllocation := allocation.extend
        finalMemory := finalMemory
        resultValue := .pointer initialMemory.nextBlock Offset.zero
        externalCall := external
        allocationExtension := allocation.extend_extends
        preservation := transition.preservesExistingBlocks
        finalRelation := paired.1
        valueRelated := paired.2
        branch := Or.inr ⟨large, rfl, rfl, transition⟩
      }, fun _ => kept⟩

end

end CstrToNatOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Generated-argument outcome of `lean_cstr_to_nat`

This module connects the exact Clight argument emitted for a decimal natural
to the concrete `lean_cstr_to_nat` runtime outcome. The complete-program
memory baseline and exact generated-global membership recover the immutable
NUL-terminated decimal bytes behind the evaluated pointer.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace CstrToNatOutcome

section

variable
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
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
        (clightModel program runtime)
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
        sourceState evaluatedState sourceValue)

include relation argument baseline namesNodup member evaluation

/--
Execute `lean_cstr_to_nat` from the exact generated Clight argument and the
complete program memory that contains its registered decimal string.
-/
theorem executeGeneratedArgument {post : Memory.State → Prop}
    (calls : ∀ pointerValue,
      LiteralStringArgumentMemory initialMemory pointerValue (toString value) →
        CstrToNatCall runtime initialMemory pointerValue value post) :
    ∃ outcome : CstrToNatOutcome runtime program projectionIds locals allocation
        sourceState evaluatedState initialMemory argument.pointerValue value
        sourceValue,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.finalMemory :=
  execute relation evaluation (calls _
    (literalStringArgumentMemory_of_address program runtime LP64ClightContext.context
      baseline namesNodup member argument.localAbsent argument.pointer))

end

end CstrToNatOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed `lean_cstr_to_nat` assignment

This module executes the exact Clight statement generated for a decimal
natural call and stores the returned Lean object in its generated local. Both
the tagged and allocating runtime outcomes use the same object-pointer cast
and assignment proof.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
Concrete execution of one generated `lean_cstr_to_nat` call followed
by assignment of its result to the exact generated let local: the
`LiteralCallAssignment` of the call of `lean_cstr_to_nat` on the registered
decimal digits, whose call memory, result and successor allocation are those of
the runtime outcome `runtimeOutcome`.
-/
structure CstrToNatAssignmentExecution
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
    (value : Nat)
    (registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState (toString value))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (sourceValue : Runtime.Value) : Type
    extends LiteralCallAssignment program runtime
      projectionIds caller locals temps allocation evaluatedState
      initialMemory destination fresh
      (LiteralCallLowering.cstrFunctionExpression header)
      [LiteralStringLowering.clightExpr LP64ClightContext.context
        (toString value) registration.identifier]
      runtime.emptyTrace sourceValue where
  target :
    LiteralCallExecution.ResolvedCstrTarget
      (clightModel program runtime)
      locals temps initialMemory LP64ClightContext.context header
  argument :
    LiteralCallExecution.CstrArgumentExecution
      (clightModel program runtime)
      LP64ClightContext.context locals temps initialMemory
      (toString value) registration.identifier
  runtimeOutcome :
    CstrToNatOutcome runtime program projectionIds locals allocation
      sourceState evaluatedState initialMemory argument.pointerValue value
      sourceValue
  resultValue_eq :
    resultValue = runtimeOutcome.resultValue
  callMemory_eq :
    callMemory = runtimeOutcome.finalMemory
  later_eq :
    laterAllocation = runtimeOutcome.laterAllocation

namespace CstrToNatAssignmentExecution

section

variable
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
        runtime locals initialMemory)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program runtime)
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.CstrArgumentExecution
        (clightModel program runtime)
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
            destination.generatedLocal.binding.type))

include relation frame target argument namesNodup member evaluation destinationKind
  destinationType destinationBlock destinationLookup

/--
The exact generated call and local assignment preserve both the world-indexed
source relation and the initialized complete-program memory below the local
frame. `post` is about the memory immediately after the call.
-/
theorem execute {post : Memory.State → Prop}
    (calls : ∀ pointerValue,
      LiteralStringArgumentMemory initialMemory pointerValue (toString value) →
        CstrToNatCall runtime initialMemory pointerValue value post) :
    ∃ outcome : CstrToNatAssignmentExecution runtime program header projectionIds
        caller locals temps allocation sourceState evaluatedState
        initialMemory destination value registration fresh sourceValue,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.runtimeOutcome.finalMemory := by
  obtain ⟨runtimeOutcome, kept⟩ :=
    CstrToNatOutcome.executeGeneratedArgument relation argument
      frame.toProgramMemoryBaseline namesNodup member evaluation calls
  have sourceValueObject : Runtime.Value.IsObject sourceValue := by
    cases evaluation <;> trivial
  have findFunction :
      (clightModel program
        runtime).findFunction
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
  have call :
      ClightSemantics.CallResolution
        (clightModel program runtime)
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
    laterAllocation := runtimeOutcome.laterAllocation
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
  }, kept⟩

end

end CstrToNatAssignmentExecution

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of decimal naturals

This module joins the emitter's `lean_cstr_to_nat` branch to the
call that the runtime has. It retains the exact registered decimal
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
open CertiLean.EmitC.Simulation

/--
Source, lowering, concrete call, and target-assignment witness for
one natural emitted through `lean_cstr_to_nat`.
-/
structure CstrNaturalLetExecution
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
      runtime locals initialMemory
  targetExecution :
    CstrToNatAssignmentExecution runtime program header projectionIds
      caller locals temps allocation sourceState evaluatedState
      initialMemory destination value registration fresh sourceValue

namespace CstrNaturalLetExecution

/--
The object-literal facts of one `lean_cstr_to_nat` let: its checked prefix,
the source evaluation (which returns an object in both representation regions
and changes no local), and the concrete call and assignment.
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
      CstrNaturalLetExecution runtime program primitives header
        projectionIds caller locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) :
    ObjectLiteralLetExecution program runtime
      projectionIds locals temps allocation sourceState evaluatedState
      sourceValue initialMemory destination fresh :=
  { execution.targetExecution.toLiteralCallAssignment with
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
    callPreservation := by
      rw [execution.targetExecution.callMemory_eq]
      exact execution.targetExecution.runtimeOutcome.preservation }

end CstrNaturalLetExecution

section

variable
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
        runtime locals initialMemory)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program runtime)
        locals temps initialMemory LP64ClightContext.context header)
    (argument :
      LiteralCallExecution.CstrArgumentExecution
        (clightModel program runtime)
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
            destination.generatedLocal.binding.type))

include lowering valueShape valueStep literalRefinement objectType relation frame target
  argument namesNodup member destinationBlock destinationLookup

/--
Assemble the cstr-natural edge from its checked lowering and
complete-program runtime evidence.
-/
theorem cstrNaturalLetExecution {post : Memory.State → Prop}
    (calls : ∀ pointerValue,
      LiteralStringArgumentMemory initialMemory pointerValue (toString value) →
        CstrToNatCall runtime initialMemory pointerValue value post) :
    ∃ outcome : CstrNaturalLetExecution runtime program primitives header
        projectionIds caller locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.targetExecution.runtimeOutcome.finalMemory := by
  have literalStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.lit (.nat value)) evaluatedState sourceValue := by
    simpa only [valueShape] using valueStep
  have concrete :=
    concreteLiteralEvaluation literalRefinement literalStep
  have destinationType :=
    letObjectDestinationType destination objectType
  obtain ⟨targetExecution, kept⟩ :=
    CstrToNatAssignmentExecution.execute relation frame target argument
      namesNodup member concrete destination.generatedLocal.kind
      destinationType destinationBlock destinationLookup calls
  exact ⟨{
    lowering := lowering
    sourceEvaluation := valueStep
    concreteEvaluation := concrete
    objectType := objectType
    initialRelation := relation
    initialFrame := frame
    targetExecution := targetExecution
  }, kept⟩

end

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed cstr-natural let edges

This module packages the edge used when a natural literal is
emitted through `lean_cstr_to_nat`. The checked basic-block lowering determines
the decimal-string registration and fresh result temporary. The enclosing
function occurrence supplies the generated string global and its address,
while the call covers both immediate and allocating results.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
All source, lowering, concrete target-execution, and recursive-entry witnesses
for one non-tail natural emitted through `lean_cstr_to_nat`.
-/
structure CstrNaturalLetEdge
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
    CstrNaturalLetExecution runtime program primitives header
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

namespace CstrNaturalLetEdge

section

variable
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
    {value : Nat}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program
        runtime projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (range : ¬ value < UInt64.size)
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
        (clightModel program runtime)
        LP64ClightContext.context function functionStringTable)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program runtime)
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)

include located range valueShape valueStep literalRefinement objectType notTail
  compatibility stringGlobal stringAddress target namesNodup

/--
Construct the complete cstr-natural edge from an exact framed located entry,
the complete-program string boundary, and the resolved concrete runtime call.
It keeps what the call says about the memory after it, for instance the facts
that the counted simulation needs after the assignment.
-/
theorem ofDecimalLocatedEntry {post : Memory.State → Prop}
    (calls : ∀ pointerValue,
      LiteralStringArgumentMemory initialMemory pointerValue (toString value) →
        CstrToNatCall runtime initialMemory pointerValue value post) :
    ∃ outcome : CstrNaturalLetEdge runtime program primitives header
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next value clightTail,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.execution.targetExecution.runtimeOutcome.finalMemory := by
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
      NaturalCstrLiteralLowering.ofDecimalPrefixLowering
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
  rcases
      LiteralCallExecution.cstrArgumentsExecuteOfCast stringPointer
        stringLocalAbsent
        ((Concrete.Laws.pointerMemory program _).pointerCasted _ _ stringBlock _ initialMemory) with
    ⟨argument⟩
  rcases
      cstrNaturalLetExecution lowering valueShape valueStep
        literalRefinement objectType located.located.entry.invariant.state
        located.frame target argument namesNodup programStringMember
        destinationBlock destinationLookup calls with
    ⟨execution, kept⟩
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
  }, kept⟩

end

end CstrNaturalLetEdge

end CertiLean.CompCert.V318.Concrete.Runtime
