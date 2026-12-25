/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.LiteralCall
import CertiLean.Simulation.Concrete.Layers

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

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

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

/-- When only the external-call rule is needed, any fresh object suffices. -/
private theorem anyFreshBlock (memory : Memory.State) :
    ∃ m, ObjectAllocationMemory memory m ∧ True := by
  obtain ⟨m, transition⟩ := ObjectAllocationMemory.exists_transition memory
  exact ⟨m, transition, trivial⟩

namespace CstrToNatOutcome

section

variable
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
        sourceState evaluatedState sourceValue)

include relation argumentMemory evaluation

/-- Execute a decimal conversion with a chosen allocation. The large branch retains the
additional facts established at that block, such as its count and MPZ header. -/
theorem executeWith {post : Memory.State → Prop}
    (freshBlock : ∃ m, ObjectAllocationMemory initialMemory m ∧ post m) :
    ∃ outcome : CstrToNatOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory pointerValue value
        sourceValue,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.finalMemory := by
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
      }, fun large => False.elim (Nat.not_le.mpr small large)⟩
  | natMPZ large =>
      obtain ⟨finalMemory, transition, kept⟩ := freshBlock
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
      }, fun _ => kept⟩

/--
Execute `lean_cstr_to_nat` from an exact generated decimal argument and a
world-related source state.
-/
theorem execute :
    Nonempty
      (CstrToNatOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory pointerValue value
        sourceValue) := by
  obtain ⟨outcome, _⟩ := executeWith
    relation argumentMemory evaluation
    (post := fun _ => True) (anyFreshBlock initialMemory)
  exact ⟨outcome⟩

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
        sourceState evaluatedState sourceValue)

include relation argument baseline namesNodup member evaluation

/-- Read the registered decimal bytes and keep the allocation postcondition. -/
theorem executeGeneratedArgumentWith {post : Memory.State → Prop}
    (freshBlock : ∃ m, ObjectAllocationMemory initialMemory m ∧ post m) :
    ∃ outcome : CstrToNatOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory argument.pointerValue value
        sourceValue,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.finalMemory :=
  executeWith relation
    (literalStringArgumentMemory_of_address
        program (CstrToNatRuntimeLayer.extend base) LP64ClightContext.context
        baseline namesNodup member argument.localAbsent argument.pointer)
    evaluation freshBlock

/--
Execute `lean_cstr_to_nat` from the exact generated Clight argument and the
complete program memory that contains its registered decimal string.
-/
theorem executeGeneratedArgument :
    Nonempty
      (CstrToNatOutcome base program projectionIds locals allocation
        sourceState evaluatedState initialMemory argument.pointerValue value
        sourceValue) := by
  obtain ⟨outcome, _⟩ := executeGeneratedArgumentWith
    relation argument baseline namesNodup member evaluation
    (post := fun _ => True) (anyFreshBlock initialMemory)
  exact ⟨outcome⟩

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
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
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
    (sourceValue : Runtime.Value) : Type
    extends LiteralCallAssignment program (CstrToNatRuntimeLayer.extend base)
      projectionIds caller locals temps allocation evaluatedState
      initialMemory destination fresh
      (LiteralCallLowering.cstrFunctionExpression header)
      [LiteralStringLowering.clightExpr LP64ClightContext.context
        (toString value) registration.identifier]
      base.emptyTrace sourceValue where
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

namespace CstrToNatAssignmentExecution

section

variable
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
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
            destination.generatedLocal.binding.type))

include relation frame target argument namesNodup member evaluation destinationKind
  destinationType destinationBlock destinationLookup

/-- Lift the chosen allocation through the call and the store into the generated local.
The postcondition concerns the memory immediately after the call. -/
theorem executeWith {post : Memory.State → Prop}
    (freshBlock : ∃ m, ObjectAllocationMemory initialMemory m ∧ post m) :
    ∃ outcome : CstrToNatAssignmentExecution base program header projectionIds
        caller locals temps allocation sourceState evaluatedState
        initialMemory destination value registration fresh sourceValue,
      Runtime.smallNatBound RuntimeLimits.lean64 ≤ value →
        post outcome.runtimeOutcome.finalMemory := by
  obtain ⟨runtimeOutcome, kept⟩ :=
    CstrToNatOutcome.executeGeneratedArgumentWith relation argument
      frame.toProgramMemoryBaseline namesNodup member evaluation freshBlock
  have sourceValueObject : Runtime.Value.IsObject sourceValue := by
    cases evaluation <;> trivial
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

/--
The exact generated call and local assignment preserve both the world-indexed
source relation and the initialized complete-program memory below the local
frame.
-/
theorem execute :
    Nonempty
      (CstrToNatAssignmentExecution base program header projectionIds
        caller locals temps allocation sourceState evaluatedState
        initialMemory destination value registration fresh sourceValue) := by
  obtain ⟨outcome, _⟩ := executeWith
    relation frame target argument namesNodup member evaluation
    destinationKind destinationType destinationBlock destinationLookup
    (post := fun _ => True) (anyFreshBlock initialMemory)
  exact ⟨outcome⟩

end

end CstrToNatAssignmentExecution

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of decimal naturals

This module joins the emitter's `lean_cstr_to_nat` branch to the
concrete external runtime layer. It retains the exact registered decimal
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
    (base : Runtime.Interface)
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
      caller locals temps allocation sourceState evaluatedState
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
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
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
        projectionIds caller locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) :
    ObjectLiteralLetExecution program (CstrToNatRuntimeLayer.extend base)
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
    {base : Runtime.Interface}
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
            destination.generatedLocal.binding.type))

include lowering valueShape valueStep literalRefinement objectType relation frame target
  argument namesNodup member destinationBlock destinationLookup

/-- Keep the decimal allocation witness beside the source literal evaluation. -/
theorem cstrNaturalLetExecutionWith {post : Memory.State → Prop}
    (freshBlock : ∃ m, ObjectAllocationMemory initialMemory m ∧ post m) :
    ∃ outcome : CstrNaturalLetExecution base program primitives header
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
    CstrToNatAssignmentExecution.executeWith relation frame target argument
      namesNodup member concrete destination.generatedLocal.kind
      destinationType destinationBlock destinationLookup freshBlock
  exact ⟨{
    lowering := lowering
    sourceEvaluation := valueStep
    concreteEvaluation := concrete
    objectType := objectType
    initialRelation := relation
    initialFrame := frame
    targetExecution := targetExecution
  }, kept⟩

/--
Assemble the cstr-natural edge from its checked lowering and
complete-program runtime evidence.
-/
theorem cstrNaturalLetExecution :
    Nonempty
      (CstrNaturalLetExecution base program primitives header
        projectionIds caller locals temps allocation sourceState
        evaluatedState sourceValue initialMemory destination value
        registration fresh) := by
  obtain ⟨outcome, _⟩ := cstrNaturalLetExecutionWith
    lowering valueShape valueStep literalRefinement objectType relation
    frame target argument namesNodup member destinationBlock
    destinationLookup
    (post := fun _ => True) (anyFreshBlock initialMemory)
  exact ⟨outcome⟩

end

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed cstr-natural let edges

This module packages the edge used when a natural literal is
emitted through `lean_cstr_to_nat`. The checked basic-block lowering determines
the decimal-string registration and fresh result temporary. The enclosing
function occurrence supplies the generated string global and its address,
while the concrete runtime layer covers both immediate and allocating results.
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
    (base : Runtime.Interface)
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
      projectionIds function targetLocals targetTemps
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

section

variable
    {base : Runtime.Interface}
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
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context function functionStringTable)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)

include located range valueShape valueStep literalRefinement objectType notTail
  compatibility stringGlobal stringAddress target namesNodup

/-- The let edge retains the chosen heap transition, including any facts needed
to restart the counted simulation after the assignment. -/
theorem ofDecimalLocatedEntryWith {post : Memory.State → Prop}
    (freshBlock : ∃ m, ObjectAllocationMemory initialMemory m ∧ post m) :
    ∃ outcome : CstrNaturalLetEdge base program primitives header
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
      cstrNaturalLetExecutionWith lowering valueShape valueStep
        literalRefinement objectType located.located.entry.invariant.state
        located.frame target argument namesNodup programStringMember
        destinationBlock destinationLookup freshBlock with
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

/--
Construct the complete cstr-natural edge from an exact framed located entry,
the complete-program string boundary, and the resolved concrete runtime call.
-/
theorem ofDecimalLocatedEntry :
    Nonempty
      (CstrNaturalLetEdge base program primitives header
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next value clightTail) := by
  obtain ⟨outcome, _⟩ := ofDecimalLocatedEntryWith
    located range valueShape valueStep literalRefinement objectType
    notTail compatibility stringGlobal stringAddress target namesNodup
    (post := fun _ => True) (anyFreshBlock initialMemory)
  exact ⟨outcome⟩

end

end CstrNaturalLetEdge

end CertiLean.CompCert.V318.Concrete.Runtime
