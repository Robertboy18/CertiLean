/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Scalar.Unbox
public import CertiLean.Simulation.Concrete.Data.Box
public import CertiLean.Simulation.Concrete.Data.CallAssign
public import CertiLean.Simulation.Concrete.Data.Unbox

/-!
# Unboxing a `UInt64`, a `USize`, a `Float` or a `Float32`

The box of these four types is a constructor object that holds the number in its scalar area, and
the emitter lowers `let y := unbox x` to

    { ; t = lean_unbox_<type>(x); } y = t;

This module proves the step of the `let` over the contracts of the four functions
(`Contract.objectUnboxEntries`), for every program that declares them by the prototypes of the
header:

* `UnboxMembers`: the program declares the four functions, and `UnboxMembers.ofHeaderBoundary` derives
  it from the certificate of a complete program and the declarations of its header;
* `UnboxEvaluation.exists_heap`: at such a type the source unbox reads a heap object;
* `objectUnbox_callRuns`: the call returns the number and keeps the memory, and the assignment to `y`
  stores it. It uses only the scalar fields of potential boxes (`BoxReads`), which
  are available in particular from the full scalar heap relation;
* `LocatedEntryRelation.objectUnboxLetSimulation`: the step of the `let` for every result relation,
  the case of `LocatedEntryRelation.unboxLetSimulationOf` at these types.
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
open CertiLean.EmitC.Correspondence (ScalarBoxingType)

/-- `UnboxMembers program`: the checked program `program` declares `lean_unbox_<type>` by its
prototype in the LP64 header (`ScalarBoxingHeaderClight.unboxSpec`), at every type whose box is no
tagged word (`taggedBoxType?`): `UInt64`, `USize`, `Float` and `Float32`. -/
def UnboxMembers (program : CheckedProgram) : Prop :=
  ∀ type : ScalarBoxingType, taggedBoxType? type.expr = false →
    ∃ identifier, LP64ClightContext.context.identifier type.unboxOperation = some identifier ∧
      (identifier,
        .function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (ScalarBoxingHeaderClight.unboxSpec LP64ClightContext.context type))) ∈
        program.input.definitions

/-- A checked program whose input is the program of a complete LP64 certificate declares the four
functions when the header of the certificate does. -/
theorem UnboxMembers.ofHeaderBoundary
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      CertiLean.EmitC.Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context header main)
    {program : CheckedProgram} (input_eq : program.input = certificate.program)
    (boundary : ∀ type : ScalarBoxingType, taggedBoxType? type.expr = false →
      Nonempty
        (ScalarBoxingHeaderClight.UnboxHeaderBoundaryCertificate LP64ClightContext.context header
          type)) :
    UnboxMembers program := by
  intro type object
  obtain ⟨declared⟩ := boundary type object
  exact ⟨declared.identifier, declared.identifier_eq,
    input_eq ▸ certificate.headerDefinition_mem declared.member⟩

/-- At a type whose box is no tagged word (`taggedBoxType?`), an unbox reads a heap object. -/
theorem UnboxEvaluation.exists_heap {type : ScalarBoxingType}
    (object : taggedBoxType? type.expr = false)
    {byteOrder : CertiLean.Runtime.ByteOrder} {value result : SourceValue}
    {source evaluated : CertiLean.Runtime.State}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder type.expr value source evaluated result) :
    ∃ address, value = .heap address := by
  generalize type.expr = expr at unbox object
  cases unbox <;> first
    | exact ⟨_, rfl⟩
    | exact absurd object (by decide)

/-- Every successful unbox of a heap value reads a constructor with no
object fields and at most one machine word of payload. -/
theorem UnboxEvaluation.small {source evaluated : CertiLean.Runtime.State}
    {address : SourceAddress} {type : Expr} {result : SourceValue}
    (unbox : CertiLean.Runtime.UnboxEvaluation .little type (.heap address) source evaluated result) :
    ∃ obj words bytes, source.heap address = some obj ∧
      obj.payload = .constructor [] words bytes ∧ 8 * words.length + bytes.length ≤ 8 := by
  cases unbox with
  | usize lookup _ payload => exact ⟨_, _, _, lookup, payload, by simp⟩
  | uint64 lookup _ payload stored | float lookup _ payload stored
  | float32 lookup _ payload stored =>
    refine ⟨_, _, _, lookup, payload, ?_⟩
    simp only [CertiLean.Runtime.Scalar.storedBytes?, CertiLean.Runtime.Scalar.storedBytesLE?,
      Option.some.injEq] at stored
    rw [← stored]
    simp

/-- The unbox depends on a single heap entry. -/
theorem UnboxEvaluation.atHeap {source evaluated : CertiLean.Runtime.State}
    {address : SourceAddress} {type : Expr} {result : SourceValue}
    (unbox : CertiLean.Runtime.UnboxEvaluation .little type (.heap address) source evaluated result)
    (heap : CertiLean.Runtime.Heap) (same : heap address = source.heap address) :
    CertiLean.Runtime.UnboxEvaluation .little type (.heap address)
      { source with heap } { source with heap } result := by
  cases unbox with
  | uint64 lookup tag payload stored => exact .uint64 (same.trans lookup) tag payload stored
  | usize lookup tag payload => exact .usize (same.trans lookup) tag payload
  | float lookup tag payload stored => exact .float (same.trans lookup) tag payload stored
  | float32 lookup tag payload stored => exact .float32 (same.trans lookup) tag payload stored

/-- Readback for just the objects that can represent heap boxes. In particular,
a larger constructor can still be waiting for some of its scalar setters. -/
def BoxReads (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address obj words bytes, source.heap address = some obj →
    obj.payload = .constructor [] words bytes → 8 * words.length + bytes.length ≤ 8 →
    ConstructorScalarRelation [] words bytes memory (allocation.embedding address)

/-- A complete scalar heap supplies the restricted readback. -/
theorem BoxReads.ofHeap {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State}
    (ready : EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory) :
    BoxReads allocation source memory :=
  fun address obj words bytes lookup payload _ => ready address obj [] words bytes lookup payload

/-- Restrict the scalar heap proof to the one box read by this call. -/
theorem BoxReads.objectUnbox {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {type : Expr} {result : SourceValue}
    (reads : BoxReads allocation source memory)
    (unbox : CertiLean.Runtime.UnboxEvaluation .little type (.heap address) source evaluated result) :
    evaluated = source ∧ ∃ scalar : AllocatingBoxedScalar,
      scalar.boxingType.expr = type ∧ result = .scalar scalar.sourceScalar ∧
      Contract.ObjectUnbox scalar.boxingType [.pointer (allocation.embedding address) Offset.zero]
        memory scalar.targetValue memory := by
  let heap : CertiLean.Runtime.Heap := fun i => if i = address then source.heap i else none
  have heapReady : EmbeddedConstructorScalarHeapRelation allocation.embedding heap memory := by
    intro i o fields ws bs found kind
    unfold heap at found
    split at found
    · subst i
      obtain ⟨obj, words, bytes, lookup, payload, size⟩ := UnboxEvaluation.small unbox
      rw [lookup] at found
      cases found
      rw [payload] at kind
      cases kind
      exact reads _ _ _ _ lookup payload size
    · cases found
  have step := UnboxEvaluation.atHeap unbox heap (by simp [heap])
  exact ⟨by cases unbox <;> rfl, (heapReady.objectUnbox step).2⟩

/-- The target value of a boxed number is related to its source number, in every world. -/
theorem AllocatingBoxedScalar.valueRelation (scalar : AllocatingBoxedScalar)
    (allocation : BlockAllocation) :
    allocation.ValueRelation (.scalar scalar.sourceScalar) scalar.targetValue := by
  cases scalar <;> exact ⟨by constructor, trivial⟩

/-- `lean_unbox_<type>` returns a number of the type of a boxed scalar in its C type. -/
theorem AllocatingBoxedScalar.canonical_unboxResult (scalar : AllocatingBoxedScalar) :
    Scalar.CanonicalFor
      (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context scalar.boxingType)
      scalar.targetValue := by
  cases scalar <;> trivial

/-- **The call of `lean_unbox_<type>` at a type whose box is an object.** The program declares the
function at `identifier` by its prototype in the header (`member`), the runtime includes the four
contracts (`includes`), and all possible boxes of `source` are readable in `memory`
(`reads`). Then the call and the assignment of its result do what the source unbox
says. -/
theorem objectUnbox_callRuns
    {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {type : ScalarBoxingType} (object : taggedBoxType? type.expr = false)
    {identifier : Clight.Ident}
    (member :
      (identifier,
        .function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (ScalarBoxingHeaderClight.unboxSpec LP64ClightContext.context type))) ∈
        program.input.definitions)
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    (reads : BoxReads allocation source memory) :
    UnboxCallRuns program runtime .little caller locals temps allocation source memory type.expr
      identifier (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context type)
      (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context type) := by
  intro value result evaluated target argument directContext loweringState declaration destination
    fresh destinationBlock unbox related argumentEvaluation absent destinationType destinationLookup
  obtain ⟨address, rfl⟩ := UnboxEvaluation.exists_heap object unbox
  have objectBlock : target = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp related).2
  subst objectBlock
  obtain ⟨rfl, scalar, typed, rfl, admitted⟩ := reads.objectUnbox unbox
  obtain rfl := ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective typed
  let resolution :=
    (globalEnvironment program runtime memory).resolveFunctionMember namesNodup member locals absent
  have external :
      runtime.externalCall (Contract.objectUnboxEntry scalar.boxingType).external
        [.pointer (allocation.embedding address) Offset.zero] memory runtime.emptyTrace
        scalar.targetValue memory :=
    includes.exact (Contract.objectUnboxEntry_mem scalar) admitted
  have byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type := by
    rw [destinationType]
    cases scalar <;> first
      | exact .long _ _
      | exact .float _ _
  obtain ⟨outcome, preserved, _, steps⟩ :=
    relation.readAssignment (temporary := scalar.targetValue) (converted := scalar.targetValue)
      (calledFunction :=
        RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (ScalarBoxingHeaderClight.unboxSpec LP64ClightContext.context scalar.boxingType))
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
        resolution.findFunction, rfl⟩
      (fun _ => ⟨_, .cons (.externalFunction external) (.single .returnState)⟩)
      (Memory.State.PreservesExistingBlocks.refl memory) destination destinationLookup byValue
      (fun castMemory => by
        rw [destinationType]
        exact (AllocatingBoxedScalar.canonical_unboxResult scalar).cast_eq castMemory)
      (scalar.valueRelation allocation)
  exact ⟨rfl, outcome, scalar.targetValue, preserved, steps⟩

/--
**The step of an unbox that reads an object, for every result relation.** A `let y := unbox x` at the
type `type`, whose box is no tagged word (`object`), from a located entry of the `let` at lexical
root `root` followed by the Clight statements `clightTail`, has a recursive generated-body
simulation when its continuation `next` has one from the entry after the call, at the same tail and
root (`nextSimulation`). The program has the generated-main definitions (`certificate`) and declares
the unbox helpers (`members`), the runtime includes their contracts (`includes`), the primitives are
little-endian and their unbox refines the concrete `UnboxEvaluation` (`boxing`), and the scalar
areas of all possible boxes are related to the memory (`reads`). It is
`unboxLetSimulationOf` with the call `objectUnbox_callRuns`.
-/
theorem LocatedEntryRelation.objectUnboxLetSimulation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (members : UnboxMembers program)
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {type : ScalarBoxingType}
    (object : taggedBoxType? type.expr = false)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = type.expr)
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (reads : BoxReads allocation sourceState targetMemory)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ {value : Runtime.Value} {childLowering : ToClight.State}
        {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        (outcome :
          LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
            targetLocals allocation sourceState sourceState targetMemory destination value),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState value →
        targetMemory.PreservesExistingBlocks outcome.callMemory →
        LocatedEntryRelation program runtime
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
          lowered.stringTable functionContinuation childLowering targetLocals childTemps
          outcome.laterAllocation outcome.finalMemory sourceJoins
          (sourceState.write declaration.fvarId value) next clightTail root →
        SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
        Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
          next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
            sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
            clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  obtain ⟨identifier, named, member⟩ := members type object
  have operation : Direct.unboxOperationName declaration.type = type.unboxOperation := by
    rw [declarationType]
    cases type <;> rfl
  have result : Direct.unboxOperationResultType declaration.type = type.surface := by
    rw [declarationType]
    cases type <;> first
      | rfl
      | exact absurd object (by decide)
  have lowering :
      ToClight.ofType LP64ClightContext.context type.surface =
        .ok (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context type) := by
    cases type <;> first
      | exact absurd object (by decide)
      | exact InitializationHeaderClight.ofType_size _
      | simp [ScalarBoxingType.surface, ScalarBoxingType.supported,
          Correspondence.SupportedType.surface, ToClight.ofType,
          ScalarBoxingHeaderClight.unboxResult, RuntimeHeaderClight.uint64Type,
          RuntimeHeaderClight.float64Type, RuntimeHeaderClight.float32Type, Pure.pure, Except.pure]
  exact unboxLetSimulationOf functionNames boxing valueShape (operation ▸ named)
    (result ▸ lowering)
    (by rw [declarationType]; exact type.supported.ofImpureType_eq_ok) lowering located
    (by
      rw [declarationType, littleEndian]
      exact objectUnbox_callRuns includes certificate.definitionNamesNodup object member
        located.entry.invariant.state reads)
    sourceTyped sourceExecution nextSimulation

end CertiLean.CompCert.V318.Concrete.Runtime
