/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ProjLet
public import CertiLean.Simulation.Let.BoxLowering
public import CertiLean.Simulation.Rows.Word

/-!
# Unboxing on the concrete model

The step `let y := unbox x`: at every type from the run of its call
(`LocatedEntryRelation.unboxLetSimulationOf`), and that run at the types whose box is a tagged word,
`UInt8`, `UInt16` and `UInt32` (`ScalarUnbox`). The types whose box is an object are in
`Simulation/Concrete/Data/UnboxObject.lean`.

The two halves of `let y : UInt32 := unbox x`:

* `ValueRelation.unboxUInt32`: a concrete `UInt32` unbox of a value represented
  by a target value reads a tagged immediate `.long (taggedWord payload)`, leaves
  the source state unchanged, and its result `UInt32.ofNat payload` is
  represented by `.int (UInt32.ofNat payload)`;
* `Represented.Inline.unboxUInt32Tagged`: the exact source-stage
  `lean_unbox_uint32` helper of the generated-main inline header, called on
  `.long (taggedWord payload)` with `payload < 2 ^ 63`, returns
  `.int (UInt32.ofNat payload)` under `function_entry1`.

`unboxUInt32Tagged` generalizes `Represented.Inline.unboxUInt32` from the boxed
words `taggedWord value.toNat` of a `UInt32` value to every tagged immediate the
value relation admits: the field of a constructor read by `oproj` has an object
type, so the relation bounds its payload only by `2 ^ 63`.

`GeneratedFunctionStateRelation.unboxUInt32Assignment` joins them with the
caller: the generated statement `{ ; t = lean_unbox_uint32(x); } y = t;`
executes the call and the destination assignment, with a `LetCallOutcome`
that re-establishes the block-world relation at the written source state.

`LocatedEntryRelation.unboxLetSimulation` (last section) is the
`let y := unbox x` step at every `ScalarUnbox` type (`UInt8`, `UInt16`, `UInt32`) for every
result relation, the unbox counterpart of `projectionLetSimulation` in `Data.ProjLet`;
`LocatedRecursiveWith.unboxLet` instantiates it for recursive generated-body
simulations at every root frame and invariant (`LocatedRecursiveWith`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)

/-- Pointer-to-word cast of a tagged immediate on LP64. -/
theorem taggedPointerCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat) :
    (clightModel program runtime).cast
        (.long (taggedWord payload))
        (InlineHeaderClight.objectPointerType ids)
        LeanObjectTagClight.uint64Type memory =
      some (.long (taggedWord payload)) := by
  rfl

/-- Shifting a tagged immediate right by one recovers its payload word. -/
theorem taggedShift
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    {payload : Nat}
    (fits : payload < 2 ^ 63) :
    (clightModel program runtime).binary .shiftRight
        (.long (taggedWord payload))
        LeanObjectTagClight.uint64Type
        ((clightModel program runtime).intValue (UInt32.ofNat 1))
        LeanObjectTagClight.signedIntType memory =
      some (.long (UInt64.ofNat payload)) := by
  simp [clightModel, Scalar.binary, Scalar.shift,
    FixedWord.shiftRight, FixedWord.toBits, FixedWord.unsigned, FixedWidth.unsigned,
    FixedWidth.shiftRight?,
    FixedWidth.unsignedShiftRight,
    LeanObjectTagClight.uint64Type, LeanObjectTagClight.signedIntType,
    classifyShift, typeConversion, removeAttributes, changeAttributes]
  apply UInt64.toNat.inj
  have oddFit : 2 * payload + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.mul_le_mul_left 2 fits) (Nat.le_of_eq (Nat.pow_succ' (m := 2) (n := 63)).symm))
  have word : (taggedWord payload).toNat = 2 * payload + 1 := by
    simp only [taggedWord, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt oddFit
  simp only [Word64.ofBits, UInt64.toNat_ofBitVec,
    BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, word,
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by decide))),
    Nat.mul_add_div (by decide : 2 > 0), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero]

/-- The `lean_unbox` return conversion preserves a 64-bit word. -/
theorem untaggedLongCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (word : UInt64) :
    (clightModel program runtime).cast
        (.long word)
        LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint64Type memory =
      some (.long word) := by
  rfl

/-- The `lean_unbox_uint32` result conversion keeps the low 32 bits. -/
theorem untaggedUInt32ResultCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat) :
    (clightModel program runtime).cast
        (.long (UInt64.ofNat payload))
        LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint32Type memory =
      some (.int (UInt32.ofNat payload)) := by
  simp [clightModel, Scalar.cast, classifyCast,
    LeanObjectTagClight.uint64Type, LeanObjectTagClight.uint32Type,
    Word64.toInt, Word64.lowWord]

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)

/--
The exact source-stage `lean_unbox` helper, called on a tagged immediate with
payload below `2 ^ 63`, returns the payload word and preserves every existing
block.
-/
theorem unboxTagged
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {payload : Nat}
    {initialMemory : Memory.State}
    (fits : payload < 2 ^ 63) :
    ∃ bodyMemory finalMemory,
      Nonempty
          (Clight1Execution.ObjectTag.UnboxExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids (.long (taggedWord payload)) (.long (UInt64.ofNat payload))
            initialMemory bodyMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.unboxFunction ids) _ _
      (.long (taggedWord payload)) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.taggedObjectPointerReadback
        program runtime (taggedWord payload))
  obtain ⟨finalMemory, execution, preservation⟩ :=
    ObjectTag.unboxWithCleanup
      program runtime locals temps entry parameter
      (Scalar.taggedPointerCast program runtime bodyMemory payload)
      (Scalar.taggedShift program runtime bodyMemory fits)
      (Scalar.untaggedLongCast program runtime bodyMemory
        (UInt64.ofNat payload))
  exact
    ⟨bodyMemory, finalMemory, execution, preservation⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)

/--
The exact source-stage `lean_unbox_uint32` wrapper, called on a tagged
immediate with payload below `2 ^ 63`, returns the low 32 bits
`UInt32.ofNat payload` of the payload and preserves every existing block.
-/
theorem unboxUInt32Tagged
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {payload : Nat}
    {initialMemory : Memory.State}
    (fits : payload < 2 ^ 63) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (CertiLean.EmitC.GeneratedMain.Clight1Execution.Inline.UnboxUInt32Execution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids (.long (taggedWord payload))
            (.long (UInt64.ofNat payload))
            (.int (UInt32.ofNat payload))
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.unboxUInt32Function ids) _ _
      (.long (taggedWord payload)) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.taggedObjectPointerReadback
        program runtime (taggedWord payload))
  let resolution :=
    certificate.unboxResolution runtime entry
  obtain
      ⟨nestedBodyMemory, callMemory, ⟨nestedExecution⟩,
        unboxPreservation⟩ :=
    Represented.ObjectTag.unboxTagged
      program runtime (initialMemory := bodyMemory) fits
  let callee :=
    nestedExecution.callee
      ids.secondCallTemporary locals temps
  obtain ⟨finalMemory, execution, preservation⟩ :=
    CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline.unboxUInt32WithCleanup
      program runtime locals temps entry
      (Scalar.wordSizeComparison program runtime bodyMemory)
      (Scalar.wordSizeTestFalse program runtime bodyMemory)
      parameter
      (Scalar.taggedObjectPointerIdentityCast
        program runtime bodyMemory (taggedWord payload))
      (by rfl)
      resolution callee
      (Scalar.untaggedUInt32ResultCast
        program runtime callMemory payload)
      unboxPreservation
  exact
    ⟨bodyMemory, callMemory, finalMemory, execution, preservation⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open Lean.Compiler.LCNF

/--
A concrete `UInt32` unbox of a source value represented by `target` in a block
world reads a tagged immediate: the source state is unchanged, `target` is
`.long (taggedWord payload)` with `payload < 2 ^ 63`, and the result
`.scalar (.uint32 (UInt32.ofNat payload))` is represented by
`.int (UInt32.ofNat payload)`.
-/
theorem BlockAllocation.ValueRelation.unboxUInt32
    {allocation : BlockAllocation}
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {value result : SourceValue}
    {source evaluated : CertiLean.Runtime.State}
    {target : Value}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder ImpureType.uint32 value
        source evaluated result)
    (related : allocation.ValueRelation value target) :
    evaluated = source ∧
      ∃ payload,
        payload < 2 ^ 63 ∧
          target = .long (taggedWord payload) ∧
          result = .scalar (.uint32 (UInt32.ofNat payload)) ∧
          allocation.ValueRelation result (.int (UInt32.ofNat payload)) := by
  generalize type_eq : ImpureType.uint32 = type at unbox
  cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
    ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
    ImpureType.float, ImpureType.float32] at type_eq)
  case uint32 payload =>
    have representation := related.representation
    cases representation with
    | tagged _ fits =>
        refine ⟨rfl, payload, ?_, rfl, rfl, ?_⟩
        · rw [CertiLean.Runtime.smallNatBound_lean64] at fits
          exact fits
        · exact ⟨.uint32 _, trivial⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open Lean.Compiler.LCNF

namespace GeneratedFunctionStateRelation

/--
A concrete `UInt32` unbox `let y := unbox x` under the identifiers of the
generated-main inline header, in a caller whose locals do not shadow
`lean_unbox_uint32`. If the argument expression evaluates to the target value
related to `x`, then the evaluated value is the source value and there is a
`LetCallOutcome`, whose call memory preserves every block of `memory`, such that,
under every continuation, the generated statement
`{ ; t = lean_unbox_uint32(argument); } y = t;` runs under `function_entry1` to `skip`
with `t` holding the outcome's assigned value.
-/
theorem unboxUInt32Assignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation
        Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {value result : SourceValue}
    {target : Value}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder ImpureType.uint32 value
        source evaluated result)
    (related : allocation.ValueRelation value target)
    {argument : Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals
        temps memory [argument]
        [InlineHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers]
        [target])
    (unboxAbsent :
      locals Program.GeneratedMainInlineHeader.identifiers.unboxUInt32 =
        none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      CertiLean.EmitC.Simulation.LetLocal directContext
        LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState LeanObjectTagClight.uint32Type)
    (destinationType :
      destination.generatedLocal.binding.type =
        LeanObjectTagClight.uint32Type)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection locals
            allocation source evaluated memory destination result,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (CertiLean.EmitC.Simulation.scalarBoxingClightStatement
                destination
                (.variable
                  Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
                  (ProjectionHeaderClight.unaryFunctionType
                    (InlineHeaderClight.objectPointerType
                      Program.GeneratedMainInlineHeader.identifiers)
                    LeanObjectTagClight.uint32Type))
                argument LeanObjectTagClight.uint32Type fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier outcome.resultValue)
              outcome.finalMemory) := by
  obtain ⟨rfl, payload, fits, rfl, rfl, resultRelated⟩ :=
    BlockAllocation.ValueRelation.unboxUInt32 unbox related
  obtain ⟨_, _, _, ⟨execution⟩, preservation⟩ :=
    CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline.unboxUInt32Tagged
      program runtime certificate (initialMemory := memory) fits
  let callee :=
    execution.callee (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 0)
      (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 1) fresh.identifier locals temps
  let resolution :
      CertiLean.EmitC.InternalFunctionExecution.Resolution
        (clightModel program runtime) locals memory
        Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
        (ProjectionHeaderClight.unaryFunctionType
          (InlineHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers)
          LeanObjectTagClight.uint32Type)
        (Clight1Header.unboxUInt32Function
          Program.GeneratedMainInlineHeader.identifiers) :=
    certificate.resolveInternal runtime rfl certificate.unboxUInt32Member
      unboxAbsent
  have canonical :
      Scalar.CanonicalFor LeanObjectTagClight.uint32Type
        (.int (UInt32.ofNat payload)) := by
    simp [Scalar.CanonicalFor, LeanObjectTagClight.uint32Type, Word32.cast]
  obtain ⟨outcome, preserved, result_eq, steps⟩ :=
    relation.readAssignment
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
        resolution.findFunction, rfl⟩
      (fun _ => ⟨_, callee.execute caller _⟩) preservation destination destinationLookup
      (by rw [destinationType]; exact .int _ _ _)
      (fun castMemory => by rw [destinationType]; exact canonical.cast_eq castMemory)
      resultRelated
  exact ⟨rfl, outcome, preserved, by rw [result_eq]; exact steps⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## The unbox step of recursive generated-body simulations

`LocatedRecursiveWith.unboxLet` extends a
recursive simulation (`LocatedRecursiveWith`) of a continuation `next` to
`let y := unbox x; next` at every scalar unbox type (`ScalarUnbox`) at the projection identifiers
of the generated-main inline header, for every checked program with the members of
`EmittedProgram.Certificate` and every primitive interface whose unbox field
refines the concrete `UnboxEvaluation` (`Runtime.BoxingRefinement`). The step has three parts:

* `unboxLowering`: the real emission of the `let` and its lowering at the LP64 context give the
  statement `{ ; t = f(x); } y = t;`, where `f` is the runtime function of the type of `y`, at
  every type;
* `unboxUInt32Argument`: its argument evaluates to the object read from `x`;
* `UnboxCallRuns`: the statement runs and returns the `LetCallOutcome` that
  `LocatedEntryRelation.afterLetCall` turns into a located entry of `next`. At `UInt32` this is
  `GeneratedFunctionStateRelation.unboxUInt32Assignment`.

The narrow unboxes `let y : UInt8 := unbox x` and `let y : UInt16 := unbox x` (`NarrowUnbox`)
are lowered to `{ ; t = lean_unbox(x); } y = t;`: the call of `lean_unbox` returns the payload
word of the tagged immediate `x` at `size_t`, and the assignment to `y` narrows it to the
unsigned C type of `y` (`NarrowUnbox.unbox`, `unboxNarrowAssignment`).
`Bool` results of closure applications reach the code in this form: the application returns a
boxed `Bool`, unboxed to `UInt8` before a branch. `ScalarUnbox` joins the two forms: its
`scalarUnboxAssignment` is the run at every scalar unbox type.

`LocatedEntryRelation.unboxLetSimulationOf` proves the step at every type and every result relation,
given the run of the call and a simulation of `next` from that entry, and
`LocatedEntryRelation.unboxLetSimulation` is its case at the `ScalarUnbox` types;
`LocatedRecursiveWith.unboxLet` instantiates it at every root frame and invariant.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A `let` of an unbox is never selected as a self tail call. -/
theorem isTailCall_let_unbox
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (value : declaration.value = .unbox valueId) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

/--
A concrete `UInt32` unbox reads a tagged immediate `.tagged payload` and
returns `.scalar (.uint32 payload.toUInt32)`.
-/
theorem UnboxEvaluation.tagged_of_uint32
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {value result : CertiLean.Runtime.Value}
    {source evaluated : CertiLean.Runtime.State}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder ImpureType.uint32 value
        source evaluated result) :
    ∃ payload,
      value = .tagged payload ∧ result = .scalar (.uint32 payload.toUInt32) := by
  generalize type_eq : ImpureType.uint32 = type at unbox
  cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
    ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
    ImpureType.float, ImpureType.float32] at type_eq)
  case uint32 payload => exact ⟨payload, rfl, rfl⟩

/-- An unbox reads an object, a tagged word or a heap object, at every type. -/
theorem UnboxEvaluation.isObject {byteOrder : CertiLean.Runtime.ByteOrder} {type : Expr}
    {value result : CertiLean.Runtime.Value} {source evaluated : CertiLean.Runtime.State}
    (unbox : CertiLean.Runtime.UnboxEvaluation byteOrder type value source evaluated result) :
    value.IsObject := by
  cases unbox <;> trivial

/-- An unbox returns a value of its type. -/
theorem UnboxEvaluation.generatedValueType {byteOrder : CertiLean.Runtime.ByteOrder} {type : Expr}
    {value result : CertiLean.Runtime.Value} {source evaluated : CertiLean.Runtime.State}
    (unbox : CertiLean.Runtime.UnboxEvaluation byteOrder type value source evaluated result) :
    GeneratedValueType result type := by
  cases unbox <;> exact .scalar _

/-- The LP64 context lowers `uint32_t` to the generated-main `uint32_t`. -/
theorem ofType_uint32_generatedMain :
    ToClight.ofType LP64ClightContext.context .uint32 =
      .ok LeanObjectTagClight.uint32Type := by
  simp [ToClight.ofType, LeanObjectTagClight.uint32Type, ToClight.intType,
    Pure.pure, Except.pure]

section UnboxLowering

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : FVarId}
    {sourceValue : CertiLean.Runtime.Value}

include program runtime directContext loweringState targetLocals targetTemps allocation memory
    valueId sourceValue

/--
The real emission of `let y := unbox x` is one assignment, at every type. Its LP64 lowering is
`{ ; t = f(x); } y = t;`: `f` is the runtime function of the type (`Direct.unboxOperationName`) at
its identifier (`named`), `t` a temporary of the type that `f` returns (`resultLowering`), and `x` is
read from its generated local.
-/
theorem unboxLowering
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (argumentRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (valueShape : declaration.value = .unbox valueId)
    {identifier : Clight.Ident} {resultType : Clight.CType}
    (named :
      LP64ClightContext.context.identifier (Direct.unboxOperationName declaration.type) =
        some identifier)
    (resultLowering :
      ToClight.ofType LP64ClightContext.context
          (Direct.unboxOperationResultType declaration.type) =
        .ok resultType)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType) :
    Direct.emitLet directContext declaration =
        .ok
          [scalarBoxingSurfaceStatement destination
            (Direct.runtimeFunctionWithPrototype (Direct.unboxOperationName declaration.type)
              (Direct.unboxOperationResultType declaration.type) [.leanObjectPointer])
            (.local argumentRead.sourceName argumentRead.sourceSurfaceType)
            (Direct.unboxOperationResultType declaration.type)] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarBoxingSurfaceStatement destination
            (Direct.runtimeFunctionWithPrototype (Direct.unboxOperationName declaration.type)
              (Direct.unboxOperationResultType declaration.type) [.leanObjectPointer])
            (.local argumentRead.sourceName argumentRead.sourceSurfaceType)
            (Direct.unboxOperationResultType declaration.type))).run loweringState =
        .ok
          (scalarBoxingClightStatement destination
            (.variable identifier
              (ProjectionHeaderClight.unaryFunctionType
                (InlineHeaderClight.objectPointerType
                  Program.GeneratedMainInlineHeader.identifiers)
                resultType))
            (ToClight.decayArray
              (ToClight.localExpr argumentRead.sourceBinding))
            resultType fresh,
            fresh.finalState) := by
  constructor
  · simpa [scalarBoxingSurfaceStatement,
      Direct.objectParameterTypes,
      Direct.runtimeCallWithPrototype] using
      SemanticBridge.emitLet_unbox_assignment valueShape
        destination.typeEmission argumentRead.argumentEmission
  · have typeLowering :
        ToClight.ofType LP64ClightContext.context
            (.function (Direct.unboxOperationResultType declaration.type)
              [.leanObjectPointer]) =
          .ok
            (ProjectionHeaderClight.unaryFunctionType
              (InlineHeaderClight.objectPointerType
                Program.GeneratedMainInlineHeader.identifiers)
              resultType) := by
      simp [ProjectionHeaderClight.unaryFunctionType, ToClight.ofType,
        ToClight.ofTypes, InlineHeaderClight.objectPointerType,
        ofType_objectPointer_generatedMain, resultLowering,
        Bind.bind, Pure.pure, Except.bind, Except.pure]
    have functionLowering :=
      ToClight.lower_global_expression LP64ClightContext.context loweringState
        (Direct.unboxOperationName declaration.type)
        (.function (Direct.unboxOperationResultType declaration.type) [.leanObjectPointer])
        identifier _ named typeLowering
    have leftLowering :=
      SemanticBridge.lower_local_lvalue LP64ClightContext.context
        loweringState destination.generatedLocal.binding
        (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType
        destination.generatedLocal.resolves destination.generatedLocal.kind
    have argumentLowering :=
      ScalarBoxing.lowerExprList_singleton LP64ClightContext.context
        loweringState
        (.local argumentRead.sourceName argumentRead.sourceSurfaceType)
        (ToClight.decayArray
          (ToClight.localExpr argumentRead.sourceBinding))
        argumentRead.toTargetRead.lowerExpression
    have assignmentLowering :=
      ToClight.lower_assignment_call_no_setup
        LP64ClightContext.context loweringState loweringState loweringState
        loweringState fresh.finalState
        (.local (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType)
        (Direct.runtimeFunctionWithPrototype (Direct.unboxOperationName declaration.type)
          (Direct.unboxOperationResultType declaration.type) [.leanObjectPointer])
        [.local argumentRead.sourceName argumentRead.sourceSurfaceType]
        (Direct.unboxOperationResultType declaration.type)
        (.variable
          (ToClight.localExpr destination.generatedLocal.binding))
        (.variable identifier
          (ProjectionHeaderClight.unaryFunctionType
            (InlineHeaderClight.objectPointerType
              Program.GeneratedMainInlineHeader.identifiers)
            resultType))
        [ToClight.decayArray
          (ToClight.localExpr argumentRead.sourceBinding)]
        resultType
        fresh.identifier
        (Direct.unboxOperationResultType_ne_void _)
        leftLowering
        (by
          simpa [Direct.runtimeFunctionWithPrototype,
            ProjectionHeaderClight.unaryFunctionType,
            ToClight.decayArray, Clight.Expr.typeOf] using functionLowering)
        argumentLowering resultLowering
        fresh.lower
    simpa [scalarBoxingSurfaceStatement,
      scalarBoxingClightStatement,
      ToClight.assignLValue] using assignmentLowering

/--
The argument `x` of the generated `lean_unbox_uint32` call evaluates, at its
object-pointer parameter type, to the target value read from the
object-pointer local `x`.
-/
theorem unboxUInt32Argument
    (argumentRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (sourceType : argumentRead.sourceSurfaceType = .leanObjectPointer) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory
      [ToClight.decayArray (ToClight.localExpr argumentRead.sourceBinding)]
      [InlineHeaderClight.objectPointerType
        Program.GeneratedMainInlineHeader.identifiers]
      [argumentRead.targetValue] :=
  .cons argumentRead.evaluation
    (argumentRead.toTargetRead.objectPointerCast sourceType) .nil

end UnboxLowering

/-- The impure types whose `unbox` the emitter lowers to `lean_unbox` followed by a narrowing
assignment: `UInt8` (the type of `Bool`) at the surface type `uint8_t` and the unsigned C size
`.i8`, and `UInt16` at `uint16_t` and `.i16`. -/
inductive NarrowUnbox : Expr → Surface.CType → Clight.IntSize → Prop
  | uint8 : NarrowUnbox ImpureType.uint8 .uint8 .i8
  | uint16 : NarrowUnbox ImpureType.uint16 .uint16 .i16

namespace NarrowUnbox

variable {type : Expr} {surface : Surface.CType} {size : Clight.IntSize}

/-- A narrow unbox type is emitted at its surface type. -/
theorem ofImpureType (narrow : NarrowUnbox type surface size) :
    Direct.ofImpureType type = .ok surface := by
  cases narrow <;> rfl

/-- A narrow unbox calls `lean_unbox`. -/
theorem operationName (narrow : NarrowUnbox type surface size) :
    Direct.unboxOperationName type = "lean_unbox" := by
  cases narrow <;> rfl

/-- A narrow unbox reads the result of `lean_unbox` at `size_t`. -/
theorem operationResultType (narrow : NarrowUnbox type surface size) :
    Direct.unboxOperationResultType type = .size := by
  cases narrow <;> rfl

/-- The LP64 context lowers the surface type of a narrow unbox to the unsigned C type of its
size. -/
theorem ofType (narrow : NarrowUnbox type surface size) :
    ToClight.ofType LP64ClightContext.context surface =
      .ok (.int size .unsigned Clight.noAttr) := by
  cases narrow <;> simp [ToClight.ofType, Pure.pure, Except.pure]

/-- The assignment of the `size_t` result of `lean_unbox` to the destination of a narrow unbox
keeps the low `size` bits of the word. -/
theorem resultCast (narrow : NarrowUnbox type surface size)
    (program : CheckedProgram) (runtime : Runtime.Interface) (memory : Memory.State)
    (word : UInt64) :
    (clightModel program runtime).cast (.long word) LeanObjectTagClight.uint64Type
        (.int size .unsigned Clight.noAttr) memory =
      some (.int (Word64.toInt size .unsigned word)) := by
  cases narrow <;>
    simp [clightModel, Scalar.cast, classifyCast, LeanObjectTagClight.uint64Type]

/--
A concrete narrow unbox of a source value represented by `target` in a block world reads a tagged
immediate: the source state is unchanged, the value is `.tagged payload` with
`payload < 2 ^ 63`, `target` is `.long (taggedWord payload)`, and the result has the generated
type `type` and is represented by the low `size` bits `Word64.toInt size .unsigned` of the
payload word.
-/
theorem unbox (narrow : NarrowUnbox type surface size)
    {allocation : BlockAllocation}
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {value result : SourceValue}
    {source evaluated : CertiLean.Runtime.State}
    {target : Value}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder type value source evaluated result)
    (related : allocation.ValueRelation value target) :
    evaluated = source ∧
      ∃ payload,
        payload < 2 ^ 63 ∧ value = .tagged payload ∧
          target = .long (taggedWord payload) ∧
          GeneratedValueType result type ∧
          allocation.ValueRelation result
            (.int (Word64.toInt size .unsigned (UInt64.ofNat payload))) := by
  cases narrow with
  | uint8 =>
    generalize type_eq : ImpureType.uint8 = unboxType at unbox
    cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
      ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
      ImpureType.float, ImpureType.float32] at type_eq)
    case uint8 payload =>
      have representation := related.representation
      cases representation with
      | tagged _ fits =>
          rw [CertiLean.Runtime.smallNatBound_lean64] at fits
          refine ⟨rfl, payload, fits, rfl, rfl, .scalar (.uint8 _), ?_⟩
          rw [CertiLean.Tactic.Header.UInt64.toInt_i8_unsigned]
          simpa using (⟨.uint8 _, trivial⟩ : allocation.ValueRelation
            (.scalar (.uint8 payload.toUInt8)) (.int payload.toUInt8.toUInt32))
  | uint16 =>
    generalize type_eq : ImpureType.uint16 = unboxType at unbox
    cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
      ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
      ImpureType.float, ImpureType.float32] at type_eq)
    case uint16 payload =>
      have representation := related.representation
      cases representation with
      | tagged _ fits =>
          rw [CertiLean.Runtime.smallNatBound_lean64] at fits
          refine ⟨rfl, payload, fits, rfl, rfl, .scalar (.uint16 _), ?_⟩
          rw [CertiLean.Tactic.Header.UInt64.toInt_i16_unsigned]
          simpa using (⟨.uint16 _, trivial⟩ : allocation.ValueRelation
            (.scalar (.uint16 payload.toUInt16)) (.int payload.toUInt16.toUInt32))

end NarrowUnbox

namespace GeneratedFunctionStateRelation

/--
A concrete narrow unbox `let y := unbox x` (`NarrowUnbox`) under the identifiers of the
generated-main inline header, in a caller whose locals do not shadow `lean_unbox`. If the argument
expression evaluates to the target value related to `x`, then the evaluated value is the source
value and there is a `LetCallOutcome`, whose call memory preserves every block of `memory`, such
that, under every continuation, the generated statement `{ ; t = lean_unbox(argument); } y = t;`
runs under `function_entry1` to `skip` with `t` holding `temporary` (the payload word) and `y`
the outcome's value, the low `size` bits of the word.
-/
theorem unboxNarrowAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation
        Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {type : Expr} {surface : Surface.CType} {size : Clight.IntSize}
    (narrow : NarrowUnbox type surface size)
    {value result : SourceValue}
    {target : Value}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder type value source evaluated result)
    (related : allocation.ValueRelation value target)
    {argument : Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals
        temps memory [argument]
        [InlineHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers]
        [target])
    (unboxAbsent :
      locals Program.GeneratedMainInlineHeader.identifiers.unbox = none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      CertiLean.EmitC.Simulation.LetLocal directContext
        LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState LeanObjectTagClight.uint64Type)
    (destinationType :
      destination.generatedLocal.binding.type = .int size .unsigned Clight.noAttr)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection locals
            allocation source evaluated memory destination result,
      ∃ temporary : Value,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (CertiLean.EmitC.Simulation.scalarBoxingClightStatement
                destination
                (.variable
                  Program.GeneratedMainInlineHeader.identifiers.unbox
                  (Program.GeneratedMainInlineHeader.identifiers.projection.unaryFunctionType
                    LeanObjectTagClight.uint64Type))
                argument LeanObjectTagClight.uint64Type fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier temporary)
              outcome.finalMemory) := by
  obtain ⟨rfl, payload, fits, _, rfl, _, resultRelated⟩ := narrow.unbox unbox related
  obtain ⟨_, _, ⟨execution⟩, preservation⟩ :=
    CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag.unboxTagged
      program runtime (initialMemory := memory) fits
  let callee := execution.callee fresh.identifier locals temps
  let resolution :
      CertiLean.EmitC.InternalFunctionExecution.Resolution
        (clightModel program runtime) locals memory
        Program.GeneratedMainInlineHeader.identifiers.unbox
        (Program.GeneratedMainInlineHeader.identifiers.projection.unaryFunctionType
          LeanObjectTagClight.uint64Type)
        (Clight1Header.unboxFunction Program.GeneratedMainInlineHeader.identifiers) :=
    certificate.resolveInternal runtime rfl certificate.unboxMember unboxAbsent
  obtain ⟨outcome, preserved, _, steps⟩ :=
    relation.readAssignment
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
        resolution.findFunction, rfl⟩
      (fun _ => ⟨_, callee.execute caller _⟩) preservation destination destinationLookup
      (by rw [destinationType]; exact .int _ _ _)
      (fun castMemory => by
        rw [destinationType]
        exact narrow.resultCast program runtime castMemory _)
      resultRelated
  exact ⟨rfl, outcome, _, preserved, steps⟩

end GeneratedFunctionStateRelation

/--
The scalar results of `unbox` that the emitter reads back through a runtime call into a temporary:
`narrow` (`UInt8` and `UInt16`, `lean_unbox` into a `size_t` temporary, then a narrowing
assignment) and `uint32` (`lean_unbox_uint32` into a `uint32_t` temporary). The indices are the
source type, the destination surface type and the destination Clight type.
-/
inductive ScalarUnbox : Expr → Surface.CType → Clight.CType → Type
  | narrow {type : Expr} {surface : Surface.CType} {size : Clight.IntSize} :
      NarrowUnbox type surface size → ScalarUnbox type surface (.int size .unsigned Clight.noAttr)
  | uint32 : ScalarUnbox ImpureType.uint32 .uint32 LeanObjectTagClight.uint32Type

namespace ScalarUnbox

variable {type : Expr} {surface : Surface.CType} {destinationClightType : Clight.CType}

/-- The runtime function a scalar unbox calls. -/
def name : ScalarUnbox type surface destinationClightType → String
  | .narrow _ => "lean_unbox"
  | .uint32 => "lean_unbox_uint32"

/-- The surface result type of the runtime function a scalar unbox calls. -/
def resultSurface : ScalarUnbox type surface destinationClightType → Surface.CType
  | .narrow _ => .size
  | .uint32 => .uint32

/-- The Clight type of the temporary that holds the result of the runtime call. -/
def temporaryType : ScalarUnbox type surface destinationClightType → Clight.CType
  | .narrow _ => LeanObjectTagClight.uint64Type
  | .uint32 => LeanObjectTagClight.uint32Type

/-- The generated-main identifier of the runtime function a scalar unbox calls. -/
def identifier : ScalarUnbox type surface destinationClightType → Clight.Ident
  | .narrow _ => Program.GeneratedMainInlineHeader.identifiers.unbox
  | .uint32 => Program.GeneratedMainInlineHeader.identifiers.unboxUInt32

/-- The runtime function that the emitter calls at a scalar unbox type. -/
theorem operationName (scalar : ScalarUnbox type surface destinationClightType) :
    Direct.unboxOperationName type = scalar.name := by
  cases scalar with
  | narrow narrow => exact narrow.operationName
  | uint32 => rfl

/-- The surface result type of this function. -/
theorem operationResultType (scalar : ScalarUnbox type surface destinationClightType) :
    Direct.unboxOperationResultType type = scalar.resultSurface := by
  cases scalar with
  | narrow narrow => exact narrow.operationResultType
  | uint32 => rfl

/-- The LP64 context resolves this function to its generated-main identifier. -/
theorem named (scalar : ScalarUnbox type surface destinationClightType) :
    LP64ClightContext.context.identifier (Direct.unboxOperationName type) =
      some scalar.identifier := by
  rw [scalar.operationName]
  cases scalar <;> rfl

/-- The LP64 context lowers the result type of this function to that of the temporary. -/
theorem resultLowering (scalar : ScalarUnbox type surface destinationClightType) :
    ToClight.ofType LP64ClightContext.context (Direct.unboxOperationResultType type) =
      .ok scalar.temporaryType := by
  rw [scalar.operationResultType]
  cases scalar with
  | narrow =>
      simp [resultSurface, temporaryType, ToClight.ofType, ToClight.sizeType,
        LeanObjectTagClight.uint64Type, Pure.pure, Except.pure]
  | uint32 => exact ofType_uint32_generatedMain

/-- A scalar unbox type is emitted at its surface type. -/
theorem ofImpureType (scalar : ScalarUnbox type surface destinationClightType) :
    Direct.ofImpureType type = .ok surface := by
  cases scalar with
  | narrow narrow => exact narrow.ofImpureType
  | uint32 => rfl

/-- The LP64 context lowers the surface type of a scalar unbox to its destination Clight type. -/
theorem ofType (scalar : ScalarUnbox type surface destinationClightType) :
    ToClight.ofType LP64ClightContext.context surface = .ok destinationClightType := by
  cases scalar with
  | narrow narrow => exact narrow.ofType
  | uint32 => exact ofType_uint32_generatedMain

end ScalarUnbox

namespace GeneratedFunctionStateRelation

/--
A concrete scalar unbox `let y := unbox x` (`ScalarUnbox`) under the identifiers of the
generated-main inline header, in a caller whose locals do not shadow its runtime function. If the
argument expression evaluates to the target value related to `x`, then the evaluated value is the
source value and there is a `LetCallOutcome`, whose call memory preserves every block of
`memory`, such that, under every continuation, the generated statement
`{ ; t = f(argument); } y = t;` runs under `function_entry1` to `skip` with `t` holding
`temporary` and `y` the outcome's value.
-/
theorem scalarUnboxAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation
        Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {type : Expr} {surface : Surface.CType} {destinationClightType : Clight.CType}
    (scalar : ScalarUnbox type surface destinationClightType)
    {value result : SourceValue}
    {target : Value}
    (unbox :
      CertiLean.Runtime.UnboxEvaluation byteOrder type value source evaluated result)
    (related : allocation.ValueRelation value target)
    {argument : Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals
        temps memory [argument]
        [InlineHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers]
        [target])
    (unboxAbsent :
      locals scalar.identifier = none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      CertiLean.EmitC.Simulation.LetLocal directContext
        LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState scalar.temporaryType)
    (destinationType :
      destination.generatedLocal.binding.type = destinationClightType)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection locals
            allocation source evaluated memory destination result,
      ∃ temporary : Value,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (CertiLean.EmitC.Simulation.scalarBoxingClightStatement
                destination
                (.variable
                  scalar.identifier
                  (Program.GeneratedMainInlineHeader.identifiers.projection.unaryFunctionType
                    scalar.temporaryType))
                argument scalar.temporaryType fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier temporary)
              outcome.finalMemory) := by
  cases scalar with
  | narrow narrow =>
      exact unboxNarrowAssignment program runtime certificate relation narrow unbox related
        argumentEvaluation unboxAbsent destination fresh destinationType destinationLookup
  | uint32 =>
      obtain ⟨evaluated_eq, outcome, preservation, steps⟩ :=
        unboxUInt32Assignment program runtime certificate relation unbox related
          argumentEvaluation unboxAbsent destination fresh destinationType destinationLookup
      exact ⟨evaluated_eq, outcome, outcome.resultValue, preservation, steps⟩

end GeneratedFunctionStateRelation

/-- **What the call of the runtime function of an unbox does**, from the memory `memory` of a
generated caller that is related to the source state `source`. The function at `identifier` returns a
value of the C type `resultType`. For every source unbox at `type`, every argument expression that
evaluates to the related target value, and every destination local of the C type
`destinationClightType`: the source state stays the same, and the generated statement
`{ ; t = f(argument); } y = t;` runs to `skip` and gives a `LetCallOutcome` whose call memory keeps
every existing block. It is the premise of `LocatedEntryRelation.unboxLetSimulationOf`, the step of
the `let` at every type. -/
def UnboxCallRuns (program : CheckedProgram) (runtime : Runtime.Interface)
    (byteOrder : CertiLean.Runtime.ByteOrder) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation) (source : CertiLean.Runtime.State) (memory : Memory.State)
    (type : Expr) (identifier : Clight.Ident) (resultType destinationClightType : Clight.CType) :
    Prop :=
  ∀ ⦃value result : SourceValue⦄ ⦃evaluated : CertiLean.Runtime.State⦄ ⦃target : Value⦄
    ⦃argument : Clight.Expr⦄ ⦃directContext : Direct.Context⦄ ⦃loweringState : ToClight.State⦄
    ⦃declaration : LetDecl .impure⦄
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState resultType)
    ⦃destinationBlock : Block⦄,
    CertiLean.Runtime.UnboxEvaluation byteOrder type value source evaluated result →
    allocation.ValueRelation value target →
    ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory [argument]
      [InlineHeaderClight.objectPointerType Program.GeneratedMainInlineHeader.identifiers]
      [target] →
    locals identifier = none →
    destination.generatedLocal.binding.type = destinationClightType →
    locals destination.generatedLocal.binding.identifier =
      some (destinationBlock, destination.generatedLocal.binding.type) →
    evaluated = source ∧
      ∃ (outcome :
          LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
            locals allocation source evaluated memory destination result)
        (temporary : Value),
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
          ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.executing caller
              (scalarBoxingClightStatement destination
                (.variable identifier
                  (ProjectionHeaderClight.unaryFunctionType
                    (InlineHeaderClight.objectPointerType
                      Program.GeneratedMainInlineHeader.identifiers)
                    resultType))
                argument resultType fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals (temps.set fresh.identifier temporary)
              outcome.finalMemory)

/-- The calls of `lean_unbox` and `lean_unbox_uint32` at the scalar unbox types
(`scalarUnboxAssignment`). -/
theorem ScalarUnbox.callRuns
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    {type : Expr} {surface : Surface.CType} {destinationClightType : Clight.CType}
    (scalar : ScalarUnbox type surface destinationClightType) :
    UnboxCallRuns program runtime byteOrder caller locals temps allocation source memory type
      scalar.identifier scalar.temporaryType destinationClightType :=
  fun _ _ _ _ _ _ _ _ destination fresh _ unbox related argumentEvaluation absent destinationType
      destinationLookup =>
    GeneratedFunctionStateRelation.scalarUnboxAssignment program runtime certificate relation scalar
      unbox related argumentEvaluation absent destination fresh destinationType destinationLookup

/-- No local of a function with emitted names has the name of a runtime function of an unbox. -/
theorem unboxIdentifierAbsent
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {function : Clight.Function} {type : Expr} {identifier : Clight.Ident}
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext function)
    (named :
      LP64ClightContext.context.identifier (Direct.unboxOperationName type) = some identifier) :
    identifier ∉ (function.parameters ++ function.variables).map Prod.fst :=
  functionNames.runtimeIdentifierAbsent _ identifier
    (RuntimeFunctionNames.generatedNameSeparation _ (by
      unfold Direct.unboxOperationName
      split <;> decide)) named

namespace LocatedEntryRelation

/--
**The `unbox` step at every type and every result relation.** A `let y := unbox x`, from a located
entry of the `let` at lexical root `root` followed by the Clight statements `clightTail`, a source
state typed by `directContext` and a source execution of the `let`, has a recursive generated-body
simulation followed by `clightTail` under `resultRelation` and `executionContinuation` when its
continuation `next` has one from the entry after the call, at the same tail and root
(`nextSimulation`). The emitter calls the runtime function of the type of `y` at `identifier`
(`named`), which returns a value of the C type `resultType` (`resultLowering`) and does what the
unbox says (`runs`). `boxing` says that the unbox field of `primitives` refines the concrete
`UnboxEvaluation`. The step keeps the result of the call in a temporary and assigns it to the
destination local; the source unbox leaves the state unchanged.
-/
theorem unboxLetSimulationOf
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {surface : Surface.CType} {identifier : Clight.Ident}
    {resultType destinationClightType : Clight.CType}
    (valueShape : declaration.value = .unbox valueId)
    (named :
      LP64ClightContext.context.identifier (Direct.unboxOperationName declaration.type) =
        some identifier)
    (resultLowering :
      ToClight.ofType LP64ClightContext.context
          (Direct.unboxOperationResultType declaration.type) =
        .ok resultType)
    (ofImpureType : Direct.ofImpureType declaration.type = .ok surface)
    (ofType : ToClight.ofType LP64ClightContext.context surface = .ok destinationClightType)
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (runs :
      UnboxCallRuns program runtime primitives.byteOrder lowered.function targetLocals targetTemps
        allocation sourceState targetMemory declaration.type identifier resultType
        destinationClightType)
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
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_unbox valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have unboxStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.unbox valueId) evaluatedState value := by
    simpa only [valueShape] using valueStep
  have inversion :
      ∀ {rt : RuntimeModel} {state state' : rt.State} {resultType : Expr}
        {result : rt.Value},
        EvalLet rt state resultType (.unbox valueId) state' result →
          ∃ input,
            rt.read state valueId = some input ∧
              rt.unbox resultType input state state' result := by
    intro rt state state' resultType result evaluation
    cases evaluation with
    | unbox sourceRead sourceUnbox => exact ⟨_, sourceRead, sourceUnbox⟩
  obtain ⟨input, sourceRead, sourceUnbox⟩ := inversion unboxStep
  have unbox :
      CertiLean.Runtime.UnboxEvaluation primitives.byteOrder
        declaration.type input sourceState evaluatedState value :=
    boxing.unbox _ _ _ _ _ sourceUnbox
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables valueId := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [valueShape] at letReady
    exact letReady.1
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have sourceSurfaceType :
      read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object sourceRead
      (by rintro _ rfl; exact UnboxEvaluation.isObject unbox) read.argumentEmission
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState resultType
  obtain ⟨prefixEmission, statementLowering⟩ :=
    unboxLowering destination read valueShape named resultLowering fresh
  have unboxAbsent : targetLocals identifier = none :=
    ClightSemantics.FunctionEntry1LocalAllocation.elim
      located.entry.invariant.localEntry.functionAllocation (·.localAbsent
      (unboxIdentifierAbsent functionNames named))
  have destinationSurfaceType :
      destination.destinationSurfaceType = surface :=
    Except.ok.inj (destination.typeEmission.symm.trans ofImpureType)
  have destinationType :
      destination.generatedLocal.binding.type = destinationClightType := by
    rw [← destinationSurfaceType] at ofType
    exact Except.ok.inj (destination.generatedLocal.typeTranslation.symm.trans ofType)
  obtain ⟨evaluated_eq, outcome, temporary, preservation, outcomeSteps⟩ :=
    runs destination fresh unbox read.valueRelated (unboxUInt32Argument read sourceSurfaceType)
      unboxAbsent destinationType destinationLookup
  subst evaluated_eq
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) := by
    intro localId sourceValue childRead
    exact
      sourceTyped.writeEmitted destination.localEmission
        destination.typeEmission (UnboxEvaluation.generatedValueType unbox) childRead
  obtain ⟨child⟩ :=
    nextSimulation outcome valueStep preservation
      (located.afterLetCall notTail prefixEmission statementLowering
        (by simp [scalarBoxingClightStatement,
          Clight.StatementList.declaredLabels,
          Clight.Statement.declaredLabels])
        outcome temporary)
      childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    outcomeSteps
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission
        child.simulation.emission)
      statementLowering steps (by simp [scalarBoxingClightStatement])⟩

/--
The scalar `unbox` step for every result relation: a `let y := unbox x` at a `ScalarUnbox` type
(`UInt8`, `UInt16` or `UInt32`), from a located entry of the `let` at lexical root `root` followed
by the Clight statements `clightTail`, at the projection identifiers of the generated-main inline
header, a source state typed by `directContext` and a source execution of the `let`, has a
recursive generated-body simulation followed by `clightTail` under `resultRelation` and
`executionContinuation` when its continuation `next` has one from the entry after the call, at the
same tail and root (`nextSimulation`). `certificate` gives the generated-main
definitions of the program, `functionNames` the function's emitted names, and `boxing` that the
unbox field of `primitives` refines the concrete `UnboxEvaluation`. The step calls the runtime
function of the unbox, keeps its result in a temporary and assigns it to the destination local;
the source unbox leaves the state unchanged.
-/
theorem unboxLetSimulation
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
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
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
  subst declarationType
  exact unboxLetSimulationOf functionNames boxing valueShape scalar.named scalar.resultLowering
    scalar.ofImpureType scalar.ofType located
    (scalar.callRuns certificate located.entry.invariant.state) sourceTyped sourceExecution
    nextSimulation

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
A `let y := unbox x` at a scalar unbox type (`scalar`, `ScalarUnbox`: `UInt8` and `UInt16`
through `lean_unbox` and a narrowing assignment, `UInt32` through `lean_unbox_uint32`) extends a
recursive simulation `LocatedRecursiveWith` of its continuation code at every root frame,
invariant and result relation to the `let`, under the same execution continuation, Clight tail and
lexical root, at the projection identifiers of the generated-main inline header, when the `let`
preserves the invariant (`preserves`, `LetPreservesWith`, `True` at `none`). `certificate` gives
the generated-main definitions of the program, `functionNames` the function's emitted names, and
`boxing` that the unbox field of `primitives` refines the concrete `UnboxEvaluation`. The step
calls the runtime function of `scalar` (`ScalarUnbox.name`), which preserves every existing block,
and assigns its result to the destination local, whose block is not reserved.
-/
theorem unboxLet
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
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
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root :=
  intro fun premises located sourceTyped holds rootExtension preserved sourceExecution =>
    LocatedEntryRelation.unboxLetSimulation certificate functionNames boxing scalar valueShape
      declarationType located sourceTyped sourceExecution
      fun outcome valueStep preservation childLocated childTyped nextExecution =>
        nextRecursive.elim premises childLocated childTyped (preserves.holds holds valueStep)
          (rootExtension.trans outcome.allocationExtension)
          ((preserved.existing premises preservation).assignLocation
            (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
            outcome.assignment)
          nextExecution

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
