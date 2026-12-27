/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.CompCert.V318.Concrete.Laws
public import CertiLean.Simulation.Concrete.Reads
public import CertiLean.Simulation.Let.Scalar

import all Init.Data.Array.BasicAux
import all Init.Data.List.Control
import all Init.Data.List.Range
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Meta.Defs
import all Lean.Expr

/-!
# Discharged simulation laws

The laws of the abstract simulation proved on `clightModel`: the boxed-entry
certificate, casts of generated natural literals, pointer addition for boxed
arguments, case operators, and scalar-literal casts; and a concrete boxed
emission (`SeventeenArguments.boxedEntryEmission`) of the real emitter, whose
LP64 lowering is entered in the concrete model
(`SeventeenArguments.exists_boxedArgumentEntry`), which together inhabit
`RuntimeRefinement.BoxedDeclarationEntry`
(`SeventeenArguments.exists_boxedDeclarationEntry`).
-/

@[expose] public section

/-!
## Concrete casts for generated natural literals

This module packages the six successful LP64 integer conversions used when
natural literals are passed to Lean runtime functions.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The concrete CompCert model provides every generated natural-literal cast. -/
theorem generatedNatCasts
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    RuntimeRefinement.CompCertLp64GeneratedNatCastLaws
      (clightModel program runtime) where
  intToUInt8 := by
    intro bits memory
    refine ⟨.int (Word32.cast .i8 .unsigned bits), ?_⟩
    rfl
  longToUInt8 := by
    intro bits memory
    refine ⟨.int (Word64.toInt .i8 .unsigned bits), ?_⟩
    rfl
  intToUInt32 := by
    intro bits memory
    refine ⟨.int (Word32.cast .i32 .unsigned bits), ?_⟩
    rfl
  longToUInt32 := by
    intro bits memory
    refine ⟨.int (Word64.toInt .i32 .unsigned bits), ?_⟩
    rfl
  intToUInt64 := by
    intro bits memory
    refine ⟨.long (Word32.toLong .signed bits), ?_⟩
    rfl
  longToUInt64 := by
    intro bits memory
    refine ⟨.long bits, ?_⟩
    rfl

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete pointer addition for generated boxed arguments

This module proves the exact signed-`int` and signed-`long` pointer additions
used by boxed-argument subscripts on the LP64 target.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
The concrete CompCert model satisfies both pointer-addition equations used by
LP64 natural-literal subscripts.
-/
theorem generatedPointerAddition
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (clightContext : ToClight.Context)
    (targetEq :
      clightContext.target = Surface.TargetModel.lp64) :
    RuntimeRefinement.CompCertLp64GeneratedPointerAdditionLaws
      (clightModel program runtime) clightContext where
  target_eq := targetEq
  intLiteral := by
    intro memory block arrayOffset elementType index indexFit
    change
      Scalar.binary (Memory.scalarContext program.composites) .add
          (.pointer block arrayOffset)
          (ToClight.pointerType elementType)
          (.int (UInt32.ofNat index))
          (ToClight.intType .signed)
          memory =
        some
          (.pointer block
            (Offset.add arrayOffset
              (Offset.ofInt
                (sizeOf program.composites elementType *
                  Int.ofNat index))))
    simp only [Scalar.binary, Scalar.add, classifyAdd, typeConversion,
      removeAttributes, changeAttributes, Scalar.addPointerInt,
      Scalar.scaledOffset, Scalar.offsetOfWord32,
      Memory.scalarContext, Scalar.Context.sizeOf,
      ToClight.pointerType, ToClight.intType]
    rw [Word64.mul_repr_signedIndex
      (sizeOf program.composites elementType) indexFit]
    rfl
  longLiteral := by
    intro memory block arrayOffset elementType index _indexFit
    change
      Scalar.binary (Memory.scalarContext program.composites) .add
          (.pointer block arrayOffset)
          (ToClight.pointerType elementType)
          (.long (UInt64.ofNat index))
          (.long .signed Clight.noAttr)
          memory =
        some
          (.pointer block
            (Offset.add arrayOffset
              (Offset.ofInt
                (sizeOf program.composites elementType *
                  Int.ofNat index))))
    simp only [Scalar.binary, Scalar.add, classifyAdd, typeConversion,
      removeAttributes, changeAttributes, Scalar.addPointerLong,
      Scalar.scaledOffset, Memory.scalarContext, Scalar.Context.sizeOf,
      ToClight.pointerType]
    rw [Word64.mul_repr_nat
      (sizeOf program.composites elementType) index]
    rfl

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete generated-C boxed-entry certificate

This module assembles the independently proved scalar, pointer, memory, local
allocation, and function-entry laws into the single certificate consumed by
the boxed-entry simulation.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- All concrete CompCert 3.18 laws required by generated boxed entry. -/
theorem boxedEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (clightContext : ToClight.Context)
    (targetEq :
      clightContext.target = Surface.TargetModel.lp64) :
    RuntimeRefinement.CompCertV318BoxedEntryLaws
      (clightModel program runtime)
      clightContext
      (allocator program runtime) where
  assignmentSeparation :=
    assignmentSeparation program runtime
  castIdempotence :=
    castIdempotence program runtime
  classifyFunctionType := by
    intro argumentTypes resultType convention
    rfl
  pointerAddition :=
    generatedPointerAddition program runtime clightContext targetEq
  generatedNatCasts :=
    generatedNatCasts program runtime
  byValueAssignment :=
    byValueAssignment program runtime
  pointerMemory :=
    pointerMemory program runtime
  entryMemory :=
    functionEntry program runtime
  entryLocalBlocksInjective :=
    functionEntryLocalBlocksInjective program runtime
  entryPointerLocalStoresAvailable :=
    functionEntryPointerLocalStoresAvailable program runtime
  entryPreexistingBlockDistinctFromLocals :=
    functionEntryPreexistingBlockDistinctFromLocals program runtime

/--
The `pointer` form of `RuntimeRefinement.BoxedArgumentMemoryLaws` at `clightModel` and its
allocator, for every entry-local environment, `_args` type and incoming argument: the
pointer-memory laws `pointerMemory` and the injective `function_entry1` local blocks
`functionEntryLocalBlocksInjective`.
-/
theorem boxedArgumentMemoryLaws
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (clightType : Clight.CType)
    (argument : (clightModel program runtime).Value) :
    RuntimeRefinement.BoxedArgumentMemoryLaws (clightModel program runtime)
      (allocator program runtime) entryLocals clightType argument :=
  .pointer (pointerMemory program runtime) (functionEntryLocalBlocksInjective program runtime)

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## A concrete boxed emission

`SeventeenArguments.boxedEntryEmission` inhabits
`RuntimeRefinement.BoxedEntryEmission`: the declaration `first._boxed` takes
seventeen object parameters, one more than `closureMaxArgs = 16`, so the real
`Direct.emitFunctionDefinition` emits it with the single parameter `_args`, and
the LP64 Clight context lowers that parameter. The emission is computed by the
kernel. The LP64 lowering of the emitted definition (`lowered`,
`lowerFunction_eq`) has the single parameter `_args` of type `lean_object **`
(`lowered_parameters`), so in the concrete CompCert 3.18 model it is entered
by `FunctionEntry1` from every memory with every pointer as `_args`
(`exists_functionEntry1`), an instance of `RuntimeRefinement.BoxedArgumentEntry`
(`exists_boxedArgumentEntry`). Together with the concrete boxed-entry laws
they inhabit `RuntimeRefinement.BoxedDeclarationEntry`
(`exists_boxedDeclarationEntry`).
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The object parameters `x.1`, ..., `x.17`, with free variables `_uniq.1`, ...,
`_uniq.17`. -/
def parameters : Array (Param .impure) :=
  (Array.range 17).map fun index => {
    fvarId := { name := .num `_uniq (index + 1) }
    binderName := .num `x (index + 1)
    type := .const `tobj []
    borrow := false }

/-- The body: return the first parameter. -/
def code : Code .impure :=
  .return { name := .num `_uniq 1 }

/-- The boxed declaration `first._boxed` with the seventeen parameters. -/
def declaration : Decl .impure where
  name := `first._boxed
  levelParams := []
  type := .const `tobj []
  params := parameters
  value := .code code
  inlineAttr? := none

/-- The emitter's record of `first._boxed`: an ordinary function with a boxed
name. -/
def info : Direct.FunctionInfo where
  signature := declaration.toSignature
  cName := "l_first___boxed"
  declarationCName := "l_first___boxed"
  initName := "_init_l_first___boxed"
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary
  boxedName := true

/-- The local table of the parameters. -/
def locals : Resolve.LocalTable where
  params := parameters.toList.map fun parameter =>
    (parameter.fvarId, parameter)

/-- The LP64 emission context that knows only `first._boxed`. -/
def context : Direct.Context where
  localName := Resolve.surfaceLocalName? locals
  localType := Resolve.localType? locals
  functionInfo name := if name == declaration.name then some info else none
  joinInfo _ := none
  currentFunction := default
  currentParameters := #[]
  closureMaxArgs := 16
  target := .lp64
  targetValid := by
    simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
      Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  inlineExpansion _ _ _ := none

/-- The C definition the emitter produces for `first._boxed` (the fallback
branch is never taken, by `emitFunctionDefinition_eq`). -/
def definition : Surface.FunctionDefinition :=
  match Direct.emitFunctionDefinition context declaration with
  | .ok (some definition) => definition
  | _ =>
      { linkage := .internal, result := .void, name := "", parameters := [],
        emptyParameterStyle := .void, body := [] }

/-- The emitter produces `definition` for `first._boxed`. -/
theorem emitFunctionDefinition_eq :
    Direct.emitFunctionDefinition context declaration =
      .ok (some definition) := by
  have succeeds :
      (match Direct.emitFunctionDefinition context declaration with
        | .ok (some _) => true
        | _ => false) = true := by
    decide +kernel
  unfold definition
  revert succeeds
  rcases Direct.emitFunctionDefinition context declaration with _ | _ | _ <;>
    simp

/-- The Clight type `lean_object **` in the LP64 context. -/
def argumentsType : Clight.CType :=
  .pointer
    (.pointer LP64ClightContext.context.leanObjectType Clight.noAttr)
    Clight.noAttr

/-- `first._boxed` is a boxed emission in the LP64 contexts. -/
theorem boxedEntryEmission :
    RuntimeRefinement.BoxedEntryEmission
      { context with
        currentFunction := declaration.name
        currentParameters := declaration.params }
      context declaration LP64ClightContext.context definition info code
      (LP64ClightContext.sourceIdentifier "_args") argumentsType where
  context_eq := rfl
  requireFunction_eq := by
    simp [Direct.requireFunction, context, info, Pure.pure, Except.pure]
  active := by decide
  value_eq := rfl
  boxed := by decide +kernel
  emit_eq := emitFunctionDefinition_eq
  identifier_eq := rfl
  ofType_eq := by
    simp [argumentsType, Surface.CType.leanObjectPointer, ToClight.ofType,
      ToClight.pointerType, Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The Clight function the LP64 lowering produces for `definition` (the
fallback branch is never taken, by `lowerFunction_eq`). -/
def lowered : ToClight.LoweredFunction :=
  match ToClight.lowerFunction LP64ClightContext.context definition with
  | .ok lowered => lowered
  | .error _ =>
      { function :=
          { returnType := .void
            callingConvention := Clight.defaultCallingConvention
            parameters := []
            variables := []
            temporaries := []
            body := .skip }
        stringTable := {}
        stringGlobals := [] }

/-- The LP64 lowering of `definition` produces `lowered`. -/
theorem lowerFunction_eq :
    ToClight.lowerFunction LP64ClightContext.context definition =
      .ok lowered := by
  have succeeds :
      (match ToClight.lowerFunction LP64ClightContext.context definition with
        | .ok _ => true
        | .error _ => false) = true := by
    decide +kernel
  unfold lowered
  revert succeeds
  rcases ToClight.lowerFunction LP64ClightContext.context definition with _ | _ <;>
    simp

/-- The lowered `first._boxed` has the single parameter `_args` of type
`lean_object **`. -/
theorem lowered_parameters :
    lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "_args", argumentsType)] := by
  kernel_rfl

/-- The parameter and the addressable locals of the lowered `first._boxed`
have distinct identifiers. -/
theorem lowered_namesNodup :
    ((lowered.function.parameters ++ lowered.function.variables).map
      Prod.fst).Nodup := by
  decide +kernel

/-- In the concrete CompCert 3.18 model, the lowered `first._boxed` can be
entered from every memory with every pointer as its argument `_args`: there
are local and temporary environments and an entry memory related to them by
`FunctionEntry1`. -/
theorem exists_functionEntry1
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (arrayBlock : Block)
    (arrayOffset : Offset) :
    ∃ locals temps entryMemory,
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        lowered.function [.pointer arrayBlock arrayOffset] memory
        locals temps entryMemory :=
  functionEntry_nonempty program runtime lowered.function _ memory
    lowered_namesNodup
    (by
      rw [lowered_parameters]
      intro parameter member
      simp only [List.mem_singleton] at member
      subst member
      exact .pointer _ _)
    (by rw [lowered_parameters]; rfl)

/-- `BoxedArgumentEntry` has an instance in the concrete CompCert 3.18 model:
the lowered `first._boxed` entered by `functionEntry1` from every memory with
every pointer as `_args`. -/
theorem exists_boxedArgumentEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (arrayBlock : Block)
    (arrayOffset : Offset) :
    ∃ locals temps entryMemory,
      RuntimeRefinement.BoxedArgumentEntry
        (clightModel program runtime)
        (allocator program runtime)
        (ClightSemantics.functionEntry1
          (clightModel program runtime) (allocator program runtime))
        lowered.function [.pointer arrayBlock arrayOffset]
        arrayBlock arrayOffset memory locals temps entryMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    exists_functionEntry1 program runtime memory arrayBlock arrayOffset
  exact ⟨locals, temps, entryMemory, rfl, entry, rfl⟩

/-- `BoxedDeclarationEntry` has an instance in the concrete CompCert 3.18
model: `first._boxed` emitted in the LP64 contexts, with the concrete
boxed-entry laws, and its lowering entered by `functionEntry1` from the memory
`memory.allocate low high` with a pointer into the block that allocation
returns as `_args`. -/
theorem exists_boxedDeclarationEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (low high : Int)
    (arrayOffset : Offset) :
    ∃ locals temps entryMemory,
      RuntimeRefinement.BoxedDeclarationEntry
        (clightModel program runtime)
        (allocator program runtime)
        (ClightSemantics.functionEntry1
          (clightModel program runtime) (allocator program runtime))
        { context with
          currentFunction := declaration.name
          currentParameters := declaration.params }
        context declaration LP64ClightContext.context definition info code
        (LP64ClightContext.sourceIdentifier "_args") argumentsType
        lowered.function [.pointer (memory.allocate low high).2 arrayOffset]
        (memory.allocate low high).2 arrayOffset (memory.allocate low high).1
        locals temps entryMemory := by
  obtain ⟨locals, temps, entryMemory, entered⟩ :=
    exists_boxedArgumentEntry program runtime (memory.allocate low high).1
      (memory.allocate low high).2 arrayOffset
  exact ⟨locals, temps, entryMemory, {
    compatibility :=
      RuntimeRefinement.NatLiteralTargetSupport.lp64.toCompatibility rfl
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    compCertLaws := boxedEntry program runtime LP64ClightContext.context rfl
    emission := boxedEntryEmission
    entered := entered
    arrayBlockValid := Memory.State.allocate_validBlock_new memory low high }⟩

end CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments

/-!
## Concrete case operators

This module discharges the scalar switch and equality laws used by
LCNF case lowering from the executable CompCert 3.18 mirror. The statements
are specialized to the exact LP64 lowering context used by generated Lean C.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.CaseOperators

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

private theorem switch_uint8
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt8) :
    (clightModel program runtime).switchArgument
        ((clightModel program runtime).intValue value.toUInt32)
        (.int .i8 .unsigned Clight.noAttr) =
      some (Int.ofNat value.toNat) := by
  rfl

private theorem switch_uint16
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt16) :
    (clightModel program runtime).switchArgument
        ((clightModel program runtime).intValue value.toUInt32)
        (.int .i16 .unsigned Clight.noAttr) =
      some (Int.ofNat value.toNat) := by
  rfl

private theorem switch_uint32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt32) :
    (clightModel program runtime).switchArgument
        ((clightModel program runtime).intValue value)
        (ToClight.intType .unsigned) =
      some (Int.ofNat value.toNat) := by
  rfl

private theorem switch_uint64
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt64) :
    (clightModel program runtime).switchArgument
        ((clightModel program runtime).longValue value)
        (.long .unsigned Clight.noAttr) =
      some (Int.ofNat value.toNat) := by
  rfl

/-- A word of `w` bits equals the literal `BitVec.ofNat w pivotTag` of a tag below `2 ^ w`
exactly when the tag is the word's value. At `w = 32` and `w = 64` (after
`UInt32.toBitVec_ofNat'`, `UInt64.toBitVec_ofNat'`) this is the equality test of a `UInt32` or
`UInt64` scrutinee with a case tag. -/
theorem bitVec_eq_ofNat_iff {w : Nat} (value : BitVec w) {pivotTag : Nat}
    (fit : pivotTag < 2 ^ w) :
    value = BitVec.ofNat w pivotTag ↔ pivotTag = value.toNat := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  exact eq_comm

private theorem uint32_zeroExtend_eq_literal_iff
    (value : UInt32)
    {pivotTag : Nat}
    (fit : pivotTag < 2 ^ 64) :
    BitVec.setWidth 64 value.toBitVec =
        (UInt64.ofNat pivotTag).toBitVec ↔
      pivotTag = value.toNat := by
  constructor
  · intro equality
    have natEquality := congrArg BitVec.toNat equality
    have leftNat :
        (BitVec.setWidth 64 value.toBitVec).toNat =
          value.toNat :=
      BitVec.toNat_setWidth_of_le (b := value.toBitVec) (by omega)
    have rightNat :
        (UInt64.ofNat pivotTag).toBitVec.toNat =
          pivotTag :=
      UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt fit)
    rw [leftNat, rightNat] at natEquality
    exact natEquality.symm
  · intro equality
    subst pivotTag
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le
      (b := value.toBitVec) (by omega)]
    have valueFits64 : value.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (UInt32.toNat_lt value) (Nat.pow_le_pow_right (by decide) (by decide))
    exact (UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt valueFits64)).symm

section LawfulBEqFirst

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. The local instances below find it through `LawfulBEq.toReflBEq` and the decidable
equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

private theorem equal_uint32_int
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt32)
    {pivotTag : Nat}
    {conditionValue : Value}
    {targetMemory : Memory.State}
    (fit : pivotTag < 2 ^ 31)
    (binary :
      (clightModel program runtime).binary .equal
          (.int value)
          (ToClight.intType .unsigned)
          (.int (UInt32.ofNat pivotTag))
          (ToClight.intType .signed)
      targetMemory =
        some conditionValue) :
    (clightModel program runtime).boolValue conditionValue
        (ToClight.intType .signed) targetMemory =
      some (pivotTag == value.toNat) := by
  simp [
    clightModel,
    Scalar.binary,
    Scalar.compare,
    Scalar.binaryArithmetic,
    Scalar.evaluateWord,
    Scalar.cast,
    Scalar.valueOfBool,
    Scalar.boolValue,
    Scalar.compareWord,
    ToClight.intType,
    typeConversion,
    removeAttributes,
    changeAttributes,
    classifyCompare,
    classifyBinaryArithmetic,
    binaryArithmeticType,
    classifyCast,
    classifyBool,
    Scalar.comparisonOfOperation,
    FixedWord.equal,
    FixedWidth.equal] at binary ⊢
  subst conditionValue
  -- `fit` widened without `omega`: 2 ^ 31 <= 2 ^ 32 is `Nat.pow_le_pow_right` and computes no power.
  have fit32 : pivotTag < 2 ^ 32 :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by decide))
  simp only [UInt32.toBitVec_ofNat', bitVec_eq_ofNat_iff value.toBitVec fit32,
    UInt32.toNat_toBitVec]
  by_cases equality : pivotTag = value.toNat
  · simp [equality, Word32.one, Word32.zero]
    decide
  · simp [equality]

private theorem equal_uint32_long
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt32)
    {pivotTag : Nat}
    {conditionValue : Value}
    {targetMemory : Memory.State}
    (fit : pivotTag < 2 ^ 63)
    (binary :
      (clightModel program runtime).binary .equal
          (.int value)
          (ToClight.intType .unsigned)
          (.long (UInt64.ofNat pivotTag))
          (.long .signed Clight.noAttr)
      targetMemory =
        some conditionValue) :
    (clightModel program runtime).boolValue conditionValue
        (ToClight.intType .signed) targetMemory =
      some (pivotTag == value.toNat) := by
  simp [
    clightModel,
    Scalar.binary,
    Scalar.compare,
    Scalar.binaryArithmetic,
    Scalar.evaluateWord,
    Scalar.cast,
    Scalar.valueOfBool,
    Scalar.boolValue,
    Scalar.compareWord,
    ToClight.intType,
    typeConversion,
    removeAttributes,
    changeAttributes,
    classifyCompare,
    classifyBinaryArithmetic,
    binaryArithmeticType,
    classifyCast,
    classifyBool,
    Scalar.comparisonOfOperation,
    Word32.toLong,
    FixedWord.equal,
    FixedWidth.equal] at binary ⊢
  subst conditionValue
  -- `fit` widened without `omega`, as in `equal_uint32_int`.
  have fit64 : pivotTag < 2 ^ 64 :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by decide))
  simp only [
    uint32_zeroExtend_eq_literal_iff
      (pivotTag := pivotTag) value fit64]
  by_cases equality : pivotTag = value.toNat
  · simp [equality]; decide
  · simp [equality]

/--
Concrete LP64 case-operator laws for the exact generated-C model.
-/
theorem laws
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    CompCertLp64CaseOperatorLaws
      (clightModel program runtime) LP64ClightContext.context where
  target_eq := rfl
  switch_uint8 := switch_uint8 program runtime
  switch_uint16 := switch_uint16 program runtime
  switch_uint32 := switch_uint32 program runtime
  switch_uint64 := switch_uint64 program runtime
  equal_uint8 := by
    refine {
      intLiteral := ?_
      longLiteral := ?_
    }
    · intro value
      exact equal_uint32_int program runtime value.toUInt32
    · intro value
      exact equal_uint32_long program runtime value.toUInt32
  equal_uint16 := by
    refine {
      intLiteral := ?_
      longLiteral := ?_
    }
    · intro value
      exact equal_uint32_int program runtime value.toUInt32
    · intro value
      exact equal_uint32_long program runtime value.toUInt32
  equal_uint32 := by
    refine {
      intLiteral := ?_
      longLiteral := ?_
    }
    · exact equal_uint32_int program runtime
    · exact equal_uint32_long program runtime
  equal_uint64 := by
    refine {
      intLiteral := ?_
      longLiteral := ?_
    }
    · intro value pivotTag conditionValue targetMemory fit binary
      simp [
        clightModel,
        Scalar.binary,
        Scalar.compare,
        Scalar.binaryArithmetic,
        Scalar.evaluateWord,
        Scalar.cast,
        Scalar.valueOfBool,
        Scalar.boolValue,
        Scalar.compareWord,
        ToClight.intType,
        typeConversion,
        removeAttributes,
        changeAttributes,
        classifyCompare,
        classifyBinaryArithmetic,
        binaryArithmeticType,
        classifyCast,
        classifyBool,
        Scalar.comparisonOfOperation,
        Word32.toLong_signed_ofNat fit,
        FixedWord.equal,
        FixedWidth.equal] at binary ⊢
      injection binary with binary
      subst conditionValue
      -- `fit` widened without `omega`, as in `equal_uint32_int`.
      have fit64 : pivotTag < 2 ^ 64 :=
        Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by decide))
      simp only [UInt64.toBitVec_ofNat', bitVec_eq_ofNat_iff value.toBitVec fit64,
        UInt64.toNat_toBitVec]
      by_cases equality : pivotTag = value.toNat
      · simp [equality]; decide
      · simp [equality]
    · intro value pivotTag conditionValue targetMemory fit binary
      simp [
        clightModel,
        Scalar.binary,
        Scalar.compare,
        Scalar.binaryArithmetic,
        Scalar.evaluateWord,
        Scalar.cast,
        Scalar.valueOfBool,
        Scalar.boolValue,
        Scalar.compareWord,
        ToClight.intType,
        typeConversion,
        removeAttributes,
        changeAttributes,
        classifyCompare,
        classifyBinaryArithmetic,
        binaryArithmeticType,
        classifyCast,
        classifyBool,
        Scalar.comparisonOfOperation,
        FixedWord.equal,
        FixedWidth.equal] at binary ⊢
      injection binary with binary
      subst conditionValue
      -- `fit` widened without `omega`, as in `equal_uint32_int`.
      have fit64 : pivotTag < 2 ^ 64 :=
        Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by decide))
      simp only [UInt64.toBitVec_ofNat', bitVec_eq_ofNat_iff value.toBitVec fit64,
        UInt64.toNat_toBitVec]
      by_cases equality : pivotTag = value.toNat
      · simp [equality]; decide
      · simp [equality]

end LawfulBEqFirst

end CertiLean.CompCert.V318.Concrete.Laws.CaseOperators

/-!
## Concrete scalar-literal casts

This module discharges the five finite CompCert cast computations used by
unboxed literal assignments on the exact LP64 lowering target.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The unsigned cast to `uint8_t` (`bits = 8`) or `uint16_t` (`bits = 16`) keeps every word below
`2 ^ bits`. -/
theorem cast_unsigned_of_lt {size : Clight.IntSize} {bits : Nat} {value : UInt32}
    (width : size = .i8 ∧ bits = 8 ∨ size = .i16 ∧ bits = 16) (small : value.toNat < 2 ^ bits) :
    Word32.cast size .unsigned value = value := by
  rcases width with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth] <;> omega

/-- The concrete LP64 model implements every generated scalar-literal cast. -/
theorem scalarLiteralCasts
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ScalarLiteralCastLaws
      (clightModel program runtime) LP64ClightContext.context where
  uint8 := by
    intro value memory
    have fit : value.toNat < 2 ^ 31 := by
      have bound := UInt8.toNat_lt value
      omega
    simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
      LiteralLowering.emittedIntegerLiteralClightExpr,
      Surface.integerLiteralType, Surface.fitsSignedDecimal,
      LP64ClightContext.context, Surface.IntegerModel.lp64,
      Surface.TargetModel.lp64, fit,
      Clight.Expr.typeOf, ToClight.intType,
      clightModel, Scalar.cast, classifyCast,
      cast_unsigned_of_lt (value := value.toUInt32) (.inl ⟨rfl, rfl⟩) (by simpa using UInt8.toNat_lt value)]
  uint16 := by
    intro value memory
    have fit : value.toNat < 2 ^ 31 := by
      have bound := UInt16.toNat_lt value
      omega
    simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
      LiteralLowering.emittedIntegerLiteralClightExpr,
      Surface.integerLiteralType, Surface.fitsSignedDecimal,
      LP64ClightContext.context, Surface.IntegerModel.lp64,
      Surface.TargetModel.lp64, fit,
      Clight.Expr.typeOf, ToClight.intType,
      clightModel, Scalar.cast, classifyCast,
      cast_unsigned_of_lt (value := value.toUInt32) (.inr ⟨rfl, rfl⟩) (by simpa using UInt16.toNat_lt value)]
  uint32 := by
    intro value memory
    by_cases fit : value.toNat < 2 ^ 31
    · simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
        LiteralLowering.emittedIntegerLiteralClightExpr,
        Surface.integerLiteralType, Surface.fitsSignedDecimal,
        LP64ClightContext.context, Surface.IntegerModel.lp64,
        Surface.TargetModel.lp64, fit,
        Clight.Expr.typeOf, ToClight.intType,
        clightModel, Scalar.cast, classifyCast]
    · have longFit : value.toNat < 2 ^ 63 := by
        have bound := UInt32.toNat_lt value
        omega
      simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
        LiteralLowering.emittedIntegerLiteralClightExpr,
        Surface.integerLiteralType, Surface.fitsSignedDecimal,
        LP64ClightContext.context, Surface.IntegerModel.lp64,
        Surface.TargetModel.lp64, fit, longFit, Clight.Expr.typeOf,
        ToClight.intType, clightModel, Scalar.cast,
        classifyCast, Word64.toInt, Word64.lowWord]
  uint64 := by
    intro value memory
    have fit : value.toNat < 2 ^ 64 := UInt64.toNat_lt value
    simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
      LiteralLowering.emittedIntegerLiteralClightExpr,
      Surface.integerLiteralType, Surface.fitsUnsignedDecimal,
      LP64ClightContext.context, Surface.IntegerModel.lp64,
      Surface.TargetModel.lp64, fit,
      Clight.Expr.typeOf,
      clightModel, Scalar.cast, classifyCast]
  usize := by
    intro value memory
    have fit : value.toNat < 2 ^ 64 := UInt64.toNat_lt value
    simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
      LiteralLowering.emittedIntegerLiteralClightExpr,
      ScalarClight.sizeType,
      Surface.integerLiteralType, Surface.fitsUnsignedDecimal,
      Surface.IntegerModel.lp64, Surface.TargetModel.lp64, fit,
      LP64ClightContext.context, Clight.Expr.typeOf,
      clightModel, Scalar.cast, classifyCast]

end CertiLean.CompCert.V318.Concrete.Laws
