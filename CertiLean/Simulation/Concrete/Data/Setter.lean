/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Setter
import CertiLean.Simulation.Concrete.Data.GetRc

/-!
# Calls of the constructor setters in the concrete model

The Clight1 bodies of `lean_ctor_set_<T>` and `lean_ctor_set_usize`
(`Clight1Header.scalarSetFunction`, `Clight1Header.usizeSetFunction`) read their
parameters from their blocks, call `lean_ctor_obj_cptr(o)` into `$t`, and store
`v` through `*((T *) ((unsigned char *) $t + offset))` or
`*((unsigned long long *) ($t + i))`. In the concrete CompCert model:

* `scalarLocation_evalLValue` and `usizeLocation_evalLValue` evaluate these
  l-values for any data pointer `(block, dataOffset)` in `$t` and any `offset`
  or `i` read from its block;
* `dataOffset_add_scaledOffset` computes the pointer arithmetic for the data
  pointer `(block, 8)` of a constructor;
* `scalarLocation_evalLValue_scalarOffset` and
  `usizeLocation_evalLValue_fieldOffset` give the locations
  `ScalarSetRuntimeLayer.scalarOffset offset` and
  `Layout.constructorObjectFieldOffset index`, the ones at which
  `ScalarSetRuntimeLayer.Call.scalar` and `.usize` assign;
* `ConstructorSetter.exists_setExecution` builds, for any setter with the
  parameters `o`, an `unsigned` and `v` and an l-value given by a location
  premise, a complete
  `Clight1Execution.Setter.SetterExecution` of one call over
  `Laws.Clight1FunctionEntry`: function entry, the three parameter reads, the
  resolution of `lean_ctor_obj_cptr` and its complete execution
  (`Represented.Projection.objectPointerData`), the assignment and the release
  of the parameter blocks. Its premises are an exact helper program
  (`EmittedProgram.Certificate`) with the pinned composites, a valid object block,
  a value canonical for the value type, and the full assignment at the
  location on the caller's memory; the final memory preserves every block of
  that assignment's result. `ConstructorSetter.exists_scalarSetExecution` and
  `ConstructorSetter.exists_usizeSetExecution` are its instances at the two
  setters, with an offset or index below `2 ^ 32` and the assignment that
  `ScalarSetRuntimeLayer.Call` performs;
* `scalarSetter_steps` and `usizeSetter_steps` run such a call from the
  calling state to the caller's continuation;
* `setCall_steps` runs the caller's statement `; f(arguments);` to the
  caller's next statement for any setter body that runs from its calling
  state, when the program defines the body at the identifier `f`, the caller
  has no local `f` and the arguments evaluate to the three argument values;
  `scalarSetCall_steps` and `usizeSetCall_steps` are its instances at the two
  setters.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- A full assignment at a by-value type is the store of its access chunk. -/
theorem assign_full_iff_store
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    {memory assigned : State}
    {block : Block}
    {offset : Offset}
    {value : Value}
    (access : accessMode type = .byValue chunk) :
    assign composites type memory block offset .full value assigned ↔
      memory.store chunk block (Int.ofNat offset.toNat) value = some assigned := by
  simp only [assign, assignLocation, State.storePointer_eq, access]

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Construct entry for a helper with three distinct by-value parameters. -/
theorem ternary_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (function : Clight.Function)
    (firstIdentifier secondIdentifier thirdIdentifier : Clight.Ident)
    (firstType secondType thirdType : Clight.CType)
    (firstValue secondValue thirdValue : Value)
    (initialMemory : Memory.State)
    (parameters_eq :
      function.parameters = [
        (firstIdentifier, firstType),
        (secondIdentifier, secondType),
        (thirdIdentifier, thirdType)
      ])
    (variables_eq : function.variables = [])
    (first_ne_second : firstIdentifier ≠ secondIdentifier)
    (first_ne_third : firstIdentifier ≠ thirdIdentifier)
    (second_ne_third : secondIdentifier ≠ thirdIdentifier)
    (firstByValue : ClightSemantics.ByValueType firstType)
    (secondByValue : ClightSemantics.ByValueType secondType)
    (thirdByValue : ClightSemantics.ByValueType thirdType) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime function
        [firstValue, secondValue, thirdValue]
        initialMemory locals temps bodyMemory := by
  apply functionEntry_nonempty program runtime
  · simp [parameters_eq, variables_eq, first_ne_second, first_ne_third,
      second_ne_third]
  · intro parameter member
    rw [parameters_eq] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact firstByValue
    · exact secondByValue
    · exact thirdByValue
  · rw [parameters_eq]
    change 3 = 3
    rfl

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.Clight1.InternalExecution
open CertiLean.EmitC.GeneratedMain

/--
Pointer arithmetic from the data pointer `(block, 8)`: adding the unsigned
`offset` scaled by `scale ≤ 8` gives byte `8 + scale * offset`.
-/
theorem dataOffset_add_scaledOffset (scale offset : Nat)
    (fit : offset < UInt32.size) (scaleFit : scale ≤ 8) :
    FixedWord.add (Offset.ofInt 8)
        (Scalar.scaledOffset (Int.ofNat scale)
          (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat offset))) =
      Offset.ofInt (Int.ofNat (8 + scale * offset)) := by
  have fit32 : offset < 2 ^ 32 :=
    UInt32.toNat_ofNat_of_lt' fit ▸ (UInt32.ofNat offset).toBitVec.isLt
  have bound : scale * offset ≤ 8 * offset :=
    Nat.mul_le_mul scaleFit (Nat.le_refl offset)
  have low : 2 ^ 3 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by decide)
  have high : 2 ^ 3 * 2 ^ 32 ≤ 2 ^ 63 :=
    Nat.le_trans (Nat.le_of_eq (Nat.pow_add 2 3 32).symm) (Nat.pow_le_pow_right (by decide) (by decide))
  have room : 8 + 8 * 2 ^ 32 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add low high) (Nat.le_of_eq (Nat.two_pow_succ 63).symm)
  have sum64 : 8 + scale * offset < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left bound 8)
      (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left fit32 (by decide : 8 > 0)) 8) room)
  have product64 : scale * offset < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ 8) sum64
  have eight64 : 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right 8 _) sum64
  have scale64 : scale < 2 ^ 64 := Nat.lt_of_le_of_lt scaleFit eight64
  have offset64 : offset < 2 ^ 64 :=
    Nat.lt_of_lt_of_le fit32 (Nat.pow_le_pow_right (by decide) (by decide))
  have pow64 : (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) := (Int.natCast_pow 2 64).symm
  have eightInt : (8 : Int) < 2 ^ 64 :=
    Eq.mp (congrArg (fun t : Int => (8 : Int) < t) pow64.symm) (Int.ofNat_lt.mpr eight64)
  apply UInt64.toNat.inj
  simp only [FixedWord.add, FixedWord.mul, FixedWord.repr, Scalar.scaledOffset,
    Scalar.offsetOfWord32, Word32.toLong, Offset.ofInt, FixedWord.toBits, FixedWord.ofBits,
    Word64.ofBits,
    FixedWidth.add, FixedWidth.mul, FixedWidth.repr, UInt64.toNat_ofBitVec,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofInt, UInt32.toNat_toBitVec, UInt64.toNat_toBitVec]
  have offsetNat : (UInt32.ofNat offset).toNat = offset :=
    UInt32.toNat_ofNat_of_lt' fit
  have scaleNat : (Int.ofNat scale % ((2 ^ 64 : Nat) : Int)).toNat = scale := by
    rw [Int.ofNat_eq_natCast, ← Int.natCast_emod, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt scale64
  have eightNat : (UInt64.ofNat ((8 : Int) % 2 ^ 64).toNat).toNat = 8 := by
    rw [Int.emod_eq_of_lt (by decide) eightInt]
    exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt eight64)
  have sumNat :
      (UInt64.ofNat (Int.ofNat (8 + scale * offset) % (2 ^ 64 : Int)).toNat).toNat =
        8 + scale * offset := by
    have reduced :
        (Int.ofNat (8 + scale * offset) % (2 ^ 64 : Int)).toNat =
          8 + scale * offset := by
      rw [pow64, Int.ofNat_eq_natCast, ← Int.natCast_emod, Int.toNat_natCast]
      exact Nat.mod_eq_of_lt sum64
    rw [reduced]
    exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt sum64)
  rw [offsetNat, scaleNat, sumNat]
  have offsetMod : offset % 2 ^ 64 = offset := Nat.mod_eq_of_lt offset64
  have productMod : (scale * offset) % 2 ^ 64 = scale * offset :=
    Nat.mod_eq_of_lt product64
  rw [offsetMod, productMod, eightNat]
  exact Nat.mod_eq_of_lt sum64

/--
The l-value `*((T *) ((unsigned char *) $t + offset))` of the Clight1
`lean_ctor_set_<T>` is byte `dataOffset + offset` of `block` when `$t` holds
`(block, dataOffset)` and the block of `offset` holds `bits`.
-/
theorem scalarLocation_evalLValue
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {dataOffset : Offset}
    {bits : UInt32}
    (type : Clight.CType)
    (dataPointer :
      temps ids.projection.callTemporary = some (.pointer block dataOffset))
    (offsetRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
        (.int bits)) :
    ClightSemantics.EvalLValue (clightModel program runtime) locals temps
      memory (Clight1Execution.Setter.scalarLocation ids type) block
      (FixedWord.add (Word := Word64.Word) dataOffset
        (Scalar.scaledOffset 1 (Scalar.offsetOfWord32 .unsigned bits)))
      .full := by
  have inner :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
        (.cast (ProjectionHeaderClight.objectPointerDataTemporary ids.projection)
          ProjectionHeaderClight.bytePointerType)
        (.pointer block dataOffset) :=
    .cast (.temp dataPointer) (by rfl)
  have sum :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
        (Clight1Execution.Setter.byteOffsetPointer ids)
        (.pointer block
          (FixedWord.add dataOffset
            (Scalar.scaledOffset 1 (Scalar.offsetOfWord32 .unsigned bits)))) :=
    .binary inner offsetRead.evaluation (by rfl)
  exact .dereference (.cast sum (by rfl))

/--
The l-value `*((unsigned long long *) ($t + i))` of the Clight1
`lean_ctor_set_usize` is byte `dataOffset + 8 * i` of `block` when `$t` holds
`(block, dataOffset)` and the block of `i` holds `bits`.
-/
theorem usizeLocation_evalLValue
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {dataOffset : Offset}
    {bits : UInt32}
    (dataPointer :
      temps ids.projection.callTemporary = some (.pointer block dataOffset))
    (indexRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.indexParameter ProjectionHeaderClight.uint32Type
        (.int bits)) :
    ClightSemantics.EvalLValue (clightModel program runtime) locals temps
      memory (Clight1Execution.Setter.usizeLocation ids) block
      (FixedWord.add (Word := Word64.Word) dataOffset
        (Scalar.scaledOffset 8 (Scalar.offsetOfWord32 .unsigned bits)))
      .full := by
  have sum :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
        (Clight1Execution.Setter.indexedObjectPointer ids)
        (.pointer block
          (FixedWord.add dataOffset
            (Scalar.scaledOffset 8 (Scalar.offsetOfWord32 .unsigned bits)))) :=
    .binary (.temp dataPointer) indexRead.evaluation (by rfl)
  exact .dereference (.cast sum (by rfl))

/--
For the data pointer `(block, 8)` and an `offset` below `2 ^ 32`, the l-value
of the Clight1 `lean_ctor_set_<T>` is `ScalarSetRuntimeLayer.scalarOffset offset`.
-/
theorem scalarLocation_evalLValue_scalarOffset
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {offset : Nat}
    (type : Clight.CType)
    (fit : offset < UInt32.size)
    (dataPointer :
      temps ids.projection.callTemporary =
        some (.pointer block (Offset.ofInt 8)))
    (offsetRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat offset))) :
    ClightSemantics.EvalLValue (clightModel program runtime) locals temps
      memory (Clight1Execution.Setter.scalarLocation ids type) block
      (ScalarSetRuntimeLayer.scalarOffset offset) .full := by
  have location := scalarLocation_evalLValue type dataPointer offsetRead
  have arithmetic :
      FixedWord.add (Offset.ofInt 8)
          (Scalar.scaledOffset 1
            (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat offset))) =
        ScalarSetRuntimeLayer.scalarOffset offset := by
    have computed := dataOffset_add_scaledOffset 1 offset fit (by decide)
    rw [Nat.one_mul] at computed
    exact computed
  rw [arithmetic] at location
  exact location

/--
For the data pointer `(block, 8)` and an index below `2 ^ 32`, the l-value of
the Clight1 `lean_ctor_set_usize` is `Layout.constructorObjectFieldOffset index`.
-/
theorem usizeLocation_evalLValue_fieldOffset
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {index : Nat}
    (fit : index < UInt32.size)
    (dataPointer :
      temps ids.projection.callTemporary =
        some (.pointer block (Offset.ofInt 8)))
    (indexRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.indexParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat index))) :
    ClightSemantics.EvalLValue (clightModel program runtime) locals temps
      memory (Clight1Execution.Setter.usizeLocation ids) block
      (Layout.constructorObjectFieldOffset index) .full := by
  have location := usizeLocation_evalLValue dataPointer indexRead
  have arithmetic :
      FixedWord.add (Offset.ofInt 8)
          (Scalar.scaledOffset 8
            (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat index))) =
        Layout.constructorObjectFieldOffset index :=
    dataOffset_add_scaledOffset 8 index fit (by decide)
  rw [arithmetic] at location
  exact location

namespace ConstructorSetter

open CertiLean.EmitC.GeneratedMain.Clight1Execution

/--
The setter identifiers of the LP64 frontend context: the getter slice of
`Program.GeneratedMainInlineHeader.identifiers`, the value parameter `v` and the
runtime names of the setters.
-/
def identifiers : ConstructorSetterClight.Identifiers where
  projection := Program.GeneratedMainInlineHeader.identifiers.projection
  valueParameter := LP64ClightContext.sourceIdentifier "v"
  usizeSet := LP64ClightContext.sourceIdentifier "lean_ctor_set_usize"
  uint8Set := LP64ClightContext.sourceIdentifier "lean_ctor_set_uint8"
  uint16Set := LP64ClightContext.sourceIdentifier "lean_ctor_set_uint16"
  uint32Set := LP64ClightContext.sourceIdentifier "lean_ctor_set_uint32"
  uint64Set := LP64ClightContext.sourceIdentifier "lean_ctor_set_uint64"

/--
The object parameter of the setter identifiers `identifiers` differs from their call temporary.
-/
theorem objectParameter_ne_temporary :
    identifiers.projection.objectParameter ≠
      identifiers.projection.callTemporary :=
  LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 0

/-- The Clight1 body of `lean_ctor_set_<T>` with the LP64 identifiers. -/
theorem scalarSetFunction_body (type : Clight.CType) :
    (Clight1Header.scalarSetFunction identifiers type).body =
      .sequence (Projection.objectPointerDataCall identifiers.projection)
        (.assign (Setter.scalarLocation identifiers type)
          (Setter.valueArgument identifiers type)) :=
  Setter.scalarSetFunction_body identifiers type
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    objectParameter_ne_temporary
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "offset" 0)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "v" 0)

/-- The Clight1 body of `lean_ctor_set_usize` with the LP64 identifiers. -/
theorem usizeSetFunction_body :
    (Clight1Header.usizeSetFunction identifiers).body =
      .sequence (Projection.objectPointerDataCall identifiers.projection)
        (.assign (Setter.usizeLocation identifiers)
          (Setter.valueArgument identifiers ProjectionHeaderClight.uint64Type)) :=
  Setter.usizeSetFunction_body identifiers
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    objectParameter_ne_temporary
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "i" 0)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "v" 0)

/-- Every value type of `ScalarSetRuntimeLayer` is read and written by value. -/
theorem valueType_byValue (type : ScalarFieldType) :
    ClightSemantics.ByValueType (ScalarSetHeaderClight.clightValueType type) := by
  cases type
  · exact .float _ _
  · exact .float _ _
  · exact .int _ _ _
  · exact .int _ _ _
  · exact .int _ _ _
  · exact .long _ _

/-- The access chunk of every value type of `ScalarSetRuntimeLayer`. -/
theorem valueType_accessMode (type : ScalarFieldType) :
    ∃ chunk, accessMode (ScalarSetHeaderClight.clightValueType type) = .byValue chunk := by
  cases type <;> exact ⟨_, rfl⟩

/-- A value canonical for a by-value type reads back from a local of that type. -/
theorem canonicalReadback
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {type : Clight.CType}
    {value : Value}
    (byValue : ClightSemantics.ByValueType type)
    (canonical : Scalar.CanonicalFor type value) :
    ClightSemantics.AssignmentReadback (clightModel program runtime) type value :=
  (Laws.byValueAssignment program runtime).byValueReadback byValue
    (fun _ => Scalar.cast_canonical (Memory.scalarContext program.composites) canonical)

/--
For an exact helper program with the pinned composites, a Clight1 setter
`function` with the parameters `o`, `second` (an `unsigned`) and `v` (of a
by-value type `valueType`), no variables, and an l-value `left` of type
`valueType` that is byte `fieldOffset` of `block` whenever `$t` holds
`(block, 8)` and `second` reads `n`: a valid object block `block` and a `value`
canonical for `valueType` give a complete execution of `function(o, n, v)` on
`o = (block, 0)` over `Laws.Clight1FunctionEntry` whenever the full assignment
at `fieldOffset` on the caller's memory gives `assigned`; its final memory
preserves every block of `assigned`.
-/
theorem exists_setExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {function : Clight.Function}
    {second : Clight.Ident}
    {valueType : Clight.CType}
    {chunk : Clight.MemoryChunk}
    {left : Clight.Expr}
    {fieldOffset : Offset}
    {memory assigned : Memory.State}
    {block : Block}
    {n : Nat}
    {value : Value}
    (parameters_eq :
      function.parameters = [
        (identifiers.projection.objectParameter,
          identifiers.projection.objectPointerType),
        (second, ProjectionHeaderClight.uint32Type),
        (identifiers.valueParameter, valueType)
      ])
    (variables_eq : function.variables = [])
    (object_ne_second : identifiers.projection.objectParameter ≠ second)
    (object_ne_value :
      identifiers.projection.objectParameter ≠ identifiers.valueParameter)
    (second_ne_value : second ≠ identifiers.valueParameter)
    (dataAbsent :
      identifiers.projection.objectPointerData ∉
        [identifiers.projection.objectParameter, second, identifiers.valueParameter])
    (byValue : ClightSemantics.ByValueType valueType)
    (access : accessMode valueType = .byValue chunk)
    (leftType : left.typeOf = valueType)
    (location :
      ∀ {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {memory : Memory.State},
        temps identifiers.projection.callTemporary =
            some (.pointer block (Offset.ofInt 8)) →
          LocalRead (clightModel program runtime) locals memory second
              ProjectionHeaderClight.uint32Type (.int (UInt32.ofNat n)) →
            ClightSemantics.EvalLValue (clightModel program runtime) locals temps
              memory left block fieldOffset .full)
    (valid : memory.validBlock block)
    (canonical : Scalar.CanonicalFor valueType value)
    (assignment :
      Memory.assign program.composites valueType memory block fieldOffset .full
        value assigned) :
    ∃ bodyMemory callMemory storedMemory finalMemory,
      Nonempty
          (Setter.SetterExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime) identifiers function left
            (Setter.valueArgument identifiers valueType)
            (.pointer block Offset.zero) (constructorNaturalValue n) value
            (.pointer block (Offset.ofInt 8)) value value
            memory bodyMemory callMemory storedMemory finalMemory) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  have storedEquation := (Memory.assign_full_iff_store access).1 assignment
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.ternary_nonempty program runtime function
      identifiers.projection.objectParameter second identifiers.valueParameter
      identifiers.projection.objectPointerType
      ProjectionHeaderClight.uint32Type valueType
      (.pointer block Offset.zero) (constructorNaturalValue n) value memory
      parameters_eq variables_eq object_ne_second object_ne_value second_ne_value
      (.pointer _ _) (.int _ _ _) byValue
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let objectRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry
      (by rw [parameters_eq]; exact .head _ _)
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block
        Offset.zero)
  let secondRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry
      (by rw [parameters_eq]; exact .tail _ _ _ (.head _ _))
      (Runtime.Clight1Literal.uint32Readback program runtime (UInt32.ofNat n))
  let valueRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry
      (by rw [parameters_eq]; exact .tail _ _ _ (.tail _ _ _ (.head _ _)))
      (canonicalReadback program runtime byValue canonical)
  have localAbsent : locals identifiers.projection.objectPointerData = none :=
    entry.localAbsent (by rw [parameters_eq, variables_eq]; exact dataAbsent)
  obtain ⟨_, _, callMemory, ⟨dataExecution⟩, dataPreservation⟩ :=
    Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectPointerData
      program runtime certificate composites_eq block Offset.zero bodyMemory
  have dataOffset_eq :
      Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset =
        Offset.ofInt 8 :=
    Offset.zero_add _
  have callee := dataExecution.callee objectParameter_ne_temporary
    identifiers.projection.callTemporary locals temps
  rw [dataOffset_eq] at callee
  obtain ⟨stored, callStore, storedPreservation⟩ :=
    (entryPreservation.trans dataPreservation).storeExisting valid storedEquation
  have storedInvariant :=
    localAllocationInvariant_of_store
      ((Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
        dataPreservation)
      callStore
  obtain ⟨finalMemory, freed⟩ :=
    storedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have preservation : assigned.PreservesExistingBlocks finalMemory := by
    apply storedPreservation.freeList _ freed
    intro range member assignedValid
    apply fresh range member
    unfold Memory.State.validBlock at assignedValid ⊢
    rw [Memory.State.nextBlock_store storedEquation] at assignedValid
    exact assignedValid
  refine ⟨bodyMemory, callMemory, stored, finalMemory, ⟨?_⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      objectParameter := objectRead
      argumentCast := rfl
      classify := rfl
      resolution :=
        certificate.resolveInternal runtime rfl certificate.objectPointerDataMember
          localAbsent
      objectPointerData := callee
      block := block
      offset := fieldOffset
      bitfield := .full
      location :=
        location (by simp [ClightSemantics.TempEnvironment.set])
          (Laws.LocalRead.afterEntryPreservation entry secondRead dataPreservation)
      value :=
        (Laws.LocalRead.afterEntryPreservation entry valueRead dataPreservation).evaluation
      cast := by
        rw [leftType]
        exact Scalar.cast_canonical (memory := callMemory)
          (Memory.scalarContext program.composites) canonical
      assign := by
        rw [leftType]
        exact (Memory.assign_full_iff_store access).2 callStore
      freeLocals := freed }

/--
For an exact helper program with the pinned composites, a valid object block
`block`, an `offset` below `2 ^ 32` and a `value` canonical for the value type,
the Clight1 `lean_ctor_set_<type>(o, offset, v)` on `o = (block, 0)` has a
complete execution over `Laws.Clight1FunctionEntry` whenever the assignment of
`ScalarSetRuntimeLayer.Call.scalar` on the caller's memory gives `assigned`;
its final memory preserves every block of `assigned`.
-/
theorem exists_scalarSetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {type : ScalarFieldType}
    {memory assigned : Memory.State}
    {block : Block}
    {offset : Nat}
    {value : Value}
    (valid : memory.validBlock block)
    (fit : offset < UInt32.size)
    (canonical : Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) value)
    (assignment :
      Memory.assign program.composites (ScalarSetHeaderClight.clightValueType type)
        memory block (ScalarSetRuntimeLayer.scalarOffset offset) .full value
        assigned) :
    ∃ bodyMemory callMemory storedMemory finalMemory,
      Nonempty
          (Setter.SetterExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime) identifiers
            (Clight1Header.scalarSetFunction identifiers
              (ScalarSetHeaderClight.clightValueType type))
            (Setter.scalarLocation identifiers (ScalarSetHeaderClight.clightValueType type))
            (Setter.valueArgument identifiers (ScalarSetHeaderClight.clightValueType type))
            (.pointer block Offset.zero) (constructorNaturalValue offset) value
            (.pointer block (Offset.ofInt 8)) value value
            memory bodyMemory callMemory storedMemory finalMemory) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  obtain ⟨_, access⟩ := valueType_accessMode type
  exact exists_setExecution program runtime certificate composites_eq rfl rfl
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_⟩ <;>
        exact Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (valueType_byValue type) access rfl
    (scalarLocation_evalLValue_scalarOffset _ fit) valid canonical assignment

/--
For an exact helper program with the pinned composites, a valid object block
`block`, an index below `2 ^ 32` and a `value` canonical for `uint64_t`, the
Clight1 `lean_ctor_set_usize(o, i, v)` on `o = (block, 0)` has a complete
execution over `Laws.Clight1FunctionEntry` whenever the assignment of
`ScalarSetRuntimeLayer.Call.usize` on the caller's memory gives `assigned`; its
final memory preserves every block of `assigned`.
-/
theorem exists_usizeSetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (valid : memory.validBlock block)
    (fit : index < UInt32.size)
    (canonical : Scalar.CanonicalFor ProjectionHeaderClight.uint64Type value)
    (assignment :
      Memory.assign program.composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assigned) :
    ∃ bodyMemory callMemory storedMemory finalMemory,
      Nonempty
          (Setter.SetterExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime) identifiers
            (Clight1Header.usizeSetFunction identifiers)
            (Setter.usizeLocation identifiers)
            (Setter.valueArgument identifiers ProjectionHeaderClight.uint64Type)
            (.pointer block Offset.zero) (constructorNaturalValue index) value
            (.pointer block (Offset.ofInt 8)) value value
            memory bodyMemory callMemory storedMemory finalMemory) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  exact exists_setExecution (valueType := ProjectionHeaderClight.uint64Type)
    program runtime certificate composites_eq rfl rfl
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_⟩ <;>
        exact Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (.long _ _) (chunk := .int64) rfl rfl
    (usizeLocation_evalLValue_fieldOffset fit) valid canonical assignment

end ConstructorSetter

open CertiLean.EmitC.GeneratedMain.Clight1Execution

/--
One call `lean_ctor_set_<type>(o, offset, v)` of the Clight1 body, on
`o = (block, 0)` in an exact helper program with the pinned composites, runs
from the calling state to the caller's next statement with the caller's locals
and temporaries, whenever `block` is valid, `offset < 2 ^ 32`, `v` is canonical
for the value type and the assignment of `ScalarSetRuntimeLayer.Call.scalar` on
the caller's memory gives `assigned`; the final memory preserves every block of
`assigned`.
-/
theorem scalarSetter_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {type : ScalarFieldType}
    {memory assigned : Memory.State}
    {block : Block}
    {offset : Nat}
    {value : Value}
    (valid : memory.validBlock block)
    (fit : offset < UInt32.size)
    (canonical : Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) value)
    (assignment :
      Memory.assign program.composites (ScalarSetHeaderClight.clightValueType type)
        memory block (ScalarSetRuntimeLayer.scalarOffset offset) .full value
        assigned) :
    ∃ traces finalMemory,
      (∀ (caller : Clight.Function)
          (callerLocals :
            ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps :
            ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation :
            ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime)
          (Laws.Clight1FunctionEntry program runtime)
          (.calling
            (.internal (Clight1Header.scalarSetFunction ConstructorSetter.identifiers
              (ScalarSetHeaderClight.clightValueType type)))
            [.pointer block Offset.zero, constructorNaturalValue offset, value]
            (.call none caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  obtain ⟨_, _, _, finalMemory, ⟨execution⟩, preservation⟩ :=
    ConstructorSetter.exists_scalarSetExecution program runtime certificate
      composites_eq valid fit canonical assignment
  exact
    ⟨_, finalMemory,
      fun caller callerLocals callerTemps continuation =>
        execution.steps (ConstructorSetter.scalarSetFunction_body _) caller
          callerLocals callerTemps continuation,
      preservation⟩

/--
One call `lean_ctor_set_usize(o, i, v)` of the Clight1 body, on `o = (block, 0)`
in an exact helper program with the pinned composites, runs from the calling
state to the caller's next statement with the caller's locals and temporaries,
whenever `block` is valid, `i < 2 ^ 32`, `v` is canonical for `uint64_t` and the
assignment of `ScalarSetRuntimeLayer.Call.usize` on the caller's memory gives
`assigned`; the final memory preserves every block of `assigned`.
-/
theorem usizeSetter_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (valid : memory.validBlock block)
    (fit : index < UInt32.size)
    (canonical : Scalar.CanonicalFor ProjectionHeaderClight.uint64Type value)
    (assignment :
      Memory.assign program.composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assigned) :
    ∃ traces finalMemory,
      (∀ (caller : Clight.Function)
          (callerLocals :
            ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps :
            ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation :
            ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime)
          (Laws.Clight1FunctionEntry program runtime)
          (.calling (.internal (Clight1Header.usizeSetFunction ConstructorSetter.identifiers))
            [.pointer block Offset.zero, constructorNaturalValue index, value]
            (.call none caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  obtain ⟨_, _, _, finalMemory, ⟨execution⟩, preservation⟩ :=
    ConstructorSetter.exists_usizeSetExecution program runtime certificate
      composites_eq valid fit canonical assignment
  exact
    ⟨_, finalMemory,
      fun caller callerLocals callerTemps continuation =>
        execution.steps ConstructorSetter.usizeSetFunction_body caller
          callerLocals callerTemps continuation,
      preservation⟩

/--
On the LP64 frontend context the checked function type of the scalar setter
for `type` (the type of the designator the call lowering produces) is the C
type `void (lean_object *, unsigned, T)` of its Clight1 body on
`ConstructorSetter.identifiers`.
-/
theorem scalarSetFunctionType_lp64 (type : ScalarFieldType) :
    CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType
        (CertiLean.EmitC.ScalarSet.clightParameters LP64ClightContext.context type) =
      ConstructorSetterClight.setterFunctionType ConstructorSetter.identifiers
        (ScalarSetHeaderClight.clightValueType type) := by
  cases type <;> rfl

/--
On the LP64 frontend context the checked function type of
`lean_ctor_set_usize` is the C type `void (lean_object *, unsigned, size_t)`
of its Clight1 body on `ConstructorSetter.identifiers`.
-/
theorem usizeSetFunctionType_lp64 :
    CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType
        (CertiLean.EmitC.USizeSet.clightParameters LP64ClightContext.context) =
      ConstructorSetterClight.setterFunctionType ConstructorSetter.identifiers
        ProjectionHeaderClight.uint64Type := by
  rfl

/--
The call `f(o, s, v)` of a setter `function` of C type
`void (lean_object *, unsigned, T)` at the identifier `identifier`, after the
empty statement that precedes it, runs from the caller's statement to the
caller's next statement with the caller's locals and temporaries, in an exact
helper program whose definitions contain `function` at `identifier`, when the
caller has no local at `identifier`, the arguments evaluate to the values of
`o`, `s` and `v`, and the call of `function` on these values runs from the
calling state to the caller's next statement with a final memory that
satisfies `holds`; the final memory satisfies `holds`.
-/
theorem setCall_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    {function : Clight.Function}
    {valueType : Clight.CType}
    (functionType_eq :
      ClightSemantics.functionType function =
        ConstructorSetterClight.setterFunctionType ConstructorSetter.identifiers
          valueType)
    {identifier : Clight.Ident}
    (member :
      (identifier, .function (.internal function)) ∈ program.input.definitions)
    {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (localAbsent : callerLocals identifier = none)
    {memory : Memory.State}
    {objectValue secondValue value : Value}
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) callerLocals
        callerTemps memory arguments
        [ConstructorSetter.identifiers.projection.objectPointerType,
          ProjectionHeaderClight.uint32Type, valueType]
        [objectValue, secondValue, value])
    {holds : Memory.State → Prop}
    (steps :
      ∃ traces finalMemory,
        (∀ (caller : Clight.Function)
            (callerLocals :
              ClightSemantics.LocalEnvironment (clightModel program runtime))
            (callerTemps :
              ClightSemantics.TempEnvironment (clightModel program runtime))
            (continuation :
              ClightSemantics.Continuation (clightModel program runtime)),
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.calling (.internal function) [objectValue, secondValue, value]
              (.call none caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals callerTemps
              finalMemory)) ∧
          holds finalMemory) :
    ∃ traces finalMemory,
      (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime)
          (Laws.Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence .skip
              (.call none
                (.variable identifier
                  (ConstructorSetterClight.setterFunctionType
                    ConstructorSetter.identifiers valueType))
                arguments))
            continuation callerLocals callerTemps memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        holds finalMemory := by
  obtain ⟨traces, finalMemory, steps, holds⟩ := steps
  let resolution :=
    certificate.resolveInternal runtime (memory := memory) functionType_eq member
      localAbsent
  exact
    ⟨_, finalMemory,
      fun continuation =>
        ClightSemantics.Steps.sequence_skip_resolved_void_call
          (function := caller)
          (functionExpression :=
            .variable identifier
              (ConstructorSetterClight.setterFunctionType
                ConstructorSetter.identifiers valueType))
          (arguments := arguments)
          (argumentTypes :=
            [ConstructorSetter.identifiers.projection.objectPointerType,
              ProjectionHeaderClight.uint32Type, valueType])
          (resultType := .void)
          (convention := Clight.defaultCallingConvention)
          (calledFunction := .internal function)
          (continuation := continuation)
          (locals := callerLocals)
          (temps := callerTemps)
          (memory := memory)
          (memory' := finalMemory)
          (calleeTraces := traces)
          ⟨resolution.value, rfl, resolution.evaluation callerTemps, argumentEvaluation,
           resolution.findFunction, functionType_eq⟩
          (steps caller callerLocals callerTemps continuation),
      holds⟩

/--
The call `lean_ctor_set_<type>(o, offset, v)` at the identifier `identifier`,
after the empty statement that precedes it, runs from the caller's statement to
the caller's next statement with the caller's locals and temporaries, in an
exact helper program with the pinned composites whose definitions contain the
Clight1 body of `lean_ctor_set_<type>` at `identifier`, when the caller has no
local at `identifier`, the arguments evaluate to `o = (block, 0)`,
`constructorNaturalValue offset` and `v`, `block` is valid,
`offset < 2 ^ 32`, `v` is canonical for the value type and the assignment of
`ScalarSetRuntimeLayer.Call.scalar` on the caller's memory gives `assigned`;
the final memory preserves every block of `assigned`.
-/
theorem scalarSetCall_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {type : ScalarFieldType}
    {identifier : Clight.Ident}
    (member :
      (identifier,
        .function (.internal (Clight1Header.scalarSetFunction
          ConstructorSetter.identifiers
          (ScalarSetHeaderClight.clightValueType type)))) ∈
        program.input.definitions)
    {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (localAbsent : callerLocals identifier = none)
    {memory assigned : Memory.State}
    {block : Block}
    {offset : Nat}
    {value : Value}
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) callerLocals
        callerTemps memory arguments
        [ConstructorSetter.identifiers.projection.objectPointerType,
          ProjectionHeaderClight.uint32Type,
          ScalarSetHeaderClight.clightValueType type]
        [.pointer block Offset.zero, constructorNaturalValue offset, value])
    (valid : memory.validBlock block)
    (fit : offset < UInt32.size)
    (canonical : Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) value)
    (assignment :
      Memory.assign program.composites (ScalarSetHeaderClight.clightValueType type)
        memory block (ScalarSetRuntimeLayer.scalarOffset offset) .full value
        assigned) :
    ∃ traces finalMemory,
      (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime)
          (Laws.Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence .skip
              (.call none
                (.variable identifier
                  (ConstructorSetterClight.setterFunctionType
                    ConstructorSetter.identifiers
                    (ScalarSetHeaderClight.clightValueType type)))
                arguments))
            continuation callerLocals callerTemps memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  exact setCall_steps program runtime certificate
    (Clight1Execution.Setter.scalarSetFunction_type _ _) member localAbsent
    argumentEvaluation
    (scalarSetter_steps program runtime certificate composites_eq valid fit
      canonical assignment)

/--
The call `lean_ctor_set_usize(o, i, v)` at the identifier `identifier`, after
the empty statement that precedes it, runs from the caller's statement to the
caller's next statement with the caller's locals and temporaries, in an exact
helper program with the pinned composites whose definitions contain the
Clight1 body of `lean_ctor_set_usize` at `identifier`, when the caller has no
local at `identifier`, the arguments evaluate to `o = (block, 0)`,
`constructorNaturalValue index` and `v`, `block` is valid, `index < 2 ^ 32`,
`v` is canonical for `uint64_t` and the assignment of
`ScalarSetRuntimeLayer.Call.usize` on the caller's memory gives `assigned`;
the final memory preserves every block of `assigned`.
-/
theorem usizeSetCall_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {identifier : Clight.Ident}
    (member :
      (identifier,
        .function (.internal
          (Clight1Header.usizeSetFunction ConstructorSetter.identifiers))) ∈
        program.input.definitions)
    {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (localAbsent : callerLocals identifier = none)
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) callerLocals
        callerTemps memory arguments
        [ConstructorSetter.identifiers.projection.objectPointerType,
          ProjectionHeaderClight.uint32Type,
          ProjectionHeaderClight.uint64Type]
        [.pointer block Offset.zero, constructorNaturalValue index, value])
    (valid : memory.validBlock block)
    (fit : index < UInt32.size)
    (canonical : Scalar.CanonicalFor ProjectionHeaderClight.uint64Type value)
    (assignment :
      Memory.assign program.composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assigned) :
    ∃ traces finalMemory,
      (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime)
          (Laws.Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence .skip
              (.call none
                (.variable identifier
                  (ConstructorSetterClight.setterFunctionType
                    ConstructorSetter.identifiers
                    ProjectionHeaderClight.uint64Type))
                arguments))
            continuation callerLocals callerTemps memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        assigned.PreservesExistingBlocks finalMemory := by
  exact setCall_steps program runtime certificate
    (Clight1Execution.Setter.usizeSetFunction_type _) member localAbsent
    argumentEvaluation
    (usizeSetter_steps program runtime certificate composites_eq valid fit
      canonical assignment)

end CertiLean.CompCert.V318.Concrete.Runtime
