/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Byte.Array
public import CertiLean.Contract.Rows.StringSize
public import CertiLean.Runtime.Header.Inline.ArraySizeDefinitions

/-!
# The size of every object whose `m_size` is at byte 8

In `lean.h` three externs return `lean_box` of the `m_size` word of their argument through a
pointer cast:

    static inline size_t lean_array_size(b_lean_obj_arg o) { return lean_to_array(o)->m_size; }
    static inline lean_object * lean_array_get_size(b_lean_obj_arg a) {
        return lean_box(lean_array_size(a)); }
    static inline size_t lean_sarray_size(b_lean_obj_arg o) { return lean_to_sarray(o)->m_size; }
    static inline lean_obj_res lean_byte_array_size(b_lean_obj_arg a) {
        return lean_box(lean_sarray_size(a)); }
    static inline lean_obj_res lean_float_array_size(b_lean_obj_arg a) {
        return lean_box(lean_sarray_size(a)); }

(lean.h:774-775, 1040, 1086-1088, 1258, 1318-1320 and 1378-1380). Before `SimplLocals` the three
have one Clight body, `ArraySizeClight.getSizeFunction`, at the identifiers of their callees
(`lean_array_size` or `lean_sarray_size`, `lean_to_array` or `lean_to_sarray`, `lean_box`) and of
their object struct (`lean_array_object` or `lean_sarray_object`, both with `m_size` at byte 8).

* `callReturnsFrom_getSizeWord`: on every valid block whose 64-bit word at byte 8 is `n`, for
  every `n < 2 ^ 64`, the body returns `taggedWord n`, that is `lean_box(n)`, and preserves every
  existing block.
* `callReturnsFrom_byteArraySize`: `lean_byte_array_size` on every byte array object
  (`Source.Claim.byteArrayRep`) returns `taggedWord bytes.length`.
* `ByteArraySizeClight.symbol`: the C symbol of `lean_byte_array_size`.

## Scope

The theorems hold for every checked program whose global environment resolves the three calls of
the body to these bodies (`CallTarget`s) and whose composite environment puts `m_size` of the
object struct at byte 8, at every runtime. They are statements about the C body; the source
operation `ByteArray.size` and its census rows are not changed here.
-/

@[expose] public section

namespace CertiLean.EmitC.ByteArraySizeClight

/-- The C symbol of `lean_byte_array_size`, the extern of `ByteArray.size`. Its Clight body is
`ArraySizeClight.getSizeFunction` at the identifiers of `lean_sarray_size`, `lean_to_sarray` and
`lean_sarray_object`. -/
def symbol : String := "lean_byte_array_size"

end CertiLean.EmitC.ByteArraySizeClight

namespace CertiLean.Tactic.Header.ObjectSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (Identifiers sizeFunction toStringFunction)
open CertiLean.EmitC.ArraySizeClight
open CertiLean.Source.Claim (byteArrayRep)
open CertiLean.Tactic.Header.StringSize (callReturnsFrom_sizeWord objectPointer_declarationTypeBEq)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- **The size body on every object whose size word is `n`.** In every program whose callee at
`ids.size` is `StringSizeClight.sizeFunction` (`lean_array_size`, `lean_sarray_size`), whose
callee at `ids.toString` is `StringSizeClight.toStringFunction` (`lean_to_array`,
`lean_to_sarray`) and whose `lean_box` at `ids.box` is the Clight1 `lean_box` of LP64
(`CallTarget`s), and whose composite environment places `m_size` of the object struct
(`ids.stringObject`, `ids.sizeMember`) at byte 8 (`sizeOffset`), the call of
`ArraySizeClight.getSizeFunction` (`lean_array_get_size`, `lean_byte_array_size`,
`lean_float_array_size`) on a pointer to offset 0 of a valid block whose 64-bit word at byte 8 is
`n`, for every `n < 2 ^ 64`, returns `lean_box(n)`, the word `taggedWord n`, in a memory that
preserves the blocks of the calling memory. -/
theorem callReturnsFrom_getSizeWord (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (getSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toArrayTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (getSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {n : Nat}
    (sizeWord : memory.load .int64 block 8 = some (.long (UInt64.ofNat n)))
    (small : n < UInt64.size) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (getSizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (Concrete.Runtime.taggedWord n)) := by
  have read : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.string, objectPointer)] [.pointer block Offset.zero] ids.string objectPointer =
        some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self [] [] objectPointer_declarationTypeBEq
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (getSizeFunction objectPointer ids) locals
        (getSizeFunction objectPointer ids).body []
        (fun later var _ => var = declaredParameterValue? [(ids.string, objectPointer)]
          [.pointer block Offset.zero] ∧ memory.PreservesExistingBlocks later)
        (.long (Concrete.Runtime.taggedWord n)) := by
    intro locals
    refine .sequence (.sequence (.sequence (.next (.call sizeTarget
      (S' := fun _ _ temps => temps ids.firstTemporary = some (.long (UInt64.ofNat n)))
      (fun later var temps ⟨reader, preservation⟩ => ?_) (.next (.call boxTarget
        (S' := fun _ _ temps => temps ids.secondTemporary =
          some (.long (Concrete.Runtime.taggedWord n)))
        (fun later var temps temporary => ?_)
        (.next (.tail fun later var temps temporary => ?_))))))))
    · subst reader
      obtain ⟨callMemory, callPreservation, call⟩ :=
        callReturnsFrom_sizeWord ids toArrayTarget sizeOffset (preservation.validBlock valid)
          (by rw [← preservation.load valid]; exact sizeWord)
      refine ⟨[.pointer block Offset.zero], _, callMemory, ?_, callPreservation, call, ?_⟩
      · show evalArgs? _ _ _ _ [.variable ids.string objectPointer] [objectPointer] = _
        simp only [evalArgs?, evalExpr?, read]
        rfl
      · simp [TempEnvironment.set]
    · obtain ⟨boxMemory, boxPreservation, boxCall⟩ :=
        (Bool.computes_box (program := program) (runtime := runtime) boxIds
          (UInt64.ofNat n)).callReturnsFrom later
      refine ⟨[.long (UInt64.ofNat n)], _, boxMemory, ?_, boxPreservation, boxCall, ?_⟩
      · show evalArgs? _ _ _ _ [.tempVariable ids.firstTemporary ScalarClight.uint64Type]
          [ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, temporary]
        rfl
      · simp only [TempEnvironment.set, ↓reduceIte]
        rw [UInt64.toNat_ofNat_of_lt' small]
    · simp only [execStmt?, evalExpr?, temporary]
      rfl
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := getSizeFunction objectPointer ids) (arguments := [.pointer block Offset.zero])
    (var := declaredParameterValue? [(ids.string, objectPointer)] [.pointer block Offset.zero])
    (fun _ => False) (by simp [getSizeFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h)) memory
    (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩

/-- **`lean_byte_array_size` on every byte array object.** Under the premises of
`callReturnsFrom_getSizeWord` at the identifiers of `lean_sarray_size`, `lean_to_sarray`,
`lean_box` and `lean_sarray_object`, the call of `lean_byte_array_size` on a byte array object
that represents `bytes` (`byteArrayRep`) at a valid block returns `lean_box(bytes.length)`, the
word `taggedWord bytes.length`, in a memory that preserves the blocks of the calling memory, for
every list of bytes. -/
theorem callReturnsFrom_byteArraySize (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (getSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toArrayTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (getSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block)
    {bytes : List UInt8} (holds : byteArrayRep.holds memory bytes (.pointer block Offset.zero)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (getSizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (Concrete.Runtime.taggedWord bytes.length)) := by
  obtain ⟨block', same, fits, sizeWord, -⟩ := holds
  obtain rfl : block = block' := by simpa using same
  exact callReturnsFrom_getSizeWord ids boxIds sizeTarget toArrayTarget boxTarget sizeOffset valid
    sizeWord (CertiLean.Source.Model.ScalarKind.size_lt fits)

end CertiLean.Tactic.Header.ObjectSize
