/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Held
public import CertiLean.Contract.Rows.Inline.Marks
public import CertiLean.Simulation.Contract

/-! # Writing the linear mark on an exclusive array

The call records the actual store into the packed header. The count test
must succeed before this store. The size, tag and every slot survive it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayLinear

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Tactic.Header.Inline
open CertiLean.Runtime.Header.Inline

/-- The update of the byte `m_other` performed by `lean_mark_linear_core`. -/
def marked (word : UInt32) : UInt32 :=
  ObjectBody.withOther word (ObjectBody.otherByte word ||| 128)

/-- `lean_array_mark_linear`, Lean 4.37.0, `lean.h` lines 1153–1162.
The fast path of `lean_ensure_exclusive_array` returns its input unchanged.
The remaining call marks that same array and returns it. -/
def Call (args : List Value) (m : Memory.State) (v : Value) (after : Memory.State) : Prop :=
  ∃ b word, args = [.pointer b Offset.zero] ∧ m.validBlock b ∧ SpecialHeader .array m b ∧
    m.load .int32 b 0 = some (.int 1) ∧ m.load .int32 b 4 = some (.int word) ∧
    m.store .int32 b 4 (.int (marked word)) = some after ∧ v = .pointer b Offset.zero

/-- The array argument and the result are object pointers. -/
def entry : Entry where
  spec := ⟨"lean_array_mark_linear",
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := Call

/-- A module using this rule requests this contract explicitly. -/
def entries : List Entry := [entry]

instance entry_exact : entry.Exact := .of_one fun first second => by
  obtain ⟨b, _, rfl, -, -, -, load, store, rfl⟩ := first
  obtain ⟨_, _, same, -, -, -, read, write, rfl⟩ := second
  cases same
  cases load.symm.trans read
  cases store.symm.trans write
  exact ⟨rfl, rfl⟩

/-- Every allowed call executes the checked inline Clight body. -/
theorem runs {program : CheckedProgram} {runtime : Runtime.Interface}
    (within : (Linear.markLinear .array).In program)
    {args m v after} (call : Call args m v after) :
    Updates program runtime m (Linear.markLinear .array).function args after v := by
  obtain ⟨b, _, rfl, valid, -, one, load, store, rfl⟩ := call
  exact ObjectBody.Shape.markLinear_updates (shape := .array)
    { nodup := within.nodup
      exclusive := fun _ member => within.callee (.tail _ (.tail _ (.tail _ member)))
      ensures := within.callee (.head _)
      offset := within.offsets _ (.tail _ (.head _))
      valid := valid
      one := one }
    (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
    (within.offsets _ (.head _)) load store

/-- Bits 24 to 31 do not intersect the written field, bits 16 to 23. -/
theorem tag_kept (word : UInt32) :
    Memory.extractBitfield .i32 .unsigned 24 8 (marked word) =
      Memory.extractBitfield .i32 .unsigned 24 8 word := by
  apply UInt32.toBitVec_inj.mp
  unfold marked ObjectBody.withOther
  generalize ObjectBody.otherByte word ||| 128 = inserted
  simp only [Memory.extractBitfield, Memory.insertBitfield, UInt32.toBitVec_ofBitVec,
    FixedWidth.zeroExtend, FixedWidth.unsignedShiftRight, FixedWidth.bitOr,
    FixedWidth.shiftLeft, FixedWidth.bitAnd, FixedWidth.bitNot]
  ext i hi
  by_cases low : i < 8
  · have shifted : 24 + i < 32 := by omega
    have mask : (255#32)[24 + i - 16]'(by omega) = false := by
      rw [← BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_ofNat,
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp [show ¬24 + i - 16 < 8 from by omega]
    simp only [reduceCtorEq, or_true, ↓reduceIte, Int.reduceToNat, BitVec.truncate_eq_setWidth,
      Nat.add_one_sub_one, BitVec.getElem_setWidth, low, BitVec.getLsbD_eq_getElem, hi,
      BitVec.getElem_ushiftRight, shifted, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      show ¬24 + i < 16 from by omega, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getElem_and, BitVec.getElem_not, mask, Bool.and_true, Bool.and_false]
    simp [show ¬24 + i - 16 < 8 from by omega]
  · simp [low]

variable {m after : Memory.State} {b : Block} {word : UInt32}

/-- The new carrier can be read back in full. -/
theorem load_marked (store : m.store .int32 b 4 (.int (marked word)) = some after) :
    after.load .int32 b 4 = some (.int (marked word)) := by
  rw [Memory.State.load_store_same store]
  exact congrArg some
    (Memory.decode_encode_of_canonical (type := ScalarClight.signedIntType) rfl rfl)

/-- The array still has the header and allocation required for a later release. -/
theorem header_kept (load : m.load .int32 b 4 = some (.int word))
    (store : m.store .int32 b 4 (.int (marked word)) = some after) :
    SpecialHeader .array after b ↔ SpecialHeader .array m b := by
  refine SpecialHeader.iff_of_eq ?_ (Memory.State.load_store_other_same_block store (by decide))
    (fun _ => Memory.State.rangePermission_store store ..)
    (fun _ => Memory.State.load_store_other_same_block store (by decide))
  change Memory.dereferenceLocation (.int .i32 .signed Clight.noAttr) after b
    Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
    Memory.dereferenceLocation (.int .i32 .signed Clight.noAttr) m b
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
  rw [Memory.dereferenceLocation_bits (position := 24) (width := 8) (byte := 4) rfl rfl
      (offset := Layout.packedHeaderOffset) rfl (load_marked store),
    Memory.dereferenceLocation_bits (position := 24) (width := 8) (byte := 4) rfl rfl
      (offset := Layout.packedHeaderOffset) rfl load, tag_kept]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayLinear
