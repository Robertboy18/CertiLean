/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.StringEq

public import CertiLean.Contract.Rows.Inline.Objects
public import CertiLean.Contract.Rows.StringEq

import all Init.Data.String.Bootstrap

/-!
# The claims of the functions that read strings

The rows of the externs of `String` whose C function reads the size, the length or a byte of a
string object, from `refines_array`: the bodies do what the contracts of
`Contract.String.ByteSize` and `Contract.String.Byte` say, which are no longer
trusted for them. The source steps are those of `Source.Model.ArrayOp.table`: a size, a length or a
position below `2 ^ 63`, and for a byte a position before the end.

`String.decEq` calls `lean_string_eq_cold`, compiled C++ of the runtime, on two strings of the same
size, so its claim is over the contract of that function (`Contract.stringEqColdEntry`).

The functions of `String.Internal` have the C functions of the public ones, so they have the same
claims.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.String

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify
open ObjectBody (Shape defined boxed)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `lean_to_string`. -/
def cast : Clight.Ident × Clight.GlobDef := defined Shape.string.castName Shape.string.cast

/-- `lean_string_size`. -/
def sizeWord : Clight.Ident × Clight.GlobDef :=
  defined "lean_string_size" (Shape.string.word "m_size")

/-- `lean_string_len`. -/
def lengthWord : Clight.Ident × Clight.GlobDef :=
  defined "lean_string_len" (Shape.string.word "m_length")

/-- `lean_string_cstr`. -/
def chars : Clight.Ident × Clight.GlobDef :=
  defined "lean_string_cstr" (Shape.string.cptr ObjectBody.char)

/-- The field `name` of `lean_string_object`, at the byte `offset`. -/
def field (name : _root_.String) (offset : Int) : Field where
  struct := cName Shape.string.struct
  name := cName name
  offset := offset

/-- `lean_string_utf8_byte_size`. -/
def byteSize : Code where
  symbol := "lean_string_utf8_byte_size"
  function := ObjectBody.stringByteSize
  callees := [sizeWord, cast, box]
  fields := [field "m_size" 8]
  dropped := ArrayOp.utf8ByteSize.dropped

/-- `lean_string_length`. -/
def length : Code where
  symbol := "lean_string_length"
  function := boxed "s" "lean_string_len" (Shape.string.word "m_length")
  callees := [lengthWord, cast, box]
  fields := [field "m_length" 24]
  dropped := ArrayOp.length.dropped

/-- `lean_string_get_byte_fast`. -/
def getByte : Code where
  symbol := "lean_string_get_byte_fast"
  function := ObjectBody.stringGetByte
  callees := [chars, cast, unbox]
  fields := [field "m_data" 32]
  dropped := ArrayOp.utf8Byte.dropped

/-- `lean_string_utf8_at_end`. -/
def atEnd : Code where
  symbol := "lean_string_utf8_at_end"
  function := ObjectBody.stringAtEnd
  callees := [isScalar, unbox, sizeWord, cast]
  fields := [field "m_size" 8]
  dropped := ArrayOp.atEnd.dropped

/-- **`lean_string_utf8_byte_size` implements `String.utf8ByteSize`.** -/
@[inline_row _root_.String.utf8ByteSize]
theorem byteSize_refines : Refines (ArrayOp.table.Step .utf8ByteSize) Objects byteSize :=
  refines_array .utf8ByteSize (entry := Contract.stringUtf8ByteSizeEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ _ valid - - ⟨_, text, rfl, holds,
        small, rfl, rfl⟩
      obtain ⟨block, rfl, -⟩ := id holds
      exact (ObjectBody.stringByteSize_reads within.nodup (within.callee (.head _))
        (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
        (within.offsets _ (.head _)) (valid 0 (.head _) block _ rfl).1 holds).meets)
    (by simp [byteSize])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3], _, _,
        ⟨3, _, _, _, _, _, rfl, rfl, rfl, by decide, rfl, rfl⟩, by passes⟩)

/-- **`lean_string_length` implements `String.length`.** -/
@[inline_row _root_.String.length]
theorem length_refines : Refines (ArrayOp.table.Step .length) Objects length :=
  refines_array .length (entry := Contract.stringLengthEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ _ valid - - ⟨_, text, rfl, holds,
        small, rfl, rfl⟩
      obtain ⟨block, rfl, fits, -, -, -, load, -⟩ := id holds
      have reads := ObjectBody.boxed_reads (runtime := runtime) (parameter := "s") within.nodup
        (within.callee (.head _)) (within.callee (.tail _ (.tail _ (.head _))))
        (by decide +kernel) (by decide +kernel) rfl
        (Shape.string.word_reads within.nodup (within.callee (.tail _ (.head _)))
          (within.offsets _ (.head _)) (by decide +kernel) (valid 0 (.head _) block _ rfl).1 load)
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide))] at reads
      exact reads.meets)
    (by simp [length])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3], _, _,
        ⟨3, _, _, _, _, _, "a", rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl⟩,
        by passes⟩)

/-- **`lean_string_get_byte_fast` implements `String.getUTF8Byte`.** -/
@[inline_row _root_.String.getUTF8Byte]
theorem getByte_refines : Refines (ArrayOp.table.Step .utf8Byte) Objects getByte :=
  refines_array .utf8Byte (entry := Contract.stringGetByteEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ _ valid - - ⟨_, text, n, rfl, holds,
        small, read, rfl⟩
      obtain ⟨block, rfl, -⟩ := id holds
      simp only [Contract.stringByteRead] at read
      split at read
      · next before =>
        cases read
        exact (ObjectBody.stringGetByte_reads within.nodup (within.callee (.head _))
          (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
          (within.offsets _ (.head _)) (valid 0 (.head _) block _ rfl).1 holds small before).meets
      · cases read)
    (by simp [getByte])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .tagged 0, .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, _, rfl, rfl, rfl, by decide +kernel, by decide, by decide +kernel,
          rfl, rfl⟩, by passes⟩)

/-- **`lean_string_utf8_at_end` implements `String.Pos.Raw.atEnd`**, at a position that is a scalar
object. -/
@[inline_row _root_.String.Pos.Raw.atEnd]
theorem atEnd_refines : Refines (ArrayOp.table.Step .atEnd) Objects atEnd :=
  refines_array .atEnd (entry := Contract.stringAtEndEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨a, o, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ _ valid - - ⟨_, text, n, rfl, holds,
        small, read, rfl⟩
      obtain ⟨block, rfl, -⟩ := id holds
      cases read
      exact (ObjectBody.stringAtEnd_reads within.nodup (within.callee (.head _))
        (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
        (within.callee (.tail _ (.tail _ (.tail _ (.head _))))) data.isScalar
        (within.offsets _ (.head _)) (valid 0 (.head _) block _ rfl).1 holds small).meets)
    (by simp [atEnd])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, rfl, rfl, rfl, by decide +kernel, by decide, rfl, rfl⟩, by passes⟩)

/-! ## The equality test -/

/-- The names of `lean_string_dec_eq` and `lean_string_eq`. -/
def eqNames : StringEqClight.Identifiers where
  toString := cName "lean_to_string"
  size := cName "lean_string_size"
  box := box.1
  stringObject := cName Shape.string.struct
  sizeMember := cName "m_size"
  object := cName "o"
  string := cName "s"
  firstTemporary := ObjectBody.t1
  secondTemporary := ObjectBody.t2
  eq := cName "lean_string_eq"
  cold := cName "lean_string_eq_cold"
  first := cName "s1"
  second := cName "s2"
  orTemporary := ObjectBody.t1
  firstSize := ObjectBody.t2
  secondSize := ObjectBody.t3
  coldTemporary := ObjectBody.t4
  decTemporary := ObjectBody.t1

/-- `lean_string_dec_eq`, which calls `lean_string_eq`, and that one `lean_string_eq_cold` of the
runtime on two strings of the same size. -/
def decEq : Code where
  symbol := "lean_string_dec_eq"
  function := StringEqClight.decEqFunction objectPointer eqNames
  callees := [
    (eqNames.eq, .function (.internal (StringEqClight.eqFunction objectPointer eqNames))),
    (eqNames.size, .function (.internal
      (StringSizeClight.sizeFunction objectPointer eqNames.toIdentifiers))),
    (eqNames.toString, .function (.internal
      (StringSizeClight.toStringFunction objectPointer eqNames.toIdentifiers))),
    (eqNames.cold, .function (.external Contract.stringEqColdEntry.external
      [objectPointer, objectPointer] ScalarClight.boolType Clight.defaultCallingConvention))]
  contracts := [Contract.stringEqColdEntry]
  fields := [field "m_size" 8]
  dropped := ArrayOp.decEq.dropped

/-- **`lean_string_dec_eq` implements `String.decEq`**, over the contract of
`lean_string_eq_cold`. -/
@[inline_row _root_.String.decEq]
theorem decEq_refines : Refines (ArrayOp.table.Step .decEq) Objects decEq :=
  refines_array .decEq (entry := Contract.stringDecEqEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0, 1]
    (by
      rintro _ _ _ _ ⟨a, b, o, o', _, _, _, _, _, _, _, _, rfl, lookup, -, lookup', -⟩ i inside
        _ at_i
      rcases (by simpa using inside : i = 0 ∨ i = 1) with rfl | rfl
      · cases at_i
        exact ⟨o, lookup⟩
      · cases at_i
        exact ⟨o', lookup'⟩)
    (by
      rintro program runtime ids ghost within data contracts _ memory _ _ valid - - ⟨_, _, text,
        text', rfl, holds, holds', rfl, rfl⟩
      obtain ⟨block, rfl, -⟩ := id holds
      obtain ⟨block', rfl, -⟩ := id holds'
      have live := valid 0 (.head _) block _ rfl
      have live' := valid 1 (.tail _ (.head _)) block' _ rfl
      obtain ⟨final, preserved, run⟩ := StringEq.callReturnsFrom_decEq
        (reading := ObjectReading.constant) eqNames
        (by decide +kernel) (by decide +kernel)
        ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
        ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
        ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
        ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))), by decide +kernel⟩
        contracts (within.offsets _ (.head _)) live.1 live'.1 live.2 live'.2 holds holds'
      exact ⟨final, preserved, run.back⟩)
    (by simp [decEq, Contract.stringEqColdEntry])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .heap 3], _, _,
        ⟨3, 3, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by passes⟩)

/-! ## A word index -/

/-- A string object of a tied state is one of the memory. -/
theorem string_holds {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (tied : ArrayCall.GatedCountedTie True True True allocation state memory)
    {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject}
    {size capacity length : Nat} {text : _root_.String} (found : state.heap a = some o)
    (payload : o.payload =
      .string size capacity length (CertiLean.Runtime.stringRuntimeBytes text)) :
    Source.Claim.stringObjectRep.holds memory text
      (.pointer (allocation.embedding a) Offset.zero) := by
  obtain ⟨other, same, holds⟩ := (tied.1.2 trivial).1 a o size capacity length _ found payload
  cases CertiLean.Runtime.stringRuntimeBytes_inj.mp same
  exact ObjectReading.object holds

/-- `lean_string_uget_byte_fast`. -/
def ugetByte : Code where
  symbol := "lean_string_uget_byte_fast"
  function := ObjectBody.stringUgetByte
  callees := [chars, cast]
  fields := [field "m_data" 32]
  dropped := [false, false, true]

/-- The calls of `String.Internal.ugetUTF8Byte`: a string, a word below its UTF-8 size and the
erased proof. The function is opaque in Lean, and the result is the byte that `String.getUTF8Byte`
returns at the position. -/
def UgetByte : Step := fun arguments state finalState result =>
  ∃ a o size capacity length bytes text n p, arguments = [.heap a, .scalar (.usize n), p] ∧
    state.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
    CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
    ∃ before : (⟨n.toNat⟩ : _root_.String.Pos.Raw) < text.rawEndPos, finalState = state ∧
      result = .scalar (.uint8 (text.getUTF8Byte ⟨n.toNat⟩ before))

/-- **`lean_string_uget_byte_fast` returns the byte at a word index before the end.** -/
@[inline_row _root_.String.Internal.ugetUTF8Byte]
theorem ugetByte_refines :
    Refines (.given ``_root_.String.Internal.ugetUTF8Byte UgetByte) Objects ugetByte :=
  refines_of_reads objects_keep
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within - - _ state _ _ ⟨a, o, size, capacity, length, bytes,
        text, n, p, rfl, found, payload, encoded, before, rfl, rfl⟩ reserved allocation memory
        values relation tied related
      cases related with
      | cons head rest =>
        cases rest with
        | cons word rest =>
          cases rest
          obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
          obtain ⟨representation, _⟩ := word
          cases representation
          subst encoded
          have holds := string_holds tied found payload
          have reads := ObjectBody.stringUgetByte_reads (runtime := runtime) within.nodup
            (within.callee (.head _)) (within.callee (.tail _ (.head _)))
            (within.offsets _ (.head _)) (relation.heapBlockValid found) holds (n := n.toNat) before
          rw [UInt64.ofNat_toNat] at reads
          exact ⟨_, reads, .uint8 _, trivial⟩)
    (by simp [ugetByte])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.heap 3, .scalar (.usize 0), .tagged 0], _, _,
        ⟨3, _, _, _, _, _, "a", 0, _, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl,
          rfl⟩, by passes⟩)

/-! ## The functions with the same C function -/

set_option linter.deprecated false in
/-- The calls of the deprecated `String.atEnd`: a string and a position below `2 ^ 63`. -/
def AtEnd : Step := fun arguments state finalState result =>
  ∃ a o size capacity length bytes text n, arguments = [.heap a, .tagged n] ∧
    state.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
    CertiLean.Runtime.stringRuntimeBytes text = bytes ∧ n < Source.Model.bound ∧
    finalState = state ∧ result = .scalar (.uint8 (_root_.String.atEnd text ⟨n⟩).toUInt8)

set_option linter.deprecated false in
/-- These calls are calls of `String.atEnd`. -/
theorem AtEnd.within : AtEnd.Within (.calls _root_.String.atEnd) := by
  rintro _ _ _ _ - ⟨a, o, _, _, _, _, text, n, rfl, found, payload, rfl, -, -, rfl⟩
  exact ⟨text, _, _, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, ⟨n⟩, _, _, rfl, .inl rfl, rfl, rfl⟩

set_option linter.deprecated false in
/-- The deprecated `String.atEnd` has the C function and the value of `String.Pos.Raw.atEnd`. -/
@[inline_row _root_.String.atEnd]
theorem oldAtEnd_refines : Refines (.of _ AtEnd AtEnd.within) Objects atEnd :=
  atEnd_refines

set_option linter.deprecated false in
/-- The calls of the deprecated `String.getUtf8Byte`: a string, a position before its end and the
erased proof. -/
def ByteAt : Step := fun arguments state finalState result =>
  ∃ a o size capacity length bytes text n p, arguments = [.heap a, .tagged n, p] ∧
    state.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
    CertiLean.Runtime.stringRuntimeBytes text = bytes ∧ n < Source.Model.bound ∧
    ∃ before : (⟨n⟩ : _root_.String.Pos.Raw) < text.rawEndPos, finalState = state ∧
      result = .scalar (.uint8 (_root_.String.getUtf8Byte text ⟨n⟩ before))

set_option linter.deprecated false in
/-- These calls are calls of `String.getUtf8Byte`. -/
theorem ByteAt.within : ByteAt.Within (.calls _root_.String.getUtf8Byte) := by
  rintro _ _ _ _ - ⟨a, o, _, _, _, _, text, n, p, rfl, found, payload, rfl, -, before, -, rfl⟩
  exact ⟨text, _, _, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, ⟨n⟩, _, _, rfl, .inl rfl, before, p,
    _, rfl, rfl, rfl⟩

set_option linter.deprecated false in
/-- The deprecated `String.getUtf8Byte` has the C function and the value of
`String.getUTF8Byte`. -/
@[inline_row _root_.String.getUtf8Byte]
theorem oldGetByte_refines : Refines (.of _ ByteAt ByteAt.within) Objects getByte :=
  getByte_refines

/-- `String.Internal.length` has the C function of `String.length`. -/
@[inline_row _root_.String.Internal.length]
theorem internalLength_refines : Refines (ArrayOp.table.Step .internalLength) Objects length :=
  length_refines

/-- `String.Internal.getUTF8Byte` has the C function of `String.getUTF8Byte`. -/
@[inline_row _root_.String.Internal.getUTF8Byte]
theorem internalGetByte_refines : Refines (ArrayOp.table.Step .internalByte) Objects getByte :=
  getByte_refines

/-- `String.Internal.atEnd` has the C function of `String.Pos.Raw.atEnd`. -/
@[inline_row _root_.String.Internal.atEnd]
theorem internalAtEnd_refines : Refines (ArrayOp.table.Step .internalAtEnd) Objects atEnd :=
  atEnd_refines

end CertiLean.Tactic.Header.Inline.String
