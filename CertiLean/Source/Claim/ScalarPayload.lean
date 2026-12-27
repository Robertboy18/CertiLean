/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ScalarArray

import all Init.Data.FloatArray.Basic

/-!
# From Lean scalar arrays to the bytes of an LCNF object

The source steps read the bits of each element of a `FloatArray`, for both
tagged and word indices. The encoding is little-endian on LP64.
-/

@[expose] public section

namespace CertiLean.Source.Model.ScalarKind

open CertiLean.CompCert.V318.Concrete.Memory

/-- A byte payload needs no decoding. A word index selects Lean's own byte. -/
theorem byte_uget (a : ByteArray) (i : USize) (h : i.toNat < a.size) :
    (ScalarKind.byte.elements a.data.toList)[i.toNat]? = some (a.uget i h) := by
  cases a with
  | mk data =>
    rw [elements, Array.getElem?_toList, Array.getElem?_eq_getElem (show i.toNat < data.size from h)]
    rfl

/-- Encode an arbitrary list of IEEE bit patterns as consecutive eight-byte words. -/
def pack (xs : List UInt64) : List UInt8 :=
  xs.flatMap fun x => bytesOfNat 8 x.toNat

/-- The size in bytes is eight times the number of words. -/
theorem pack_length (xs : List UInt64) : (pack xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (bytesOfNat 8 x.toNat ++ pack xs).length = _
    rw [List.length_append, bytesOfNat_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- The indexed slice of a packed array is exactly one complete word. -/
private theorem chunk_at (xs : List UInt64) (i : Nat) (h : i < xs.length) :
    ((pack xs).drop (8 * i)).take 8 = bytesOfNat 8 xs[i].toNat := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    change ((bytesOfNat 8 x.toNat ++ pack xs).drop (8 * i)).take 8 = _
    cases i with
    | zero => exact List.take_left (l₁ := bytesOfNat 8 x.toNat) (l₂ := pack xs)
    | succ i =>
      rw [Nat.mul_succ, List.drop_append, List.drop_eq_nil_of_le (by simp),
        List.nil_append, bytesOfNat_length, Nat.add_sub_cancel, List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

/-- Decoding preserves every bit, including the sign of zero and NaN payload bits. -/
theorem elements_pack (xs : List UInt64) : ScalarKind.float.elements (pack xs) = xs := by
  refine List.ext_getElem (length (k := .float) (pack_length xs)) fun i _ hi => ?_
  simp only [elements, List.getElem_map, List.getElem_range, chunk_at xs i hi,
    natOfBytes_bytesOfUInt64, UInt64.ofNat_toNat]

/-- The bytes of a list of elements, in the layout that `elements` reads. -/
def bytes : (k : ScalarKind) → List k.Element → List UInt8
  | .byte, xs => xs
  | .float, xs => pack xs

/-- Each element takes its width. -/
theorem bytes_length (k : ScalarKind) (xs : List k.Element) :
    (k.bytes xs).length = k.width * xs.length := by
  cases k with
  | byte => exact (Nat.one_mul _).symm
  | float => exact pack_length xs

/-- The elements of these bytes are those of the list. -/
theorem elements_bytes (k : ScalarKind) (xs : List k.Element) : k.elements (k.bytes xs) = xs := by
  cases k with
  | byte => rfl
  | float => exact elements_pack xs

/-- Encode Lean's actual `FloatArray` without any floating-point arithmetic. -/
def payload (a : FloatArray) := pack (a.data.toList.map Float.toBits)

/-- The byte layout counts the elements of the original Lean array. -/
theorem payload_length (a : FloatArray) : (payload a).length = 8 * a.size := by
  cases a
  simp [payload, pack_length, FloatArray.size]

/-- With a boxed index the source step selects the bits of Lean's `FloatArray.get`. -/
theorem get_bits (a : FloatArray) (i : Nat) (h : i < a.size) :
    (ScalarKind.float.elements (payload a))[i]? = some (a.get i h).toBits := by
  rw [payload, elements_pack, List.getElem?_map, Array.getElem?_toList]
  cases a with
  | mk data =>
    rw [Array.getElem?_eq_getElem (show i < data.size from h)]
    rfl

/-- Lean's `ByteArray.set` replaces the element at the index. -/
theorem byte_set (a : ByteArray) (i : Nat) (b : UInt8) (h : i < a.size) :
    (a.set i b h).data.toList =
      ScalarKind.byte.bytes ((ScalarKind.byte.elements a.data.toList).set i b) := by
  cases a
  exact Array.toList_set _ i b h

/-- Lean's `FloatArray.set` replaces the bits of the element at the index. -/
theorem float_set (a : FloatArray) (i : Nat) (x : Float) (h : i < a.size) :
    payload (a.set i x h) =
      ScalarKind.float.bytes ((ScalarKind.float.elements (payload a)).set i x.toBits) := by
  cases a
  simp only [payload, bytes, elements_pack]
  exact congrArg pack
    ((congrArg (List.map Float.toBits) (Array.toList_set _ i x h)).trans List.map_set)

/-- With a word index the same layout gives the bits of Lean's `FloatArray.uget`. -/
theorem uget_bits (a : FloatArray) (i : USize) (h : i.toNat < a.size) :
    (ScalarKind.float.elements (payload a))[i.toNat]? = some (a.uget i h).toBits := by
  cases a
  exact get_bits _ i.toNat h

end CertiLean.Source.Model.ScalarKind
