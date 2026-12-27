/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayGrow
public import CertiLean.Contract.Scalar.Empty

/-!
# Empty byte buffers and the header of a copied buffer
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset)

/-- Lean 4.37.0 `lean.h:1313-1316` allocates a width-one scalar array with size zero
and the requested capacity. Only tagged capacities that fit the allocation are covered. -/
def byteArrayEmptyEntry : Entry where
  spec :=
    let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    ⟨"lean_mk_empty_byte_array", [obj], obj⟩
  rule _ args m v out :=
    ∃ c, c < CertiLean.Source.Model.bound ∧ arrayDataOffset + c < UInt64.size ∧
      args = [.long (taggedWord c)] ∧ v = .pointer m.nextBlock Offset.zero ∧
      CertiLean.EndToEnd.Replay.ByteBuffer.build m c [] = some out

/-- Every representable capacity admits an empty allocation with the metadata of a fresh buffer. -/
theorem ByteWrite.empty (ghost : MpzGhost) (m : Memory.State) {c : Nat}
    (small : c < CertiLean.Source.Model.bound) :
    ∃ out, byteArrayEmptyEntry.rule ghost [.long (taggedWord c)] m
      (.pointer m.nextBlock Offset.zero) out ∧ Fresh m out c [] := by
  have fits : arrayDataOffset + c < UInt64.size := by
    change c < 9223372036854775808 at small
    change 24 + c < 18446744073709551616
    omega
  obtain ⟨out, made⟩ := reserve (xs := []) m (Nat.zero_le _) fits
  exact ⟨out, ⟨c, small, fits, rfl, rfl, made.build⟩, made⟩

attribute [contract_row "lean_mk_empty_byte_array" ByteWrite.empty ByteArray.emptyWithCapacity]
  byteArrayEmptyEntry

/-- A counted byte buffer supplies the tag, element width and allocation size read at release. -/
theorem ByteWrite.Buffer.special {m : Memory.State} {b : Block} {c : Nat} {rc : Int32}
    (buf : Buffer m b c rc) (owned : rc ≠ 0) : SpecialHeader .scalarArray m b := by
  obtain ⟨bytes, word⟩ := buf.tag
  exact ScalarReserve.special .byte (bytes := bytes) word buf.capacity buf.fits
    (buf.allocation owned) (buf.free owned)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
