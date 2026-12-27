/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Array
public import CertiLean.Contract.Scalar.Reserve
public import CertiLean.Simulation.Concrete.Data.Release

/-! # Empty scalar-array calls and their eventual release

The returning branch of `lean_mk_empty_float_array` in Lean 4.37 (lean.h, lines
1373–1376) uses `lean_alloc_sarray(sizeof(double), 0, lean_unbox(capacity))`.
The same header proof covers the one-byte instance and counts bytes correctly
when the release code masks the high bit of the width.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

namespace ScalarReserve

/-- The allocation size computed by the runtime from the width byte and the
capacity equals the size recorded by malloc, for both scalar element kinds. -/
theorem special (kind : ScalarKind) {m : Memory.State} {b : Block} {c : Nat} {bytes : Int}
    (tagged : m.load .int32 b 4 = some (.int (setHeaderTagOther (sizeFieldCarrier bytes)
      (CertiLean.Runtime.SpecialTag.encode .scalarArray) kind.width)))
    (capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat c)))
    (fits : arrayDataOffset + kind.offset c < UInt64.size)
    (allocation : m.load .int64 b (-8) =
      some (.long (Offset.ofInt (Int.ofNat (arrayDataOffset + kind.offset c)))))
    (free : m.rangePermission .current b (-8) (Int.ofNat (arrayDataOffset + kind.offset c))
      .freeable = true) : SpecialHeader .scalarArray m b := by
  have small : kind.width < 256 := by cases kind <;> decide
  have tag := dereference_headerField (position := 24) (width := 8) tagged (by decide) (by decide)
  have width := dereference_headerField (position := 16) (width := 8) tagged (by decide) (by decide)
  rw [extractBitfield_setHeaderTagOther _ _ _ (by decide)] at tag
  rw [extractBitfield_otherByte_setHeaderTagOther _ _ _ small] at width
  rw [Offset.ofInt_natCast] at allocation
  refine ⟨tag, ⟨_, allocation, ?_⟩, ⟨_, _, width, capacity, ?_⟩⟩
  · rw [UInt64.toNat_ofNat_of_lt' fits]
    exact free
  · rw [allocation, UInt64.ofNat_add]
    cases kind with
    | byte =>
      rw [show ((UInt32.ofNat ScalarKind.byte.width) &&& 0x7f).toUInt64 = 1 by decide, UInt64.one_mul]
      rfl
    | float =>
      rw [show ((UInt32.ofNat ScalarKind.float.width) &&& 0x7f).toUInt64 = 8 by decide,
        show ScalarKind.float.offset c = 8 * c from rfl, UInt64.ofNat_mul]
      rfl

/-- With no live elements the size field suffices to prove the array representation. -/
theorem Layout.empty {kind : ScalarKind} {m : Memory.State} {b : Block} {c : Nat}
    (layout : Layout kind m b 0 c) : kind.rep.holds m [] (.pointer b Offset.zero) :=
  ⟨b, rfl, by cases kind <;> decide, layout.size, by simp⟩

end ScalarReserve

/-- The C argument must encode a tagged, representable capacity. -/
def floatArrayEmptyEntry : Entry where
  spec :=
    let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    ⟨"lean_mk_empty_float_array", [obj], obj⟩
  rule _ args m v out :=
    ∃ c, c < ScalarKind.float.capacityLimit ∧ args = [.long (taggedWord c)] ∧
      v = .pointer m.nextBlock Offset.zero ∧ ScalarReserve.Stores .float m 0 c out

/-- The tagged capacity branch returns a fresh empty array with a readable
header and the full permissions for a later release. -/
theorem floatArrayEmpty_model (ghost : MpzGhost) (m : Memory.State) {c : Nat}
    (small : c < ScalarKind.float.capacityLimit) :
    ∃ out, floatArrayEmptyEntry.rule ghost [.long (taggedWord c)] m
      (.pointer m.nextBlock Offset.zero) out ∧ ScalarReserve.Stores .float m 0 c out := by
  obtain ⟨out, built⟩ := ScalarReserve.allocate .float m 0 c
  exact ⟨out, ⟨c, small, rfl, rfl, built⟩, built⟩

attribute [contract_row "lean_mk_empty_float_array" floatArrayEmpty_model FloatArray.emptyWithCapacity]
  floatArrayEmptyEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
