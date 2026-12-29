/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.StaticTag
public import CertiLean.EndToEnd.Evaluation.EqualityCaller
import CertiLean.Simulation.Concrete.Main.DecRef

/-! # Object tags with optional numeric observations

A literal arm only observes a tag. A numerical comparison additionally
requires a pointer to the word at the exact object slot. A fresh caller
exists for each requested pair, including MPZ operands. Arbitrary aliasing
is allowed whenever both observations hold in the same memory.
-/

@[expose] public section
namespace CertiLean.EmitC.TagPair
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim RuntimeRefinement
open GeneratedMain Tactic.Header.Inline

/-- A caller can provide a matching tag on a word or on a heap object.
A projected operand must additionally be stored in that same object. -/
def Holds (tag : UInt8) (field : Option NumberSlots.Field) (m : Memory.State) (v : Value) : Prop :=
  StaticTag.Observes m tag v ∧ ∀ f, field = some f →
    ∃ b, v = .pointer b .zero ∧ NumberSlots.Placed [f] m b

variable {m t : Memory.State} {tag : UInt8} {field : Option NumberSlots.Field} {v : Value}

theorem Holds.keep (h : Holds tag field m v) (ext : m.PreservesExistingBlocks t) :
    Holds tag field t v := by
  refine ⟨h.1.keep ext, ?_⟩
  intro f he
  obtain ⟨b, eq, ready⟩ := h.2 f he
  exact ⟨b, eq, ready.preserved ext⟩

/-- A complete constructor with the ordinary packed header supplies the
tag observation. Its represented payload word at a requested slot is
sufficient regardless of additional fields, padding and reference count. -/
theorem Holds.of_constructor {parent : Block} {objects : Nat} {bytes : Int}
    (valid : m.validBlock parent)
    (header : m.load .int32 parent 4 =
      some (.int (packedConstructorHeader tag.toNat objects bytes)))
    (fields : ∀ f, field = some f → ∃ word,
      m.load .int64 parent (Int.ofNat (8 + 8 * f.slot.field.val)) = some word ∧
      Numbers.Reads f.kind.codec MpzGhost.ofExtent m word f.value) :
    Holds tag field m (.pointer parent .zero) := by
  refine ⟨.heap valid (DecRefRuntimeLayer.tagRead_of_headerLoad header tag.toNat_lt), ?_⟩
  intro f eq
  obtain ⟨word, load, number⟩ := fields f eq
  refine ⟨parent, rfl, ?_⟩
  intro x member
  have same := List.mem_singleton.mp member
  subst x
  exact ⟨word, valid, load, number⟩

private def offset (i : Fin 256) : Int := Int.ofNat (8 + 8 * i.val)

/-- Allocate the number before the parent. The packed header at byte four
and the selected object word at byte eight or later are disjoint. -/
theorem place (m : Memory.State) (tag : UInt8) (field : Option NumberSlots.Field) :
    ∃ t v, m.PreservesExistingBlocks t ∧ Holds tag field t v := by
  cases field with
  | none => exact ⟨m, _, .refl _, .immediate, fun _ h => nomatch h⟩
  | some f =>
    obtain ⟨s, value, ext, live, read⟩ := f.kind.codec.build (Numbers.extent.ready m) f.value
    let pair := s.allocate 0 2056
    have writable : pair.1.validAccess .int32 pair.2 4 .writable = true := by
      apply Memory.State.allocate_validAccess <;> decide
    have fresh : ¬s.validBlock pair.2 := by simp [pair, Memory.State.validBlock]
    have moved : s.PreservesExistingBlocks pair.1 :=
      (Memory.State.PreservesExistingBlocks.refl s).allocate 0 2056
    let word := packedConstructorHeader tag.toNat (f.slot.field.val + 1) 2056
    obtain ⟨u, put⟩ := pair.1.store_exists_of_validAccess _ _ _ (.int word) writable
    have write : u.validAccess .int64 pair.2 (offset f.slot.field) .writable = true := by
      rw [Memory.State.validAccess_store put]
      apply Memory.State.allocate_validAccess
      · exact Int.natCast_nonneg _
      · change offset f.slot.field + 8 ≤ 2056
        unfold offset
        rw [Int.ofNat_eq_natCast]
        omega
      · change decide (offset f.slot.field % 8 = 0) = true
        exact decide_eq_true (by unfold offset; rw [Int.ofNat_eq_natCast]; omega)
    obtain ⟨t, save⟩ := u.store_exists_of_validAccess _ _ _ value write
    have kept := (moved.store fresh put).store fresh save
    have valid : t.validBlock pair.2 := by
      unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store save, Memory.State.nextBlock_store put]
      exact Memory.State.allocate_validBlock_new _ _ _
    have header : t.load .int32 pair.2 4 = some (.int word) := by
      rw [Memory.State.load_store_other_same_block save]
      · rw [Memory.State.load_store_same put,
          Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
            (chunk := .int32) (value := .int word) rfl rfl]
      · change offset f.slot.field + 8 ≤ 4 ∨ 4 + 4 ≤ offset f.slot.field
        unfold offset
        rw [Int.ofNat_eq_natCast]
        omega
    refine ⟨t, .pointer pair.2 .zero, ext.trans kept, Holds.of_constructor valid header ?_⟩
    intro g hit
    cases hit
    have number : Numbers.Reads f.kind.codec MpzGhost.ofExtent s value f.value := ⟨read, live⟩
    refine ⟨value, ?_, number.preserved Numbers.extent.framed kept⟩
    change t.load .int64 pair.2 (offset f.slot.field) = _
    rw [Memory.State.load_store_same save]
    exact congrArg some (Memory.decode_encode_of_canonical rfl (NumericField.canonical number))

/-- Inputs are observations on the same physical memory, with no
separation between the parents or between the numeric operands. -/
def inputs (p : CheckedProgram) (rt : Interface) (a b : UInt8)
    (left right : Option NumberSlots.Field) : Inputs Unit (ClightCall p rt) where
  Rep _ call := ∃ x y, call.arguments = [x, y] ∧ Holds a left call.memory x ∧
    Holds b right call.memory y
  covers _ := by
    obtain ⟨m, x, _, first⟩ := place Memory.empty a left
    obtain ⟨t, y, ext, second⟩ := place m b right
    exact ⟨⟨[x, y], t, .stop⟩, x, y, rfl, first.keep ext, second⟩

end CertiLean.EmitC.TagPair
