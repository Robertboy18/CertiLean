/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayReserve
public import CertiLean.Simulation.Concrete.Main.DecRef

/-!
# Releasing the old buffer after copying

A scalar array has no children. The ordinary reference-count rules therefore
release at most one block. If its count survives, the bytes stay available.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (byteArrayRep)

/-- The old block is the only block touched by the decrement. A surviving array
has the new count, the old capacity and exactly the same payload. -/
structure Dropped (m out : Memory.State) (b : Block) (c : Nat) (rc : Int32) (xs : List UInt8) :
    Prop where
  release : DecRefRuntimeLayer.Release m b out
  frontier : out.nextBlock = m.nextBlock
  agrees : ∀ q, q ≠ b → m.AgreesAt out q
  survives : ∀ r, CertiLean.Runtime.RcModel.decRef rc = some r →
    Buffer out b c r ∧ byteArrayRep.holds out xs (.pointer b Offset.zero)

variable {m out : Memory.State} {b : Block} {c : Nat} {xs : List UInt8} {rc : Int32}

/-- A count with no successor takes the cold branch and frees a single scalar
array. The tag, the element size 1 and the capacity are read from the block, and
the size that the C computes from them is the size word of the block. -/
private theorem dropLast (buf : Buffer m b c rc)
    (last : CertiLean.Runtime.RcModel.decRef rc = none) :
    ∃ out, Dropped m out b c rc xs := by
  have nz : rc ≠ 0 := by
    rintro rfl
    cases last
  have low : ¬ 1 < rc := by
    intro high
    rw [CertiLean.Runtime.RcModel.decRef_of_one_lt high] at last
    cases last
  have cold : CertiLean.Runtime.RcModel.decRefCold rc = none := by
    simpa [CertiLean.Runtime.RcModel.decRef, low, nz] using last
  obtain ⟨out, freed⟩ := buf.release nz
  obtain ⟨bytes, read⟩ := buf.tag
  refine ⟨out, .cold buf.count low nz (.released buf.count cold
    (.scalar (.intro (.inr (.inl rfl))
      (DecRefRuntimeLayer.tagRead_of_headerLoad (objectFields := 1) (blockBytes := bytes) read
        (by decide)) ⟨1, _, ?_, buf.capacity, (buf.allocation nz).trans ?_⟩ freed) .done)),
    Memory.State.nextBlock_mallocFree freed,
    fun _ ne => Memory.State.mallocFree_agreesAt_of_ne ne freed, by simp [last]⟩
  · have other := dereference_headerField (position := 16) (width := 8) read (by decide) (by decide)
    rwa [header, extractBitfield_otherByte_setHeaderTagOther _ _ 1 (by decide)] at other
  · rw [Offset.ofInt_natCast, UInt64.ofNat_add,
      show ((1 : UInt32) &&& 0x7f).toUInt64 = 1 by decide, UInt64.one_mul]
    rfl

/-- Every readable scalar buffer can be released after its live bytes are copied.
This includes persistent buffers and count words on which decrement is stopped. -/
theorem drop (buf : Buffer m b c rc) (held : byteArrayRep.holds m xs (.pointer b Offset.zero)) :
    ∃ out, Dropped m out b c rc xs := by
  cases h : CertiLean.Runtime.RcModel.decRef rc with
  | none => exact dropLast buf h
  | some next =>
    by_cases same : next = rc
    · subst next
      refine ⟨m, .of_decRef buf.count h (.inl ⟨rfl, rfl⟩), rfl, fun _ _ => .refl _ _, ?_⟩
      intro r found
      cases h.symm.trans found
      exact ⟨buf, held⟩
    have nz : rc ≠ 0 := by
      rintro rfl
      exact same (Option.some.inj h).symm
    obtain ⟨out, stored⟩ := m.store_exists_of_validAccess .int32 b 0 (.int next.toUInt32)
      (buf.valid nz).1
    refine ⟨out, .of_decRef buf.count h (.inr ⟨same, stored⟩),
      Memory.State.nextBlock_store stored, fun _ ne => Memory.State.store_agreesAt_of_ne ne stored, ?_⟩
    intro r found
    cases h.symm.trans found
    exact ⟨buf.store stored (by decide) (.inl (by decide)) (.inl (by decide))
      (.of_store stored) (fun _ => nz), Source.Model.ScalarKind.holds_store_count (k := .byte) stored held⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
