/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.String.Set
public import CertiLean.Tactic.Certify.String.Writes

/-! # Setting a character at a raw UTF-8 position -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StringWriteOp stringObject_valid)
open CertiLean.Runtime (stringRuntimeBytes)
open Contract (ArrayHeaderKept StringUtf8Set)

/-- The ASCII store keeps the header, permissions, and all other blocks. -/
theorem StringBlock.ascii {m : Memory.State} {b : Block} {text : String} {cap n : Nat}
    (block : StringBlock m b text cap) (c : Char) (small : n < Source.Model.bound)
    (lt : n < text.utf8ByteSize)
    (ascii : (text.toByteArray[n]'(by simpa using lt)) < 128 ∧ c.val < 128) :
    ∃ later, StringUtf8Set [.pointer b Offset.zero, .long (taggedWord n), .int c.val] m
        (.pointer b Offset.zero) later ∧ InPlaceWrite b m later ∧
      StringBlock later b (String.Pos.Raw.set text ⟨n⟩ c) cap := by
  have inside : n < text.toByteArray.data.toList.length := by simpa using lt
  have byte : (stringRuntimeBytes text)[n]? = some (text.toByteArray[n]'(by simpa using lt)) := by
    rw [stringRuntimeBytes, List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
    rfl
  have room : text.utf8ByteSize + 1 ≤ cap := by
    obtain ⟨_, eq, _, _, _, ⟨k, read, enough⟩, _⟩ := id block.rep
    cases eq
    cases read.symm.trans block.cap
    rw [UInt64.toNat_ofNat_of_lt' (by have := block.fits; omega)] at enough
    exact enough
  obtain ⟨later, stored⟩ := m.store_exists_of_validAccess .int8Unsigned b
    (stringDataOffset + n : Nat) (.int c.val)
    (block.validAccess (by omega) (by simp [Memory.chunkSize, stringDataOffset]; omega)
      (by simp [Memory.aligned, Memory.chunkAlignment]))
  have call : StringUtf8Set [.pointer b Offset.zero, .long (taggedWord n), .int c.val] m
      (.pointer b Offset.zero) later :=
    ⟨_, text, n, c, rfl, block.rep, small, rfl,
      .inr ⟨_, _, rfl, block.one, lt, byte, ascii.1, ascii.2, stored⟩⟩
  have same : ArrayHeaderKept b m later :=
    ⟨fun _ _ apart => Memory.State.load_store_other_same_block stored
      (by right; unfold stringDataOffset; omega),
     fun _ _ _ _ => Memory.State.rangePermission_store stored ..⟩
  exact ⟨later, call, ⟨Memory.State.nextBlock_store stored,
    fun _ ne => Memory.State.store_agreesAt_of_ne ne stored,
    same.load _ (.inl (by decide)), same.validAccess ..⟩,
    block.kept same (call.result_rep block.rep small).2⟩

/-- The counted set operation. Invalid positions preserve the old pointer. A non-ASCII
replacement drops the old string before allocating the new one. -/
theorem StringWriteLaws.set
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ids : ProjectionHeaderClight.Identifiers} {s later : CertiLean.Runtime.State}
    (laws : StringWriteLaws fresh good)
    {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {text : String} {old : Nat}
    {i r : CertiLean.Runtime.Value} {c : Char}
    (found : s.heap a = some o)
    (payload : o.payload = .string (text.utf8ByteSize + 1) old text.length (stringRuntimeBytes text))
    (step : StringWriteOp.SetStep a o text old s i c later r) :
    RuleRefines (WithCounts 0 good) ids StringUtf8Set.counted
      [.heap a, i, .scalar (.uint32 c.val)] s later r := by
  intro reserved world memory words relation held valid related
  cases related with
  | cons head tail =>
  cases tail with
  | cons index tail =>
  cases tail with
  | cons ch tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  cases ch.representation
  have left := laws.reads held.2 (text := text) ⟨a, o, _, _, _, rfl, found, payload⟩
  cases i with
  | scalar => contradiction
  | heap b =>
    obtain ⟨_, rfl, rfl⟩ := step
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp index
    exact ⟨_, _, _, .inr ⟨_, text, _, c, rfl, left, .inl ⟨⟨_, rfl⟩, rfl, rfl⟩⟩,
      .refl relation held, head⟩
  | tagged n =>
    cases index.representation
    obtain ⟨small, effect⟩ := step
    split at effect
    · rename_i h
      split at effect
      · rename_i ascii
        cases effect with
        | inPlace one _ room =>
          obtain ⟨finalMemory, call, kept, result⟩ :=
            (laws.exclusive held (relation.heapAddressBelow found) found payload one).ascii c small h.1 ascii
          exact ⟨_, world, finalMemory, .inl call,
            .replaceInPlace laws.replacement.keepsWrite relation held found one.symm
              (fun _ _ _ => nofun) (stringObject_valid room) kept (laws.new result), head⟩
        | copy grow give fits room =>
          obtain ⟨finalMemory, call, steps, result⟩ := laws.copy relation held valid found payload give
            (words := [.long (taggedWord n), .int c.val]) (write := StringUtf8Set) grow fits room
            (fun _ _ block => block.ascii c small h.1 ascii)
          refine ⟨_, _, finalMemory, .inr ⟨_, text, _, c, rfl, left, .inr ⟨n, rfl, small, ?_⟩⟩,
            steps, result⟩
          rw [dite_eq_left h, ite_eq_left ascii]
          exact call
      · rename_i unicode
        cases effect with
        | @unicode out exclusive middle give fits =>
          obtain ⟨released, step, beside⟩ := laws.giveUp relation held found payload give
          let out := String.Pos.Raw.set text ⟨n⟩ c
          have room : out.utf8ByteSize + 1 ≤ out.utf8ByteSize + 1 := Nat.le_refl _
          obtain ⟨finalMemory, storage, made⟩ := Contract.StringStorage.exists released out.length
            (cells := Memory.injectBytes (stringRuntimeBytes out))
            (capacity := out.utf8ByteSize + 1) (by simp [Memory.injectBytes]) fits
          obtain ⟨next, related⟩ := laws.allocate step.relation step.tied
            (fun b hb => beside.validBlock_iff.mpr (valid b hb)) made room
            (StringBlock.of_storage storage room fits)
          refine ⟨_, _, finalMemory, .inr ⟨_, text, _, c, rfl, left, .inr ⟨n, rfl, small, ?_⟩⟩,
            step.trans next, related⟩
          rw [dite_eq_left h, ite_eq_right unicode]
          unfold Contract.SetUnicode
          rw [← String.Pos.set_eq_append, ← CertiLean.Runtime.StringSet.raw_eq_pos]
          refine ⟨fits, exclusive, released, ?_, beside.runs, rfl, ?_⟩
          · rw [held.1.countAt_one_iff found]
            exact give.one
          · unfold out at storage
            rw [CertiLean.Runtime.StringSet.length_set] at storage
            exact storage
    · rename_i miss
      obtain ⟨rfl, rfl⟩ := effect
      refine ⟨_, _, _, .inr ⟨_, text, _, c, rfl, left, .inr ⟨n, rfl, small, ?_⟩⟩,
        .refl relation held, head⟩
      rw [dite_eq_right miss]
      exact ⟨rfl, rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime
