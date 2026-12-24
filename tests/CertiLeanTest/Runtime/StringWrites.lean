/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.String.WriteCalls
import CertiLean.Tactic.Axioms

/-! # Growing a string and appending Unicode scalars -/

namespace CertiLeanTest.Runtime.StringWrites

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.StringCall (stringRep_holds_ofAgreesAt)
open CertiLean.Source.Claim (stringRep_object)
open CertiLean.Runtime (stringRuntimeBytes)
open Contract (StringCopies StringStorage StringPush)

/-- Starting from empty memory, grow a one-byte string and push any Unicode scalar.
The new block has capacity seven and contains the Lean result. -/
theorem grow (c : Char) :
    ∃ m later, StringBlock m Memory.empty.nextBlock "" 1 ∧
      StringPush.counted [.pointer Memory.empty.nextBlock Offset.zero, .int c.val] m
        (.pointer m.nextBlock Offset.zero) later ∧
      StringBlock later m.nextBlock ("".push c) 7 := by
  obtain ⟨m, storage, made⟩ := StringStorage.exists Memory.empty "".length (capacity := 1)
    (cells := Memory.injectBytes (stringRuntimeBytes "")) (by decide) (by decide)
  have old := StringBlock.of_storage (text := "") storage (by decide) (by decide)
  obtain ⟨freed, _, free, _⟩ := old.header.mallocFree
  obtain ⟨copy, copied, _, _, allocated, bytes, same⟩ :=
    StringCopies.exists_beside (exclusive := true) (capacity := 7)
      made.freshBlockValid (stringRep_object old.rep) ⟨fun _ => rfl, fun _ => old.one⟩
      (by decide) (by decide) ((RunsBeside.mallocFree made.freshBlockValid free).mono
        fun kept ran => ⟨old.header.sized.of_agreesAt (kept.agrees _ made.freshBlockValid), ran⟩)
  have fresh := StringBlock.of_storage (text := "") bytes (by decide) (by decide)
  have ready := fresh.kept (.of_agreesAt same) (stringRep_holds_ofAgreesAt fresh.rep same)
  obtain ⟨later, pushed, _, out⟩ := ready.push c (by decide)
  exact ⟨m, later, old, .inr ⟨_, _, "", _, true, copy, rfl, old.cap, fun _ => by decide,
    copied, pushed⟩, out⟩


/-- The last thread-shared reference takes the shared growth formula and frees the
old object. It cannot enter the exclusive branch even with ample spare space. -/
theorem lastShared (s : CertiLean.Runtime.State) (c : Char) :
    let shared := (CertiLean.Source.Model.stringObject "" 30).withReferences (.multiThreaded 1)
    let before := (s.allocate shared).1
    ∃ after, CertiLean.Source.Model.StringWriteOp.Step .push
        [.heap s.next, .scalar (.uint32 c.val)] before after (.heap (s.next + 1)) ∧
      after.heap s.next = none ∧
      after.heap (s.next + 1) = some (CertiLean.Source.Model.stringObject ("".push c) 12) := by
  intro shared before
  have found : before.heap s.next = some shared := s.allocate_lookup shared
  have give : CertiLean.Source.Model.ReleaseString s.next shared before false
      (before.eraseObject s.next) := .free .multiThreaded
  have room : ("".push c).utf8ByteSize + 1 ≤ 12 := by
    rw [String.utf8ByteSize_push]
    have := c.utf8Size_le_four
    simp
    omega
  refine ⟨_, ⟨_, shared, "", 30, _, rfl, found, rfl, rfl, rfl, c, rfl,
    .copy (op := .push) (text := "") (old := 30) (exclusive := false) nofun
      give (by decide) room⟩, ?_, ?_⟩
  · simp [CertiLean.Runtime.State.allocate, CertiLean.Runtime.State.eraseObject,
      CertiLean.Runtime.Heap.insert, CertiLean.Runtime.Heap.erase, before]
  · exact CertiLean.Runtime.State.allocate_lookup _ _

/-- With an inconsistent allocation size, only a nonfinal drop can succeed. -/
theorem wrongSize {m later : Memory.State} {b : Block} {cap : UInt64} {exclusive : Bool}
    (capacity : m.load .int64 b 16 = some (.long cap))
    (wrong : m.load .int64 b (-8) ≠ some (.long (32 + cap)))
    (run : Contract.GiveUpString exclusive b m later) :
    exclusive = false ∧ KeptDrop m b later := by
  have bad : ¬ RefCountRuntimeLayer.SizedBlock .string m b := by
    rintro ⟨c, read, size⟩
    cases capacity.symm.trans read
    exact wrong size
  cases exclusive <;> simp [Contract.GiveUpString, bad] at run ⊢
  exact run

#assert_axioms named grow lastShared wrongSize

end CertiLeanTest.Runtime.StringWrites
