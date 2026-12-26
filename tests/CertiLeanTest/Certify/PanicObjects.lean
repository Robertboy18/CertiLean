/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Calls.Panic
import CertiLean.Tactic.Certify.Route.Arrays
import CertiLean.Tactic.Certify.Route.Ready

/-!
# A panic for every count of its message

The source step of `panicCore` and the contract of `lean_panic_fn_borrowed` speak of a message that is
a string object, and the claims about a function that panics speak of a memory with the tie of a
counted body (`RouteTie`). These are closed instances with every switch of the tie on, for every
message that fits in the address space and every count of it:

* `exists_message`: from every memory with the tie, a later one has one more string object. Its count
  is the one of the static object of a string literal, which is never counted, or `n + 1` references.
* `exists_call`: a memory with a default value and a message, the source step of a panic on them and
  the call of the contract, after which the tie holds again. The default value gets one reference more.
  A static message stays, a shared one loses one reference, and the last reference frees the message.
-/

namespace CertiLeanTest.Certify.PanicObjects

open Lean (Name)
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcherIds)
open CertiLean.Source.Model (PanicOp)
open CertiLean.Source.Claim (stringRep)

/-- **From every memory with the tie, a later one has one more string object**, of any text that fits
and any count that `references` names: none, as the static object of a string literal (`m_rc` 0), or
`n + 1` references of one thread. It is the string of `lean_mk_string_unchecked` with another word in
its count. -/
theorem exists_message {need : RouteNeeds} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
    {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (framed : ghost.Framed)
    (ready : TieReady dispatcherIds (RouteTie need code strings ghost entry) allocation state memory)
    {text : String} {pointer : Value} (literal : LiteralStringArgumentMemory memory pointer text)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    {references : CertiLean.Runtime.RefCount} {rc : Int32} (encodes : references.Encodes rc)
    (kind : references = .uncounted ∨ ∃ n, references = .singleThreaded (n + 1)) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State),
      TieReady dispatcherIds (RouteTie need code strings ghost entry) later
        (state.allocate
          ((CertiLean.Runtime.HeapObject.initialString text).withReferences references)).1
        laterMemory := by
  obtain ⟨_, stringMemory, -, allocated, holds, -⟩ :=
    CertiLean.Source.Claim.stringAllocationMemory_fresh literal fits
  have writable := CertiLean.Source.Claim.stringAllocationMemory_countWritable allocated
  obtain ⟨laterMemory, stored⟩ := stringMemory.store_exists_of_validAccess .int32
    memory.nextBlock 0 (.int rc.toUInt32) writable
  -- The count word is the only word of the block that changes.
  have loads : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      laterMemory.load chunk memory.nextBlock offset =
        stringMemory.load chunk memory.nextBlock offset :=
    fun _ _ above => Memory.State.load_store_other_same_block stored (.inl above)
  have valid : laterMemory.validBlock memory.nextBlock := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store stored]
    exact (stringAllocationMemory_objectAllocationMemory allocated).freshBlockValid
  have string : stringRep.holds laterMemory text (.pointer memory.nextBlock Offset.zero) :=
    CertiLean.Source.Claim.stringRep_iff.mpr (CertiLean.Source.Claim.stringRepAt_transfer loads
      (Memory.State.loadBytes_store_of_ge stored (by decide))
      (CertiLean.Source.Claim.stringRep_iff.mp holds))
  have bits : Memory.dereferenceLocation ProjectionHeaderClight.signedIntType laterMemory
        memory.nextBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType stringMemory
        memory.nextBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) := by
    simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk]
    rw [loads _ _ (by decide)]
  have live : references.Live := by
    rcases kind with rfl | ⟨n, rfl⟩
    · trivial
    · exact Nat.succ_pos n
  obtain ⟨later, -, laterReady⟩ :=
    ready.allocate (RouteTie.keepsAllocation framed)
      ((stringAllocationMemory_preservesExistingBlocks allocated).store
        (by simp [Memory.State.validBlock]) stored) (Nat.le_refl _) valid
      (CertiLean.Runtime.HeapObject.withReferences_valid _ _
        (CertiLean.Runtime.HeapObject.initialString_valid text)
        live)
      (fun _ _ _ => nofun) (DecRef.CountAt.of_store stored) encodes
      (by rw [Memory.State.validAccess_store stored]; exact writable) fun _ _ =>
      { released := fun _ =>
          .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .string, .inl ⟨rfl, _, _, _, _, rfl⟩⟩))))
        stringCaps := fun _ _ => stringCaps_reads.count
          (fun _ _ _ _ payload => by cases payload; exact (StringArea.initial allocated holds).capacity)
          stored
        stringAreas := fun _ _ _ => stringAreas_reads.count
          (fun _ _ _ _ payload => by cases payload; exact StringArea.initial allocated holds)
          stored
        scalarHeaders := by
          rintro _ _ (⟨rfl, -⟩ | ⟨-, _, _, _, _, same⟩ | ⟨-, _, _, same, _⟩) -
          · exact (SpecialHeader.iff_of_eq (kind := .string) bits
              (Memory.State.load_store_other_same_block stored (.inr (by decide)))
              (fun _ => Memory.State.rangePermission_store stored ..)
              (fun _ => loads _ _ (by decide)) nofun).mpr (.stringAllocation allocated)
          · cases same
          · cases same
        others := fun _ _ _ => by
          obtain ⟨-, small, read⟩ := HeaderTagRelation.stringAllocation allocated
          exact ⟨valid, small, by unfold Memory.dereference at read ⊢; rw [bits]; exact read⟩
        reads := fun _ => ⟨nofun, fun _ =>
          ⟨fun _ _ _ _ payload => ⟨text, by cases payload; rfl, ObjectReading.ofRep (self := _) string⟩,
            nofun⟩⟩ }
  exact ⟨later, laterMemory, laterReady⟩

/-- **The source step of a panic for every count of its message.** The default value is the object at
the address 0, which gets one reference more, and the message is the string object at the address 1,
which has after the step what `RefCount.decrementNonfinal` leaves of its count: nothing when the call
has the last reference. -/
theorem exists_step {state : CertiLean.Runtime.State} {text : String}
    {value : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount}
    (first : state.heap 0 = some value)
    (second : state.heap 1 =
      some ((CertiLean.Runtime.HeapObject.initialString text).withReferences references))
    (kind : references = .uncounted ∨ ∃ n, references = .singleThreaded (n + 1)) :
    ∃ later : CertiLean.Runtime.State,
      PanicOp.core.Step [.tagged 0, .heap 0, .heap 1] state later (.heap 0) ∧
      later.heap 0 = some (value.withReferences (value.header.references.increment 1)) ∧
      later.heap 1 = references.decrementNonfinal.map
        (CertiLean.Runtime.HeapObject.initialString text).withReferences := by
  have found : (state.replaceObject 0
      (value.withReferences (value.header.references.increment 1))).heap 1 =
        some ((CertiLean.Runtime.HeapObject.initialString text).withReferences references) := second
  have string : CertiLean.Source.Model.StringAt state text (.heap 1) :=
    ⟨_, _, _, _, _, rfl, second, rfl⟩
  have taken := CertiLean.Runtime.Increment.heap (count := 1) (check := true) first
  rcases kind with rfl | ⟨_ | n, rfl⟩
  · exact ⟨_, ⟨_, _, text, _, rfl, string, taken, .tail (.uncounted found rfl) (.refl _ _)⟩, rfl,
      found⟩
  · exact ⟨_, ⟨_, _, text, _, rfl, string, taken,
      .tail (.final found .singleThreaded rfl) (.refl _ _)⟩, rfl, rfl⟩
  · exact ⟨_, ⟨_, _, text, _, rfl, string, taken, .tail (.nonfinal found rfl) (.refl _ _)⟩, rfl,
      rfl⟩

/-- **A panic has a call at a memory with the full tie, for every message and every count of it.** The
default value, with one reference, is at the address 0 and the message, with the count `references`, at
the address 1; `x` and `y` are their words, two different pointers. The source step of `panicCore` and
the contract of `lean_panic_fn_borrowed` have a call that returns the default value with a second
reference, takes one from the message or frees it, and leaves a memory with the tie. -/
theorem exists_call (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    {references : CertiLean.Runtime.RefCount} {rc : Int32} (encodes : references.Encodes rc)
    (kind : references = .uncounted ∨ ∃ n, references = .singleThreaded (n + 1)) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation laterAllocation : BlockAllocation)
      (state later : CertiLean.Runtime.State) (memory laterMemory : Memory.State) (x y : Value),
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString text) ∧
      state.heap 1 =
        some ((CertiLean.Runtime.HeapObject.initialString text).withReferences references) ∧
      allocation.ArgumentsRelation [.heap 0, .heap 1] [x, y] ∧ x ≠ y ∧
      PanicOp.core.Step [.tagged 0, .heap 0, .heap 1] state later (.heap 0) ∧
      later.heap 0 = some
        ((CertiLean.Runtime.HeapObject.initialString text).withReferences (.singleThreaded 2)) ∧
      later.heap 1 = references.decrementNonfinal.map
        (CertiLean.Runtime.HeapObject.initialString text).withReferences ∧
      Contract.PanicReturns [x, y] memory x laterMemory ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry)
        laterAllocation later laterMemory := by
  obtain ⟨start, literal, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty text
  have framed := MpzGhost.withMalloc_framed (BlockAllocation.entry start.nextBlock)
    CertiLean.Runtime.Heap.empty
  -- the default value and the message
  obtain ⟨_, _, -, kept, first⟩ := RouteTie.exists_string (projectionIds := dispatcherIds)
    framed.headed
    (RouteTie.ready_empty (digits := .witness) (need := (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds))
      (code := fun _ => .pointer .one Offset.zero) (strings := True) start) literal fits
  obtain ⟨block, same, valid, read⟩ := literal
  obtain ⟨allocation, memory, ready⟩ := exists_message framed.headed first
    ⟨block, same, kept.validBlock valid, read.ofPreservesExistingBlocks valid kept⟩ fits encodes kind
  -- the call
  obtain ⟨later, step, value, message⟩ := exists_step (text := text)
    (state := ((CertiLean.Runtime.State.empty.allocate (.initialString text)).1.allocate
      ((CertiLean.Runtime.HeapObject.initialString text).withReferences references)).1) rfl rfl kind
  have below : ∀ address < 2, address < allocation.sourceNext := fun _ small =>
    ready.1.sourceNext_eq ▸ small
  have related : ∀ address < 2, allocation.ValueRelation (.heap address)
      (.pointer (allocation.embedding address) Offset.zero) := fun address small =>
    EmbeddedValueRelation.heap_iff.mpr ⟨below address small, rfl⟩
  have arguments : allocation.ArgumentsRelation [.heap 0, .heap 1]
      [.pointer (allocation.embedding 0) Offset.zero,
        .pointer (allocation.embedding 1) Offset.zero] :=
    .cons (related 0 (by decide)) (.cons (related 1 (by decide)) .nil)
  letI : ObjectReading := .constant
  obtain ⟨_, laterAllocation, laterMemory, call, left, -⟩ :=
    CertiLean.Tactic.Certify.PanicCall.refines (ids := dispatcherIds)
      (ghost := MpzGhost.withMalloc (BlockAllocation.entry start.nextBlock)
        CertiLean.Runtime.Heap.empty)
      (by
        intro ids
        exact (RouteTie.step (projectionIds := ids) framed.headed).increment (ids := ids))
      (RouteTie.releasesObjects framed rfl) (fun held => ((held.reads rfl).2 trivial).1) step ready.1
      ready.2 (fun _ => False.elim) arguments
  obtain ⟨_, _, _, listed, rest⟩ := call
  cases listed
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, ready, rfl, rfl, arguments, fun equal => ?_, step, value,
    message, ⟨_, _, _, rfl, rest⟩, left.relation, left.tied⟩
  injection equal with blocks
  exact absurd (allocation.embedding.injective_below (below 0 (by decide)) (below 1 (by decide))
    blocks) (by decide)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_call

/-! The three kinds of a message: static, shared and with one reference. -/

example (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :=
  exists_call text fits (references := .uncounted) (rc := 0) rfl (.inl rfl)

example (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :=
  exists_call text fits (references := .singleThreaded 2) (rc := 2) ⟨by decide, by decide⟩
    (.inr ⟨1, rfl⟩)

example (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :=
  exists_call text fits (references := .singleThreaded 1) (rc := 1) ⟨by decide, by decide⟩
    (.inr ⟨0, rfl⟩)

end CertiLeanTest.Certify.PanicObjects
