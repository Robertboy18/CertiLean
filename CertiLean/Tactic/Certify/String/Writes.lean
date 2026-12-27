/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Held
public import CertiLean.Contract.Certify.StringCall
public import CertiLean.Contract.String.Append
public import CertiLean.Contract.String.Area
public import CertiLean.Source.Claim.StringWrite
public import CertiLean.Tactic.Certify.Array.WriteCall
public import CertiLean.Tactic.Certify.InPlaceCall

/-! # String writes beside the reference counts -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (stringRep stringObjectRep)
open CertiLean.Source.Model (StringWriteOp WriteString ReleaseString stringObject)
open Contract (ArrayHeaderKept StringStorage StringCopies StringCopyRule GiveUpString)

/-- The writable block of a string with one reference. The capacity word, including
space for the terminator, agrees with the capacity of the source payload. -/
structure StringBlock (memory : Memory.State) (block : Block) (text : String)
    (capacity : Nat) : Prop where
  rep : stringRep.holds memory text (.pointer block Offset.zero)
  one : memory.load .int32 block 0 = some (.int Word32.one)
  cap : memory.load .int64 block 16 = some (.long (UInt64.ofNat capacity))
  fits : 32 + capacity < UInt64.size
  header : SpecialHeader .string memory block
  writable : memory.rangePermission .current block (-8) (32 + (capacity : Int)) .writable = true

namespace StringBlock

variable {memory later : Memory.State} {block source : Block} {text suffix out : String}
  {capacity : Nat}

theorem validAccess (held : StringBlock memory block text capacity)
    {chunk : Clight.MemoryChunk} {offset : Int} (lo : 0 ≤ offset)
    (hi : offset + (Memory.chunkSize chunk : Int) ≤ 32 + capacity)
    (aligned : Memory.aligned chunk offset = true) :
    memory.validAccess chunk block offset .writable = true := by
  rw [Memory.State.validAccess, aligned, Bool.and_true]
  apply Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _ held.writable
  all_goals first | omega | simp only [Int.ofNat_eq_natCast]; omega

theorem kept (held : StringBlock memory block text capacity)
    (same : ArrayHeaderKept block memory later)
    (rep : stringRep.holds later out (.pointer block Offset.zero)) :
    StringBlock later block out capacity :=
  ⟨rep, (same.load _ (.inl (by decide))).trans held.one,
    (same.load _ (.inr (by decide))).trans held.cap, held.fits,
    same.specialHeader.mpr held.header, (same.rangePermission ..).trans held.writable⟩

/-- The fresh block has its malloc size, permissions and string header after the copy. -/
theorem of_storage (made : StringStorage memory later capacity text.length
      (Memory.injectBytes (CertiLean.Runtime.stringRuntimeBytes text)))
    (room : text.utf8ByteSize + 1 ≤ capacity) (fits : 32 + capacity < UInt64.size) :
    StringBlock later memory.nextBlock text capacity := by
  obtain ⟨one, cap, rep⟩ := made.read room fits
  obtain ⟨_, _, _, _, _, _, ma, rc, hd, sz, cp, len, store⟩ := made
  have size : later.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (32 + (capacity : Int)))) := by
    rw [Memory.State.load_storeBytes_of_le store (by decide),
      Memory.State.load_store_other_same_block len (by decide),
      Memory.State.load_store_other_same_block cp (by decide),
      Memory.State.load_store_other_same_block sz (by decide),
      Memory.State.load_store_other_same_block hd (by decide),
      Memory.State.load_store_other_same_block rc (by decide)]
    exact Memory.State.load_malloc ma
  have range (p : Memory.Permission) :
      later.rangePermission .current memory.nextBlock (-8) (32 + (capacity : Int)) p = true := by
    rw [Memory.State.rangePermission_storeBytes store, Memory.State.rangePermission_store len,
      Memory.State.rangePermission_store cp, Memory.State.rangePermission_store sz,
      Memory.State.rangePermission_store hd, Memory.State.rangePermission_store rc,
      Memory.State.rangePermission_store ma]
    exact memory.allocate_rangePermission (-8) _ p
  have valid : later.validBlock memory.nextBlock := by
    simp only [Memory.State.validBlock, Memory.State.nextBlock_storeBytes store,
      Memory.State.nextBlock_store len, Memory.State.nextBlock_store cp,
      Memory.State.nextBlock_store sz, Memory.State.nextBlock_store hd,
      Memory.State.nextBlock_store rc, Memory.State.nextBlock_malloc ma,
      FrontendHelpers.positiveSucc_toNat]
    omega
  refine ⟨rep, one, cap, fits, ⟨?_, ⟨_, size, ?_⟩, _, cap, size.trans ?_⟩, range _⟩
  · obtain ⟨_, eq, _, header, _⟩ := id rep
    cases eq
    exact (HeaderTagRelation.ofHeaderWord valid (by decide) header
      (extractBitfield_setHeaderTagOther (sizeFieldCarrier 0) LeanHeader.constants.stringTag 0
        (by decide))).tagRead
  · rw [Offset.intOfNat_toNat_ofInt (by omega) (by simp [UInt64.size] at fits; omega)]
    exact range _
  · rw [show 32 + (capacity : Int) = Int.ofNat (32 + capacity) by simp,
      Offset.ofInt_natCast, UInt64.ofNat_add]
    rfl

/-- One append in an exclusive block. The size and length change, the capacity stays fixed. -/
theorem append (held : StringBlock memory block text capacity)
    (right : stringObjectRep.holds memory suffix (.pointer source Offset.zero))
    (ne : block ≠ source)
    (room : (text ++ suffix).utf8ByteSize + 1 ≤ capacity) :
    ∃ later,
      Contract.StringAppendAt stringObjectRep [.pointer block Offset.zero, .pointer source Offset.zero]
        memory (.pointer block Offset.zero) later ∧ InPlaceWrite block memory later ∧
      StringBlock later block (text ++ suffix) capacity := by
  rw [String.utf8ByteSize_append] at room
  have fits := held.fits
  have enough : text.utf8ByteSize + suffix.utf8ByteSize + 1 ≤ (UInt64.ofNat capacity).toNat := by
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    exact room
  have small : stringDataOffset + (text.utf8ByteSize + suffix.utf8ByteSize + 1) < UInt64.size := by
    unfold stringDataOffset
    omega
  obtain ⟨later, run⟩ := Contract.stringAppendMemory_exists_object text.utf8ByteSize
    (text ++ suffix).length right
    (by apply Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _ held.writable
        all_goals first | omega | simp only [stringDataOffset, Int.ofNat_eq_natCast]; omega)
    (held.validAccess (by decide) (by simp [Memory.chunkSize]; omega) (by decide))
    (held.validAccess (by decide) (by simp [Memory.chunkSize]; omega) (by decide))
    (held.validAccess (by omega) (by simp [Memory.chunkSize, stringDataOffset]; omega)
      (by simp [Memory.aligned, Memory.chunkAlignment]))
  obtain ⟨rep, _, agrees⟩ := Contract.stringAppendMemory_result held.rep right held.one
    held.cap enough small run
  obtain ⟨_, _, _, _, _, copy, size, len, last⟩ := Contract.stringAppendMemory_stores run
  have same : ArrayHeaderKept block memory later := by
    refine ⟨fun chunk offset apart => ?_, fun kind low high perm => ?_⟩
    · have cv := Int.ofNat_eq_natCast (Memory.chunkSize chunk)
      have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl
      rw [Memory.State.load_store_other_same_block last
          (by right; unfold stringDataOffset; omega),
        Memory.State.load_store_other_same_block len (by right; omega),
        Memory.State.load_store_other_same_block size (by omega),
        Memory.State.load_storeBytes_of_le copy (by unfold stringDataOffset; omega)]
    · rw [Memory.State.rangePermission_store last, Memory.State.rangePermission_store len,
        Memory.State.rangePermission_store size, Memory.State.rangePermission_storeBytes copy]
  refine ⟨later, ⟨_, _, _, _, _, rfl, ne, held.rep, right, held.one, held.cap, enough, small,
    run, rfl⟩, ⟨?_, agrees, same.load _ (.inl (by decide)), same.validAccess ..⟩, held.kept same rep⟩
  rw [Memory.State.nextBlock_store last, Memory.State.nextBlock_store len,
    Memory.State.nextBlock_store size, Memory.State.nextBlock_storeBytes copy]

end StringBlock

open CertiLean.Tactic.Certify.StringCall (stringRep_holds_ofAgreesAt)
open CertiLean.Source.Model (StringAt stringObject_valid)

/-- A write to the new block preserves the allocation transition. -/
theorem InPlaceWrite.afterAllocation {memory middle later : Memory.State}
    (write : InPlaceWrite memory.nextBlock middle later)
    (made : ObjectAllocationMemory memory middle) : ObjectAllocationMemory memory later := by
  have next := write.frontier.trans made.nextBlock
  refine ⟨⟨by rw [next, FrontendHelpers.positiveSucc_toNat]; omega, fun block valid =>
    (made.preservesExistingBlocks.agrees block valid).trans (write.agrees block ?_)⟩, ?_, next⟩
  · intro eq
    subst block
    simp [Memory.State.validBlock] at valid
  · simp [Memory.State.validBlock, next, FrontendHelpers.positiveSucc_toNat]

/-- The tie reads both arguments, gives the full block for an exclusive target,
and accepts a new or updated string with one reference. -/
structure StringWriteLaws
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  reads : ∀ {world state memory text a}, good world state memory →
    StringAt state text (.heap a) →
      stringObjectRep.holds memory text (.pointer (world.embedding a) Offset.zero)
  capacity : ∀ {world state memory a o size old len bytes},
    good world state memory → state.heap a = some o → o.payload = .string size old len bytes →
    memory.load .int64 (world.embedding a) 16 = some (.long (UInt64.ofNat old))
  area : ∀ {world state memory a o} {text : String} {old : Nat},
    WithCounts 0 good world state memory → a < world.sourceNext → state.heap a = some o →
    o.payload = .string (text.utf8ByteSize + 1) old text.length
      (CertiLean.Runtime.stringRuntimeBytes text) →
    o.header.references ≠ .uncounted →
      StringArea memory (world.embedding a) old ∧ SpecialHeader .string memory (world.embedding a)
  new : ∀ {world memory block text cap}, StringBlock memory block text cap →
    fresh world (stringObject text cap) memory block
  allocation : KeepsAllocation fresh good
  replacement : KeepsReplacement fresh good
  decrement : KeepsDecrement good
  release : KeepsRelease good

namespace StringWriteLaws

variable {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {world : BlockAllocation} {s middle later : CertiLean.Runtime.State} {memory : Memory.State}
  {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {text out : String} {old : Nat}

/-- At count one the ordinary header, contents and write permissions give an exclusive block. -/
theorem exclusive (laws : StringWriteLaws fresh good) (held : WithCounts 0 good world s memory)
    (below : a < world.sourceNext) (found : s.heap a = some o)
    (payload : o.payload = .string (text.utf8ByteSize + 1) old text.length
      (CertiLean.Runtime.stringRuntimeBytes text))
    (one : o.header.references = .singleThreaded 1) :
    StringBlock memory (world.embedding a) text old := by
  obtain ⟨area, header⟩ := laws.area held below found payload (by rw [one]; exact nofun)
  obtain ⟨_, eq, fits, _, rest⟩ := id (laws.reads held.2
    (text := text) ⟨a, o, _, _, _, rfl, found, payload⟩)
  cases eq
  exact ⟨⟨_, rfl, fits, area.header, rest⟩, (held.1.countAt_one_iff found).mpr one,
    area.capacity, area.fits, header, area.writable⟩

variable {exclusive : Bool}

/-- Execute the old block's release separately from the new allocation. -/
theorem giveUp (laws : StringWriteLaws fresh good)
    (relation : AllocationStateRelation ids reserved world s memory)
    (held : WithCounts 0 good world s memory)
    (found : s.heap a = some o)
    (payload : o.payload = .string (text.utf8ByteSize + 1) old text.length
      (CertiLean.Runtime.stringRuntimeBytes text))
    (give : ReleaseString a o s exclusive middle) :
    ∃ afterDrop, StepsTo (WithCounts 0 good) ids reserved world memory world middle afterDrop ∧
      RunsBeside (GiveUpString exclusive (world.embedding a)) memory afterDrop := by
  cases give with
  | free last =>
    have counted : o.header.references ≠ .uncounted := by intro eq; rw [eq] at last; cases last
    obtain ⟨_, header⟩ := laws.area held (relation.heapAddressBelow found) found payload counted
    obtain ⟨freed, _, free, _⟩ := header.mallocFree
    obtain ⟨step, run⟩ := StepsTo.of_erase laws.release relation held found free
    refine ⟨freed, step, run.mono ?_⟩
    intro inner later preserved free'
    have sized := header.sized.of_agreesAt (preserved.agrees _ (relation.heapBlockValid found))
    unfold GiveUpString
    split
    · exact ⟨sized, free'⟩
    · rename_i shared
      obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := held.1 _ _ found
      rcases last.encodes_eq encodes with rfl | rfl
      · rw [(held.1.countAt_one_iff found).mp count] at shared
        exact absurd rfl shared
      · exact .inr ⟨count.of_preservesExistingBlocks (relation.heapBlockValid found) preserved, sized, free'⟩
  | drop _ run =>
    obtain ⟨afterDrop, step, beside⟩ := StepsTo.exists_drop laws.decrement relation held run
    exact ⟨afterDrop, step, beside.mono fun _ drop => Or.inl drop⟩

/-- A new string is admitted beside the counts with no count headroom. -/
theorem allocate (laws : StringWriteLaws fresh good) {finalMemory : Memory.State} {cap : Nat}
    (relation : AllocationStateRelation ids reserved world s memory)
    (held : WithCounts 0 good world s memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (made : ObjectAllocationMemory memory finalMemory)
    (room : out.utf8ByteSize + 1 ≤ cap)
    (block : StringBlock finalMemory memory.nextBlock out cap) :
    StepsTo (WithCounts 0 good) ids reserved world memory world.extend
      (s.allocate (stringObject out cap)).1 finalMemory ∧
    world.extend.ValueRelation (.heap s.next) (.pointer memory.nextBlock Offset.zero) := by
  apply StepsTo.allocate ((CountsReady.keepsAllocation 0).and laws.allocation) relation held valid
    (stringObject_valid room) (fun _ _ _ => nofun) made
  exact ⟨.one rfl (by
    unfold DecRef.CountAt
    rw [show (1 : Int32).toUInt32 = Word32.one by decide]
    exact block.one) (block.validAccess (by decide) (by simp [Memory.chunkSize]; omega) (by decide)),
    laws.new block⟩

/-- A borrowed string survives dropping another reference to itself. -/
theorem suffix_kept {afterDrop : Memory.State} {target source : Block} {suffix : String}
    (right : stringObjectRep.holds memory suffix (.pointer source Offset.zero))
    (different : exclusive = true ∨ DecRef.CountAt memory target Offset.zero (-1) → target ≠ source)
    (run : GiveUpString exclusive target memory afterDrop) :
    stringObjectRep.holds afterDrop suffix (.pointer source Offset.zero) := by
  cases exclusive with
  | true =>
    exact @stringRep_holds_ofAgreesAt .constant _ _ _ _ right
      (Memory.State.mallocFree_agreesAt_of_ne (different (.inl rfl)).symm run.2)
  | false =>
    rcases run with kept | ⟨neg, _, freed⟩
    case inr =>
      exact @stringRep_holds_ofAgreesAt .constant _ _ _ _ right
        (Memory.State.mallocFree_agreesAt_of_ne (different (.inr neg)).symm freed)
    obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, store⟩⟩ := kept
    · exact right
    · exact @CertiLean.Source.Claim.stringRep_holds_store_count .constant _ _ _ _ store _ _ right

/-- The copy can be followed by any in-place write on the fresh string. In particular,
the write can still read an argument that aliases the old target after a nonfinal drop. -/
theorem copy (laws : StringWriteLaws fresh good)
    (relation : AllocationStateRelation ids reserved world s memory)
    (held : WithCounts 0 good world s memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (found : s.heap a = some o)
    (payload : o.payload = .string (text.utf8ByteSize + 1) old text.length
      (CertiLean.Runtime.stringRuntimeBytes text))
    (give : ReleaseString a o s exclusive middle)
    {op : StringCopyRule} {words : List Value}
    (grow : exclusive = true → old < op.minimum (text.utf8ByteSize + 1))
    (fits : 32 + op.capacity exclusive (text.utf8ByteSize + 1) old < UInt64.size)
    (room : out.utf8ByteSize + 1 ≤ op.capacity exclusive (text.utf8ByteSize + 1) old)
    {write : List Value → Memory.State → Value → Memory.State → Prop}
    (run : ∀ {afterDrop copied : Memory.State},
      RunsBeside (GiveUpString exclusive (world.embedding a)) memory afterDrop →
      ObjectAllocationMemory afterDrop copied →
      StringBlock copied memory.nextBlock text (op.capacity exclusive (text.utf8ByteSize + 1) old) →
      ∃ finalMemory, write (.pointer memory.nextBlock Offset.zero :: words) copied
          (.pointer memory.nextBlock Offset.zero) finalMemory ∧
        InPlaceWrite memory.nextBlock copied finalMemory ∧
        StringBlock finalMemory memory.nextBlock out (op.capacity exclusive (text.utf8ByteSize + 1) old)) :
    ∃ finalMemory,
      Contract.StringAfterCopy op write (.pointer (world.embedding a) Offset.zero :: words)
        memory (.pointer memory.nextBlock Offset.zero) finalMemory ∧
      StepsTo (WithCounts 0 good) ids reserved world memory world.extend
        (middle.allocate (stringObject out (op.capacity exclusive (text.utf8ByteSize + 1) old))).1
        finalMemory ∧
      world.extend.ValueRelation (.heap middle.next) (.pointer memory.nextBlock Offset.zero) := by
  have one := give.one
  have left := laws.reads held.2 (text := text) ⟨a, o, _, _, _, rfl, found, payload⟩
  obtain ⟨cap, read, enough⟩ : ∃ cap : UInt64,
      memory.load .int64 (world.embedding a) 16 = some (.long cap) ∧
      text.utf8ByteSize + 1 ≤ cap.toNat := by
    obtain ⟨_, eq, _, _, _, cap, _⟩ := id left
    cases eq
    exact cap
  have same (h : exclusive = true) : cap.toNat = old := by
    have block := laws.exclusive held (relation.heapAddressBelow found) found payload (one.mpr h)
    cases read.symm.trans block.cap
    exact UInt64.toNat_ofNat_of_lt' (by have := block.fits; omega)
  have eq : op.capacity exclusive (text.utf8ByteSize + 1) cap.toNat =
      op.capacity exclusive (text.utf8ByteSize + 1) old := by
    by_cases h : exclusive = true
    · rw [same h]
    · rw [Bool.eq_false_iff.mpr h]
      cases op with
      | push | append => rfl
      | asciiSet =>
        cases read.symm.trans (laws.capacity held.2 found payload)
        change (UInt64.ofNat old).toNat = old
        change 32 + old < UInt64.size at fits
        exact UInt64.toNat_ofNat_of_lt' (by omega)
  have space := Nat.le_trans (op.size_le _) (op.room exclusive enough)
  rw [eq] at space
  obtain ⟨afterDrop, step, beside⟩ := laws.giveUp relation held found payload give
  obtain ⟨copied, copiedRule, made, frontier, allocated, storage, agrees⟩ :=
    StringCopies.exists_beside (relation.heapBlockValid found) left
      ((held.1.countAt_one_iff found).trans one) space fits beside
  have block := StringBlock.of_storage storage space fits
  obtain ⟨finalMemory, call, written, result⟩ := run beside made
    (block.kept (.of_agreesAt agrees) (stringRep_holds_ofAgreesAt block.rep agrees))
  have newBlock := frontier.symm ▸ result
  have transition := (show InPlaceWrite afterDrop.nextBlock copied finalMemory by
    rw [frontier]; exact written).afterAllocation made
  obtain ⟨next, related⟩ := laws.allocate step.relation step.tied
    (fun b h => beside.validBlock_iff.mpr (valid b h)) transition room newBlock
  rw [frontier] at related
  refine ⟨finalMemory, ⟨_, _, text, cap, exclusive, copied, rfl, read, fun h => ?_, ?_, call⟩,
    step.trans next, related⟩
  · rw [same h]; exact grow h
  · rw [eq]; exact copiedRule

/-- Append refines both Lean entry points. The nonexclusive case allows the two addresses
to coincide, including for an uncounted target in read-only memory. -/
theorem append (laws : StringWriteLaws fresh good) {args : List CertiLean.Runtime.Value}
    {r : CertiLean.Runtime.Value} (step : StringWriteOp.Step .append args s later r) :
    RuleRefines (WithCounts 0 good) ids Contract.StringAppend args s later r := by
  intro reserved world memory words relation held valid related
  obtain ⟨a, o, text, old, _, rfl, found, payload, _, _, b, suffix, rfl, second, distinct, write⟩ := step
  cases related with
  | cons head tail =>
  cases tail with
  | cons other tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp other
  have right := laws.reads held.2 second
  obtain ⟨_, _, _, _, _, eq, lookup, _⟩ := second
  cases eq
  have ne (one : o.header.references = .singleThreaded 1) :
      world.embedding a ≠ world.embedding b :=
    relation.block_ne lookup (distinct (by rw [one]; exact .singleThreaded)) found
  have neg (minus : DecRef.CountAt memory (world.embedding a) Offset.zero (-1)) :
      world.embedding a ≠ world.embedding b := by
    obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := held.1 _ _ found
    cases count.unique minus
    rcases encodes.decRef with ⟨_, last⟩ | ⟨_, _, dropped, _⟩
    · exact relation.block_ne lookup (distinct last) found
    · rw [CertiLean.Runtime.RcModel.decRef_neg_one] at dropped
      contradiction
  cases write with
  | inPlace one _ room =>
    obtain ⟨finalMemory, call, kept, result⟩ :=
      (laws.exclusive held (relation.heapAddressBelow found) found payload one).append right (ne one) room
    exact ⟨_, world, finalMemory, .inl call,
      .replaceInPlace laws.replacement.keepsWrite relation held found one.symm
        (fun _ _ _ => nofun) (stringObject_valid room) kept (laws.new result), head⟩
  | @copy _ _ exclusive middle grow give fits room =>
    have different : exclusive = true ∨ DecRef.CountAt memory (world.embedding a) Offset.zero (-1) →
        world.embedding a ≠ world.embedding b := Or.rec (fun h => ne (give.one.mpr h)) neg
    have inside := relation.heapBlockValid lookup
    obtain ⟨finalMemory, call, steps, result⟩ := laws.copy relation held valid found payload give
      (words := [.pointer (world.embedding b) Offset.zero])
      (write := Contract.StringAppendAt stringObjectRep) grow fits room
      (fun beside made block => block.append
        (@stringRep_holds_ofAgreesAt .constant _ _ _ _ (suffix_kept right different beside.runs)
          (made.preservesExistingBlocks.agrees _ (beside.validBlock_iff.mpr inside)))
        (by intro same; rw [← same] at inside; simp [Memory.State.validBlock] at inside) room)
    exact ⟨_, _, finalMemory, .inr ⟨_, _, suffix, rfl,
      Or.rec (fun one => ne ((held.1.countAt_one_iff found).mp one)) neg, right, call⟩, steps, result⟩

end StringWriteLaws
end CertiLean.CompCert.V318.Concrete.Runtime
