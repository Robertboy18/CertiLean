/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Share
public import CertiLean.Contract.TaskPart
public import CertiLean.Simulation.Concrete.Data.ReleaseCascade
public import CertiLean.Source.Forall2

/-!
# The children that the loop of `lean_mark_mt` reads

`exists_markFields`: at the block of a counted object of a memory that represents the source heap, the
loop of `lean_mark_mt` finds the words of the children that the source loop visits
(`Payload.sharedChildren?`), in the same order (`MarkFields`). The blocks of the constructors come from
the state relation and those of the closures from `EmbeddedClosureHeapRelation`; the headers of the big
numbers, strings, scalar arrays and plain external objects from `MpzHeaders` and `PayloadHeaders`; the
words of the arrays, thunks and references from `ContainersHeld`. A release reads the same facts.
`TasksHeld` adds the two kinds that no release of the source model frees: finished tasks and promises.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

section Words

variable {allocation : BlockAllocation} {memory : Memory.State} {block : Block}

/-- The words of a list of children, each at its place of the block, as one list. -/
theorem exists_wordsAt {children : List SourceValue} {index : Nat}
    (held : ∀ i child, children[i]? = some child →
      ∃ word, ValueRelation allocation.embedding.toBlock child word ∧
        memory.load .int64 block (Int.ofNat (8 + 8 * (index + i))) = some word) :
    ∃ words, WordsAt memory block index words ∧
      List.Forall₂ (ValueRelation allocation.embedding.toBlock) children words := by
  induction children generalizing index with
  | nil => exact ⟨[], fun i word found => by simp at found, .nil⟩
  | cons child rest ih =>
    obtain ⟨word, related, load⟩ := held 0 child rfl
    obtain ⟨words, places, all⟩ := ih (index := index + 1) fun i next found => by
      have := held (i + 1) next (by simpa using found)
      rwa [show index + (i + 1) = index + 1 + i by omega] at this
    refine ⟨word :: words, fun i found there => ?_, .cons related all⟩
    cases i with
    | zero =>
      obtain rfl : word = found := by simpa using there
      exact load
    | succ i =>
      have := places i found (by simpa using there)
      rwa [show index + 1 + i = index + (i + 1) by omega] at this

/-- A word that holds a child or null gives the entries that the loop adds for it. -/
theorem exists_optionalWord {index : Nat} {value : Option SourceValue}
    (object : ∀ child ∈ value, child.IsObject)
    (held : NullableHeld allocation memory block index value) :
    ∃ words, OptionalWord memory block (Int.ofNat (8 + 8 * index)) words ∧
      List.Forall₂ (ValueRelation allocation.embedding.toBlock) value.toList words := by
  cases value with
  | none => exact ⟨[], ⟨.long 0, held, by simp⟩, .nil⟩
  | some child =>
    obtain ⟨word, related, load⟩ := held
    exact ⟨[word], ⟨word, load, by rw [ite_eq_right (related.representation.ne_null (object child rfl))]⟩,
      .cons related.representation .nil⟩

end Words

/-- The loop reads nothing of the count word, so it finds the same children after a write of it. -/
theorem MarkFields.storeCount {memory marked : Memory.State} {block : Block} {word : Value}
    {fields : List Value} (store : memory.store .int32 block 0 word = some marked)
    (read : MarkFields memory block fields) : MarkFields marked block fields := by
  have loads : ∀ (chunk : Clight.MemoryChunk) (offset : Nat), 4 ≤ offset →
      marked.load chunk block (Int.ofNat offset) = memory.load chunk block (Int.ofNat offset) :=
    fun chunk offset far => Memory.State.load_store_other_same_block store
      (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))
  have fieldAt : ∀ {field : Bitfield} {value : Value},
      Memory.dereference ProjectionHeaderClight.signedIntType memory block Layout.packedHeaderOffset
          field value →
        Memory.dereference ProjectionHeaderClight.signedIntType marked block
          Layout.packedHeaderOffset field value := by
    intro field value found
    unfold Memory.dereference at found ⊢
    rwa [dereferenceLocation_store_int32_zero store (.inr (by decide))]
  have words : ∀ {index : Nat} {list : List Value}, WordsAt memory block index list →
      WordsAt marked block index list :=
    fun held i word found => (loads .int64 _ (by omega)).trans (held i word found)
  have optional : ∀ {offset : Nat} {list : List Value}, 4 ≤ offset →
      OptionalWord memory block (Int.ofNat offset) list →
        OptionalWord marked block (Int.ofNat offset) list :=
    fun far ⟨word, load, same⟩ => ⟨word, (loads .int64 _ far).trans load, same⟩
  cases read with
  | constructor tag fit count small held =>
    exact .constructor (fieldAt tag) fit (fieldAt count) small (words held)
  | leaf none tag plain =>
    exact .leaf none (fieldAt tag) fun external =>
      let ⟨cls, plain, load⟩ := plain external
      ⟨cls, plain, (loads .int64 8 (by decide)).trans load⟩
  | closure tag count small held =>
    exact .closure (fieldAt tag) ((loads .int16Unsigned 18 (by decide)).trans count) small (words held)
  | array tag count length held =>
    exact .array (fieldAt tag) ((loads .int64 8 (by decide)).trans count) length (words held)
  | thunk tag first second =>
    exact .thunk (fieldAt tag) (optional (offset := 16) (by decide) first)
      (optional (offset := 8) (by decide) second)
  | ref tag held => exact .ref (fieldAt tag) (optional (offset := 8) (by decide) held)
  | task tag held finished =>
    exact .task (fieldAt tag) ((loads .int64 8 (by decide)).trans held) finished
  | promise tag held => exact .promise (fieldAt tag) ((loads .int64 8 (by decide)).trans held)

/-- The word that the loop writes encodes the shared count of the object. -/
theorem encodes_markedCount {n : Nat} {rc : Int32}
    (encodes : (CertiLean.Runtime.RefCount.singleThreaded n).Encodes rc) :
    (CertiLean.Runtime.RefCount.singleThreaded n).share.Encodes (markedCount rc) := by
  obtain ⟨positive, count⟩ := encodes
  have negated : (-rc).toInt = -n := by
    rw [Int32.toInt_neg, count]
    have := rc.toInt_lt
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have drop : -rc ≤ CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP ↔ 0x60000000 ≤ n := by
    rw [Int32.le_iff_toInt_le, negated]
    have : CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP.toInt = -0x60000000 := by decide
    omega
  rw [CertiLean.Runtime.RefCount.share, markedCount]
  by_cases below : n < 0x60000000
  · rw [ite_eq_left below, ite_eq_right (by rw [drop]; omega)]
    exact ⟨positive, below, negated⟩
  · rw [ite_eq_right below, ite_eq_left (by rw [drop]; omega)]
    exact (by decide : CertiLean.Runtime.RcModel.isDropStopped
      CertiLean.Runtime.RcModel.LEAN_RC_STICKY = true)

/-- **The loop of `lean_mark_mt` finds the children of an object that the source loop visits.** -/
theorem exists_markFields {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {children : List SourceValue}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (kind : ∀ children, object.payload.synchronousChildren? = some children →
      object.payload.Cascades true true true true true)
    (containers : ContainersHeld allocation source memory)
    (closureHeap : ∃ code,
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : MpzHeaders allocation source memory)
    (scalarHeaders :
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (tasks : TasksHeld allocation source memory)
    (lookup : source.heap address = some object)
    {n : Nat} (single : object.header.references = .singleThreaded n)
    (found : object.payload.sharedChildren? = some children) :
    ∃ words, MarkFields memory (allocation.embedding address) words ∧
      List.Forall₂ (ValueRelation allocation.embedding.toBlock) children words := by
  have below := relation.heapAddressBelow lookup
  have valid := relation.sourceWellFormed.validObjects address object lookup
  have notUncounted : object.header.references ≠ .uncounted := by rw [single]; exact nofun
  have containerHeld := containers address object lookup ⟨n, by rw [single]; rfl⟩
  have taskHeld := tasks address object lookup notUncounted
  cases payload : object.payload with
  | constructor objectFields usizeFields scalarBytes =>
    rw [payload] at found
    cases found
    have constructor :=
      relation.constructors address object children usizeFields scalarBytes lookup payload
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    obtain ⟨_, tagBound, otherEq, fieldsBound, _⟩ := valid
    have fieldsFit : children.length < 256 := fieldsBound
    obtain ⟨words, places, all⟩ := exists_wordsAt (index := 0) (children := children)
      (allocation := allocation) (memory := memory) (block := allocation.embedding address)
      fun i child at_ => by
        rw [Nat.zero_add]
        exact relation.objectFieldLoad lookup payload at_
    have otherRead := constructor.headerRead.otherRead (by omega)
    rw [otherEq] at otherRead
    have length : children.length = words.length := all.length_eq
    rw [length] at otherRead fieldsFit
    exact ⟨words, .constructor constructor.layout.tagRead (by omega) otherRead
      (Nat.lt_trans fieldsFit (by decide)) places, all⟩
  | closure function arity fixedArgs =>
    rw [payload] at found
    cases found
    have fit : children.length < 2 ^ 16 := by
      rcases kind _ (by rw [payload]; rfl) with ⟨_, _, _, same⟩ | ⟨_, _, _, _, same, fit⟩ |
        ⟨_, _, same⟩ | ⟨_, _, ⟨_, _, _, _, _, same⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, _, same, _⟩⟩ |
        ⟨_, same, _⟩ <;> rw [payload] at same <;> cases same
      exact fit
    obtain ⟨code, closures⟩ := closureHeap
    have held := closures address object function arity children lookup payload
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    obtain ⟨_, tag, _⟩ := valid
    obtain ⟨words, places, all⟩ := exists_wordsAt (index := 2) (children := children)
      (allocation := allocation) (memory := memory) (block := allocation.embedding address)
      fun i child at_ =>
        let ⟨word, related, load⟩ := held.fixedArgumentLoad at_
        ⟨word, related.representation, load⟩
    have length : children.length = words.length := all.length_eq
    have count := held.fixedRead fit
    rw [length] at count fit
    exact ⟨words, .closure (held.tagRead tag) count (Nat.lt_of_lt_of_le fit (by decide)) places, all⟩
  | array size capacity elements =>
    rw [payload] at found
    cases found
    obtain ⟨header, sizeRead, held⟩ : ContainerBlock allocation (.array size capacity children) memory
        (allocation.embedding address) := payload ▸ containerHeld
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    obtain ⟨_, _, _, _, length, _⟩ := valid
    have fit : children.length < 2 ^ 64 := by
      rcases kind _ (by rw [payload]; rfl) with ⟨_, _, _, same⟩ | ⟨_, _, _, _, same, _⟩ |
        ⟨_, _, same⟩ | ⟨_, _, ⟨_, _, _, _, _, same⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, _, same, _⟩⟩ |
        ⟨_, same, fit⟩ <;> rw [payload] at same <;> cases same
      exact fit
    obtain ⟨words, places, all⟩ := exists_wordsAt (index := 2) (children := children)
      (allocation := allocation) (memory := memory) (block := allocation.embedding address)
      fun i child at_ =>
        let ⟨word, related, load⟩ := held i child at_
        ⟨word, related.representation, load⟩
    refine ⟨words, .array header.tagRead sizeRead ?_ places, all⟩
    rw [UInt64.toNat_ofNat_of_lt' (show size < 2 ^ 64 by omega), ← length]
    exact all.length_eq.symm
  | scalarArray elementBytes size capacity bytes =>
    rw [payload] at found
    cases found
    have header := scalarHeaders address object .scalarArray lookup
      (.inr (.inl ⟨rfl, _, _, _, _, payload⟩)) (fun _ => notUncounted) below
    exact ⟨[], .leaf (.inl rfl) header.tagRead (by exact nofun), .nil⟩
  | string size capacity utf8Length bytes =>
    rw [payload] at found
    cases found
    have header := scalarHeaders address object .string lookup
      (.inl ⟨rfl, _, _, _, _, payload⟩) (fun _ => notUncounted) below
    exact ⟨[], .leaf (.inr (.inl rfl)) header.tagRead (by exact nofun), .nil⟩
  | mpz value =>
    rw [payload] at found
    cases found
    exact ⟨[], .leaf (.inr (.inr (.inl rfl)))
      (headers address object value lookup payload below).tagRead (by exact nofun), .nil⟩
  | external cls data =>
    rw [payload] at found
    by_cases plain : CertiLean.Runtime.PlainClass cls
    · obtain rfl : [] = children := by
        simpa [CertiLean.Runtime.Payload.sharedChildren?,
          CertiLean.Runtime.Payload.synchronousChildren?, plain] using found
      have header := scalarHeaders address object .external lookup
        (.inr (.inr ⟨rfl, _, _, payload, plain⟩)) (fun _ => notUncounted) below
      exact ⟨[], .leaf (.inr (.inr (.inr rfl))) header.tagRead fun _ => header.sized, .nil⟩
    · simp [CertiLean.Runtime.Payload.sharedChildren?,
        CertiLean.Runtime.Payload.synchronousChildren?, plain] at found
  | thunk value function =>
    rw [payload] at found
    cases found
    obtain ⟨header, valueHeld, functionHeld⟩ : ContainerBlock allocation (.thunk value function) memory
        (allocation.embedding address) := payload ▸ containerHeld
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    obtain ⟨_, _, _, valueObject, functionObject⟩ := valid
    obtain ⟨first, firstWord, firstAll⟩ := exists_optionalWord (index := 1)
      (fun child found => by cases found; exact functionObject) functionHeld
    obtain ⟨second, secondWord, secondAll⟩ := exists_optionalWord (index := 0)
      (fun child found => by cases found; exact valueObject) valueHeld
    exact ⟨first ++ second, .thunk header.tagRead firstWord secondWord, firstAll.append secondAll⟩
  | ref value =>
    rw [payload] at found
    cases found
    obtain ⟨header, valueHeld⟩ : ContainerBlock allocation (.ref value) memory
        (allocation.embedding address) := payload ▸ containerHeld
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    obtain ⟨_, _, _, valueObject⟩ := valid
    obtain ⟨words, word, all⟩ := exists_optionalWord (index := 0)
      (fun child found => by cases found; exact valueObject) valueHeld
    exact ⟨words, .ref header.tagRead word, all⟩
  | promise task =>
    rw [payload] at found
    cases found
    obtain ⟨header, word, related, load⟩ : TaskBlock allocation (.promise task) memory
        (allocation.embedding address) := payload ▸ taskHeld
    exact ⟨[word], .promise header.tagRead load, .cons related.representation .nil⟩
  | task state =>
    rw [payload] at found
    cases state with
    | finished value =>
      cases found
      obtain ⟨header, ⟨word, related, load⟩, -⟩ : TaskBlock allocation (.task (.finished value)) memory
          (allocation.embedding address) := payload ▸ taskHeld
      rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
      obtain ⟨_, _, _, valueObject⟩ := valid
      exact ⟨[word], .task header.tagRead load
          (related.representation.ne_null valueObject),
        .cons related.representation .nil⟩
    | _ => cases found
  | structArray => rw [payload] at found; cases found
  | reserved => rw [payload] at found; cases found

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
