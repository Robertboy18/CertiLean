/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closure
public import CertiLean.Runtime.Concrete.Closure
public import CertiLean.Runtime.Concrete.Ctor
public import CertiLean.Runtime.Concrete.Value
public import CertiLean.Runtime.RefCount.Encoding

/-!
# Closure blocks and their initialization

The relation between a source closure object (`Payload.closure function arity fixedArgs`,
`Runtime/Object.lean`) and its CompCert block, in one block-embedding world, and its
establishment by the emitted sequence `lean_alloc_closure` followed by one `lean_closure_set` per
fixed argument (`Direct.emitPartialApplication`). The constructor relations
(`EmbeddedConstructorBlockRelation`, `EmbeddedConstructorHeapRelation`) constrain constructor
payloads only; this relation is the one for closure payloads next to them.

* `ClosureStorage`: where a closure block lives, on the heap or in the read-only memory of a closed
  term;
* `ClosureBlockRelation`: reference count, header word, `m_fun`, `m_arity`, `m_num_fixed`, each
  fixed argument and the storage of the block; `ClosureBlockRelation.freeable`, `.sizeWord`: the
  block of a counted closure has the `malloc` size word at byte `-8` and freeable bytes
  `[-8, size)`;
* `EmbeddedClosureHeapRelation`: every source closure object is related to the block its address
  maps to;
* `ClosureBlockRelation.move`: transport along a world extension and a memory that agrees at the
  block; `ClosureBlockRelation.ofAgreesAt`, `ClosureBlockRelation.transport` are its cases for one
  world and for a memory that preserves existing blocks;
* `closureSetMemory`: the stores of a run of `lean_closure_set`;
* `closureSetMemory_nextBlock`, `_validAccess`, `_rangePermission`, `_load_below`,
  `_load_argument`, `_preservesExistingBlocks`, `exists_closureSetMemory`: their effect;
* `closureBlockRelation_of_initialization`: after the allocation and the stores of all fixed
  arguments, the fresh block represents `HeapObject.initialClosure function arity fixedArgs`;
* `EmbeddedClosureHeapRelation.transport`, `EmbeddedClosureHeapRelation.allocate`: the heap
  relation along world extensions, and after the allocation of a closure at the source frontier;
* `EmbeddedClosureHeapRelation.ofAgreesAt`: the heap relation along memories that agree at the
  blocks of the heap objects;
* `Memory.State.AgreesAt.store`, `closureSetMemory_agreesAt`: agreement at the closure block
  survives the same stores into it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Where the block of a closure with `fixedCount` fixed arguments and the count `references` lives.
It has the size of a constructor with `fixedCount + 2` object fields
(`constructorBlockBytes_closure`), so it is the storage of one (`ConstructorStorage`): a heap block
of `closureAllocationBytes fixedCount` bytes, freeable and with its `malloc` size word, or the block
of an uncounted closure with readable bytes and a read-only `m_rc`, as the initial memory gives the
`static const lean_closure_object` of a closed term. -/
abbrev ClosureStorage (references : CertiLean.Runtime.RefCount) (fixedCount : Nat)
    (memory : Memory.State) (block : Block) : Prop :=
  ConstructorStorage references (fixedCount + 2) 0 0 memory block

/-- A closure with `fixedCount` fixed arguments has as many bytes as a constructor with
`fixedCount + 2` object fields: `24 + 8 * fixedCount`. -/
theorem constructorBlockBytes_closure (fixedCount : Nat) :
    constructorBlockBytes (fixedCount + 2) 0 0 = closureAllocationBytes fixedCount := by
  unfold constructorBlockBytes alignObjectSize constructorAllocationBytes constructorScalarBytes
    closureAllocationBytes closureArgumentOffset
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

/--
The block `block` of `memory` represents a source closure with header `header`, code `function`
of arity `arity` and fixed arguments `fixedArgs`, when Lean functions have the code pointers
`code`:

* `rcRead`: the `int` `m_rc` at byte 0 is a count that encodes `header.references`;
* `headerWordRead`: the word at byte 4 has `m_other = header.other` and `m_tag = header.tag`;
* `heapHeaderRead`: this word has `m_cs_sz = 0`, as `lean_alloc_closure` writes it, when `m_rc` is
  writable (Lean 4.37 gives a static closure its size in `m_cs_sz`);
* `functionRead`, `arityRead`, `fixedCountRead`: `m_fun` is `code function`, `m_arity` and
  `m_num_fixed` are `arity` and the number of fixed arguments, truncated to 16 bits;
* `fixedArgumentRead`: `m_objs[i]` represents the fixed argument `i`;
* `storage`: where the block lives (`ClosureStorage`): a heap block, or a read-only block of an
  uncounted closure.
-/
structure ClosureBlockRelation
    {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (code : Name → Value)
    (header : CertiLean.Runtime.Header) (function : Name) (arity : Nat)
    (fixedArgs : List SourceValue) (memory : Memory.State) (block : Block) : Prop where
  validBlock : memory.validBlock block
  rcRead :
    ∃ rc : Int32,
      memory.load .int32 block 0 = some (.int rc.toUInt32) ∧ header.references.Encodes rc
  headerWordRead :
    ∃ carrier, memory.load .int32 block 4 =
      some (.int (setHeaderTagOther carrier header.tag header.other))
  heapHeaderRead :
    memory.validAccess .int32 block 0 .writable = true →
      memory.load .int32 block 4 =
        some (.int (setHeaderTagOther (sizeFieldCarrier 0) header.tag header.other))
  functionRead : memory.load .int64 block 8 = some (code function)
  arityRead : memory.load .int16Unsigned block 16 = some (halfwordValue arity)
  fixedCountRead :
    memory.load .int16Unsigned block 18 = some (halfwordValue fixedArgs.length)
  fixedArgumentRead :
    ∀ index sourceValue, fixedArgs[index]? = some sourceValue →
      ∃ targetValue,
        EmbeddedValueRelation embedding sourceValue targetValue ∧
          memory.load .int64 block (closureArgumentOffset index) = some targetValue
  storage : ClosureStorage header.references fixedArgs.length memory block

/--
Every source closure object of `sourceHeap` is related by `ClosureBlockRelation` to the block its
address maps to.
-/
def EmbeddedClosureHeapRelation
    {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (code : Name → Value)
    (sourceHeap : CertiLean.Runtime.Heap) (memory : Memory.State) : Prop :=
  ∀ address object function arity fixedArgs,
    sourceHeap address = some object →
      object.payload = .closure function arity fixedArgs →
      ClosureBlockRelation embedding code object.header function arity fixedArgs memory
        (embedding address)

namespace ClosureBlockRelation

/-- The block of a counted closure has freeable current permission from byte `-8` to the end of the
`closureAllocationBytes` bytes that `lean_alloc_closure` allocates. -/
theorem freeable
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (counted : header.references ≠ .uncounted) :
    memory.rangePermission .current block (-8) (closureAllocationBytes fixedArgs.length)
      .freeable = true :=
  constructorBlockBytes_closure _ ▸ relation.storage.freeable_of_ne_uncounted counted

/-- The word at byte `-8` of the block of a counted closure is the size `closureAllocationBytes`
that `malloc` stored. -/
theorem sizeWord
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (counted : header.references ≠ .uncounted) :
    memory.load .int64 block (-8) =
      some (.long (Offset.ofInt (closureAllocationBytes fixedArgs.length))) := by
  cases relation.storage with
  | heap _ sizeWord => exact constructorBlockBytes_closure _ ▸ sizeWord
  | persistent uncounted _ _ => exact absurd uncounted counted

/-- A closure block stays related through a world extension and a memory in which it is valid and
that agrees at it. -/
theorem move
    {earlier : BlockEmbedding sourceNext earlierTargetNext}
    {later : BlockEmbedding laterSourceNext laterTargetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {earlierMemory laterMemory : Memory.State} {block : Block}
    (relation :
      ClosureBlockRelation earlier code header function arity fixedArgs earlierMemory block)
    (extension : earlier.Extends later) (valid : laterMemory.validBlock block)
    (agreement : earlierMemory.AgreesAt laterMemory block) :
    ClosureBlockRelation later code header function arity fixedArgs laterMemory block where
  validBlock := valid
  rcRead := by
    obtain ⟨rc, read, encodes⟩ := relation.rcRead
    exact ⟨rc, (agreement.load .int32 0).symm.trans read, encodes⟩
  headerWordRead :=
    relation.headerWordRead.imp fun _ read => (agreement.load .int32 4).symm.trans read
  heapHeaderRead := fun writable =>
    (agreement.load .int32 4).symm.trans
      (relation.heapHeaderRead ((agreement.validAccess .int32 0 .writable).trans writable))
  functionRead := (agreement.load .int64 8).symm.trans relation.functionRead
  arityRead := (agreement.load .int16Unsigned 16).symm.trans relation.arityRead
  fixedCountRead := (agreement.load .int16Unsigned 18).symm.trans relation.fixedCountRead
  fixedArgumentRead := by
    intro index sourceValue field
    obtain ⟨targetValue, represented, read⟩ :=
      relation.fixedArgumentRead index sourceValue field
    exact ⟨targetValue, represented.transport extension,
      (agreement.load .int64 (closureArgumentOffset index)).symm.trans read⟩
  storage := relation.storage.ofAgreesAt agreement

/-- A closure block is related in every memory that agrees at it and has the same frontier. -/
theorem ofAgreesAt
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {earlierMemory laterMemory : Memory.State} {block : Block}
    (relation :
      ClosureBlockRelation embedding code header function arity fixedArgs earlierMemory block)
    (frontier : laterMemory.nextBlock = earlierMemory.nextBlock)
    (agreement : earlierMemory.AgreesAt laterMemory block) :
    ClosureBlockRelation embedding code header function arity fixedArgs laterMemory block :=
  relation.move (.refl _) (by
    change block.toNat < laterMemory.nextBlock.toNat
    rw [frontier]
    exact relation.validBlock) agreement

/--
A closure block stays related through a world extension and a memory transition that preserves
every existing block.
-/
theorem transport
    {earlier : BlockEmbedding sourceNext earlierTargetNext}
    {later : BlockEmbedding laterSourceNext laterTargetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {earlierMemory laterMemory : Memory.State} {block : Block}
    (relation :
      ClosureBlockRelation earlier code header function arity fixedArgs earlierMemory block)
    (extension : earlier.Extends later)
    (preservation : earlierMemory.PreservesExistingBlocks laterMemory) :
    ClosureBlockRelation later code header function arity fixedArgs laterMemory block :=
  relation.move extension (preservation.validBlock relation.validBlock)
    (preservation.agrees block relation.validBlock)

end ClosureBlockRelation

/--
The memory after `lean_closure_set(block, index + i, values[i])` for `i = 0, 1, …` in order:
the store of each value in `m_objs[index + i]`.
-/
def closureSetMemory (block : Block) : Nat → List Value → Memory.State → Option Memory.State
  | _, [], memory => some memory
  | index, value :: values, memory =>
      (memory.store .int64 block (closureArgumentOffset index) value).bind
        (closureSetMemory block (index + 1) values)

/-- The first store of a nonempty `closureSetMemory` run and the rest of the run. -/
theorem closureSetMemory_cons {block : Block} {index : Nat} {value : Value}
    {values : List Value} {memory finalMemory : Memory.State}
    (set : closureSetMemory block index (value :: values) memory = some finalMemory) :
    ∃ stored,
      memory.store .int64 block (closureArgumentOffset index) value = some stored ∧
        closureSetMemory block (index + 1) values stored = some finalMemory := by
  simpa only [closureSetMemory, Option.bind_eq_some_iff] using set

/-- A `closureSetMemory` run creates no block. -/
theorem closureSetMemory_nextBlock {block : Block} {index : Nat} {values : List Value}
    {memory finalMemory : Memory.State}
    (set : closureSetMemory block index values memory = some finalMemory) :
    finalMemory.nextBlock = memory.nextBlock := by
  induction values generalizing index memory with
  | nil => simp only [closureSetMemory, Option.some.injEq] at set; rw [set]
  | cons value values ih =>
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      rw [ih rest, Memory.State.nextBlock_store store]

/-- A `closureSetMemory` run keeps every access permission. -/
theorem closureSetMemory_validAccess {block : Block} {index : Nat} {values : List Value}
    {memory finalMemory : Memory.State}
    (set : closureSetMemory block index values memory = some finalMemory)
    (chunk : Clight.MemoryChunk) (trackedBlock : Block) (offset : Int)
    (permission : Memory.Permission) :
    finalMemory.validAccess chunk trackedBlock offset permission =
      memory.validAccess chunk trackedBlock offset permission := by
  induction values generalizing index memory with
  | nil => simp only [closureSetMemory, Option.some.injEq] at set; rw [set]
  | cons value values ih =>
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      rw [ih rest, Memory.State.validAccess_store store]

/-- A `closureSetMemory` run keeps every range permission. -/
theorem closureSetMemory_rangePermission {block : Block} {index : Nat} {values : List Value}
    {memory finalMemory : Memory.State}
    (set : closureSetMemory block index values memory = some finalMemory)
    (kind : Memory.PermissionKind) (trackedBlock : Block) (low high : Int)
    (permission : Memory.Permission) :
    finalMemory.rangePermission kind trackedBlock low high permission =
      memory.rangePermission kind trackedBlock low high permission := by
  induction values generalizing index memory with
  | nil => simp only [closureSetMemory, Option.some.injEq] at set; rw [set]
  | cons value values ih =>
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      rw [ih rest, Memory.State.rangePermission_store store]

/-- A `closureSetMemory` run from slot `index` keeps every load below `m_objs[index]`. -/
theorem closureSetMemory_load_below {block : Block} {index : Nat} {values : List Value}
    {memory finalMemory : Memory.State}
    (set : closureSetMemory block index values memory = some finalMemory)
    (chunk : Clight.MemoryChunk) (offset : Int)
    (below : offset + Int.ofNat (Memory.chunkSize chunk) ≤ closureArgumentOffset index) :
    finalMemory.load chunk block offset = memory.load chunk block offset := by
  induction values generalizing index memory with
  | nil => simp only [closureSetMemory, Option.some.injEq] at set; rw [set]
  | cons value values ih =>
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      rw [ih rest (by simp [closureArgumentOffset] at below ⊢ <;> omega),
        Memory.State.load_store_other_same_block store (Or.inr below)]

/-- After a `closureSetMemory` run, `m_objs[index + i]` holds the stored `values[i]`. -/
theorem closureSetMemory_load_argument {block : Block} {index : Nat} {values : List Value}
    {memory finalMemory : Memory.State}
    (set : closureSetMemory block index values memory = some finalMemory)
    {position : Nat} {value : Value} (lookup : values[position]? = some value) :
    finalMemory.load .int64 block (closureArgumentOffset (index + position)) =
      some (Memory.decode .int64 (Memory.encode .int64 value)) := by
  induction values generalizing index memory position with
  | nil => simp at lookup
  | cons head values ih =>
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      cases position with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
          subst lookup
          rw [closureSetMemory_load_below rest .int64 _
              (by simp [closureArgumentOffset, Memory.chunkSize]; omega),
            Nat.add_zero, Memory.State.load_store_same store]
      | succ position =>
          simp only [List.getElem?_cons_succ] at lookup
          rw [show index + (position + 1) = index + 1 + position by omega]
          exact ih rest lookup

/-- A `closureSetMemory` run into a block that is fresh for `earlier` preserves its blocks. -/
theorem closureSetMemory_preservesExistingBlocks {block : Block} {index : Nat}
    {values : List Value} {earlier memory finalMemory : Memory.State}
    (set : closureSetMemory block index values memory = some finalMemory)
    (preservation : earlier.PreservesExistingBlocks memory)
    (fresh : ¬ earlier.validBlock block) :
    earlier.PreservesExistingBlocks finalMemory := by
  induction values generalizing index memory with
  | nil =>
      simp only [closureSetMemory, Option.some.injEq] at set
      rw [← set]
      exact preservation
  | cons value values ih =>
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      exact ih rest (preservation.store fresh store)

/-- A `closureSetMemory` run succeeds when each of its slots is writable. -/
theorem exists_closureSetMemory (block : Block) (index : Nat) (values : List Value)
    (memory : Memory.State)
    (writable :
      ∀ position, position < values.length →
        memory.validAccess .int64 block (closureArgumentOffset (index + position))
          .writable = true) :
    ∃ finalMemory, closureSetMemory block index values memory = some finalMemory := by
  induction values generalizing index memory with
  | nil => exact ⟨memory, rfl⟩
  | cons value values ih =>
      obtain ⟨stored, store⟩ :=
        memory.store_exists_of_validAccess .int64 block (closureArgumentOffset index) value
          (by simpa using writable 0 (by simp))
      obtain ⟨finalMemory, rest⟩ :=
        ih (index + 1) stored fun position fits => by
          rw [Memory.State.validAccess_store store,
            show index + 1 + position = index + (position + 1) by omega]
          exact writable (position + 1) (by simp; omega)
      refine ⟨finalMemory, ?_⟩
      simp only [closureSetMemory, store, Option.bind_some, rest]

/-- The target of an object value is canonical for `void *`. -/
theorem EmbeddedValueRelation.canonical_of_isObject
    {embedding : BlockEmbedding sourceNext targetNext} {source : SourceValue}
    {target : Value} (relation : EmbeddedValueRelation embedding source target)
    (object : source.IsObject) :
    Scalar.CanonicalFor (.pointer .void Clight.noAttr) target := by
  rcases relation with ⟨representation, -⟩
  cases representation <;>
    simp_all [CertiLean.Runtime.Value.IsObject, Scalar.CanonicalFor]

/-- A fresh closure block is freeable on the bytes `[-8, closureAllocationBytes)` that `malloc`
allocated. -/
theorem closureAllocationMemory_freeable
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.rangePermission .current memory.nextBlock (-8) (closureAllocationBytes numFixed)
      .freeable = true := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.rangePermission_store fixedStore,
    Memory.State.rangePermission_store arityStore,
    Memory.State.rangePermission_store pointedStore,
    Memory.State.rangePermission_store headedStore,
    Memory.State.rangePermission_store countedStore,
    Memory.State.rangePermission_store mallocEquation]
  exact memory.allocate_rangePermission (-8) _ .freeable

/--
After `lean_alloc_closure(code function, arity, n)` and the stores of the `n` targets of the
fixed arguments `fixedArgs` in `m_objs[0..n)`, the fresh block represents the source closure
`HeapObject.initialClosure function arity fixedArgs` (`Runtime/Closure.lean`) in every world that
relates each fixed argument to the target stored for it.
-/
theorem closureBlockRelation_of_initialization
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {memory allocatedMemory finalMemory : Memory.State}
    {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code function = .pointer functionBlock functionOffset)
    (allocated :
      closureAllocationMemory memory (code function) arity fixedArgs.length =
        some allocatedMemory)
    (set : closureSetMemory memory.nextBlock 0 targets allocatedMemory = some finalMemory)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue →
          EmbeddedValueRelation embedding sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ClosureBlockRelation embedding code
      (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header function
      arity fixedArgs finalMemory memory.nextBlock where
  validBlock := by
    have valid := closureAllocationMemory_validBlock allocated
    unfold Memory.State.validBlock at valid ⊢
    rw [closureSetMemory_nextBlock set]
    exact valid
  rcRead := by
    refine ⟨1, ?_, show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from
      ⟨by decide, by decide⟩⟩
    rw [closureSetMemory_load_below set .int32 0
        (by simp [closureArgumentOffset, Memory.chunkSize]),
      closureAllocationMemory_referenceCountRead allocated]
    rfl
  headerWordRead := by
    refine ⟨sizeFieldCarrier 0, ?_⟩
    rw [closureSetMemory_load_below set .int32 4
        (by simp [closureArgumentOffset, Memory.chunkSize]),
      closureAllocationMemory_headerRead allocated]
    rfl
  heapHeaderRead := fun _ => by
    rw [closureSetMemory_load_below set .int32 4
        (by simp [closureArgumentOffset, Memory.chunkSize]),
      closureAllocationMemory_headerRead allocated]
    rfl
  functionRead := by
    rw [closureSetMemory_load_below set .int64 8
        (by simp [closureArgumentOffset, Memory.chunkSize]), codePointer]
    rw [codePointer] at allocated
    exact closureAllocationMemory_functionRead allocated
  arityRead := by
    rw [closureSetMemory_load_below set .int16Unsigned 16
        (by simp [closureArgumentOffset, Memory.chunkSize])]
    exact closureAllocationMemory_arityRead allocated
  fixedCountRead := by
    rw [closureSetMemory_load_below set .int16Unsigned 18
        (by simp [closureArgumentOffset, Memory.chunkSize])]
    exact closureAllocationMemory_fixedCountRead allocated
  fixedArgumentRead := by
    intro index sourceValue field
    have fits : index < fixedArgs.length := (List.getElem?_eq_some_iff.mp field).1
    have targetsFit : index < targets.length := lengths ▸ fits
    have relatedAt :
        EmbeddedValueRelation embedding sourceValue (targets[index]'targetsFit) :=
      related index sourceValue _ field (List.getElem?_eq_getElem targetsFit)
    refine ⟨targets[index]'targetsFit, relatedAt, ?_⟩
    have read :=
      closureSetMemory_load_argument set (position := index)
        (List.getElem?_eq_getElem targetsFit)
    rw [Nat.zero_add] at read
    rw [read, Memory.decode_encode_of_canonical
      (type := .pointer .void Clight.noAttr) (chunk := .int64) (by rfl)
      (relatedAt.canonical_of_isObject (objects sourceValue (List.mem_of_getElem? field)))]
  storage := by
    refine .heap ?_ ?_ <;> rw [constructorBlockBytes_closure]
    · rw [closureSetMemory_rangePermission set]
      exact closureAllocationMemory_freeable allocated
    · rw [closureSetMemory_load_below set .int64 (-8)
        (by simp [closureArgumentOffset, Memory.chunkSize])]
      exact closureAllocationMemory_sizeWordRead allocated

namespace EmbeddedClosureHeapRelation

/--
The closure heap relation survives a world extension and a memory transition that preserves every
existing block, for a heap whose objects lie below the earlier source frontier.
-/
theorem transport
    {earlier : BlockEmbedding sourceNext earlierTargetNext}
    {later : BlockEmbedding laterSourceNext laterTargetNext} {code : Name → Value}
    {sourceHeap : CertiLean.Runtime.Heap} {earlierMemory laterMemory : Memory.State}
    (relation : EmbeddedClosureHeapRelation earlier code sourceHeap earlierMemory)
    (heapBelow :
      ∀ address object, sourceHeap address = some object → address < sourceNext)
    (extension : earlier.Extends later)
    (preservation : earlierMemory.PreservesExistingBlocks laterMemory) :
    EmbeddedClosureHeapRelation later code sourceHeap laterMemory := by
  intro address object function arity fixedArgs lookup payload
  have represented :=
    (relation address object function arity fixedArgs lookup payload).transport extension
      preservation
  rw [extension.toBlock_eq (heapBelow address object lookup)]
  exact represented

/--
Allocating the closure `HeapObject.initialClosure function arity fixedArgs` at the source
frontier, represented by the fresh block `memory.nextBlock` of a memory transition that preserves
every existing block, extends the closure heap relation to the extended world `allocation.extend`.
-/
theorem allocate
    {allocation : BlockAllocation} {code : Name → Value} {state : CertiLean.Runtime.State}
    {memory finalMemory : Memory.State} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue}
    (relation : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (heapBelow :
      ∀ address object, state.heap address = some object → address < allocation.sourceNext)
    (sourceFrontier : allocation.sourceNext = state.next)
    (targetFrontier : allocation.targetNext = memory.nextBlock)
    (preservation : memory.PreservesExistingBlocks finalMemory)
    (fresh :
      ClosureBlockRelation allocation.embedding code
        (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header
        function arity fixedArgs finalMemory memory.nextBlock) :
    EmbeddedClosureHeapRelation allocation.extend.embedding code
      (state.allocateClosure function arity fixedArgs).1.heap finalMemory := by
  intro address object function' arity' fixedArgs' lookup payload
  by_cases newAddress : address = state.next
  · subst newAddress
    rw [CertiLean.Runtime.State.allocateClosure_lookup] at lookup
    have object_eq := Option.some.inj lookup
    subst object_eq
    simp only [CertiLean.Runtime.HeapObject.initialClosure,
      CertiLean.Runtime.Payload.closure.injEq] at payload
    obtain ⟨rfl, rfl, rfl⟩ := payload
    have block_eq : allocation.extend.embedding state.next = memory.nextBlock := by
      rw [← sourceFrontier, BlockAllocation.extend_new, targetFrontier]
    rw [block_eq]
    exact fresh.transport allocation.extend_extends
      (Memory.State.PreservesExistingBlocks.refl finalMemory)
  · have oldLookup : state.heap address = some object :=
      (state.allocate_preserves_lookup
        (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs) address
        newAddress).symm.trans lookup
    have represented :=
      (relation address object function' arity' fixedArgs' oldLookup payload).transport
        allocation.extend_extends preservation
    rw [allocation.extend_extends.toBlock_eq (heapBelow address object oldLookup)]
    exact represented

/--
The closure heap relation holds in every memory with the same frontier that agrees with
`earlierMemory` at the block of every source object of the heap.
-/
theorem ofAgreesAt
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {sourceHeap : CertiLean.Runtime.Heap} {earlierMemory laterMemory : Memory.State}
    (relation : EmbeddedClosureHeapRelation embedding code sourceHeap earlierMemory)
    (frontier : laterMemory.nextBlock = earlierMemory.nextBlock)
    (agreement :
      ∀ address object, sourceHeap address = some object →
        earlierMemory.AgreesAt laterMemory (embedding address)) :
    EmbeddedClosureHeapRelation embedding code sourceHeap laterMemory :=
  fun address object function arity fixedArgs lookup payload =>
    (relation address object function arity fixedArgs lookup payload).ofAgreesAt frontier
      (agreement address object lookup)

end EmbeddedClosureHeapRelation

/--
Two memories that agree at `block` still agree at it after the same successful store into it.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.AgreesAt.store
    {left right leftStored rightStored : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (agreement : left.AgreesAt right block)
    (leftStore : left.store chunk block offset value = some leftStored)
    (rightStore : right.store chunk block offset value = some rightStored) :
    leftStored.AgreesAt rightStored block := by
  simp only [Memory.State.store] at leftStore rightStore
  split at leftStore
  · split at rightStore
    · simp only [Option.some.injEq] at leftStore rightStore
      subst leftStore
      subst rightStore
      exact
        { contents := by simp [Memory.updateBlock, agreement.contents]
          currentPermission := agreement.currentPermission
          maximumPermission := agreement.maximumPermission }
    · contradiction
  · contradiction

/--
Two memories that agree at `block` agree at it after the same successful `closureSetMemory` run
into it.
-/
theorem closureSetMemory_agreesAt {block : Block} {index : Nat} {values : List Value}
    {left right leftFinal rightFinal : Memory.State}
    (agreement : left.AgreesAt right block)
    (leftSet : closureSetMemory block index values left = some leftFinal)
    (rightSet : closureSetMemory block index values right = some rightFinal) :
    leftFinal.AgreesAt rightFinal block := by
  induction values generalizing index left right with
  | nil =>
      simp only [closureSetMemory, Option.some.injEq] at leftSet rightSet
      subst leftSet
      subst rightSet
      exact agreement
  | cons value values ih =>
      obtain ⟨leftStored, leftStore, leftRest⟩ := closureSetMemory_cons leftSet
      obtain ⟨rightStored, rightStore, rightRest⟩ := closureSetMemory_cons rightSet
      exact ih (agreement.store leftStore rightStore) leftRest rightRest

end CertiLean.CompCert.V318.Concrete.Runtime
