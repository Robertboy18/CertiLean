/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.Answer
public import CertiLean.Contract.PrintBuffer
public import CertiLean.Contract.SpecialBlock
public import CertiLean.Simulation.Concrete.Heap.PayloadHeaderKeeps
public import CertiLean.Simulation.Concrete.HeapImage

/-! # What the contract of a foreign call asks of a runtime

The contract of `Contract.Answer` leaves the memory after a call open. This module proves what it asks,
and gives one order of the allocations as an instance. The results are about a ghost with the frame law
(`MpzGhost.Framed`). The ghost of a claim of the counted route has it (`MpzGhost.withMalloc_framed`,
`MpzGhost.Framed.headed`).

* `includesOf_foreign_iff`: **the premise of a claim about foreign calls, in terms of the runtime alone.**
  A runtime meets the contracts exactly when, for each answer of `gives` and from each memory where the model has a
  call with the inputs and this answer (`Called`), it has some call that returns the answer (`CanGive`).
* `Builds`: the canonical order. Children come before their parent, from left to right, each object at the
  next block. `canonicalEntry` is the contract with exactly this memory. Both have a parameter `pick`, the C++
  object of a handle that is made in a given memory.
* `exists_builds`: from every memory with room for big numbers, the canonical order builds each answer that
  fits, and the memory after it is one that `Returned` allows.
* `includesOf_of_canonical`: a runtime with the canonical calls meets the contract, at every `gives`. So the
  general contract asks no more than the canonical one.
* `Returned.nodeFirst`: a function may as well allocate a constructor before its children, with other work in
  between. `lean_io_metadata` does so, and the tests have a runtime with this order as an instance.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall ForeignParam IntSmall ScalarKind Shape
  intPayload)
open CertiLean.Source.Claim (stringRep stringRep_iff stringRepAt_transfer)
open CertiLean.EmitC

variable {ghost : MpzGhost} {args : List Value}

section Blocks

variable {m mid out : Memory.State} {b : Block}

/-! ## A block that stays keeps its object -/

theorem CountWord.agrees {rc : Int32} (held : CountWord m b rc) (same : m.AgreesAt out b) :
    CountWord out b rc where
  count := by
    unfold DecRef.CountAt
    rw [← same.load]
    exact held.count
  writable := by
    rw [← same.validAccess]
    exact held.writable

theorem NumberBlock.agrees {i : Int} (framed : ghost.Framed) (held : NumberBlock ghost m b i)
    (same : m.AgreesAt out b) : NumberBlock ghost out b i :=
  ⟨held.count.agrees same, (framed.agrees same).trans held.number⟩

theorem TextBlock.agrees {s : String} (held : TextBlock m b s) (same : m.AgreesAt out b) :
    TextBlock out b s where
  count := held.count.agrees same
  text := stringRep_iff.mpr (stringRepAt_transfer (fun _ _ _ => (same.load _ _).symm)
    (same.loadBytes _ _).symm (stringRep_iff.mp held.text))
  area := ⟨held.area.fits, (same.load _ _).symm.trans held.area.header,
    (same.load _ _).symm.trans held.area.capacity,
    (same.rangePermission _ _ _ _).symm.trans held.area.writable⟩
  header := (SpecialHeader.iff_of_agreesAt same).mpr held.header

/-- What `lean_mk_string_unchecked` makes is a new string. -/
theorem TextBlock.of_made {source : Block} {offset : Int} {count length : Nat} {s : String}
    (made : stringAllocationMemory m source offset count length = some out)
    (held : stringRep.holds out s (.pointer m.nextBlock Offset.zero)) : TextBlock out m.nextBlock s :=
  ⟨⟨(stringAllocationMemory_headerReads made).1,
    CertiLean.Source.Claim.stringAllocationMemory_countWritable made⟩, held, .initial made held,
    .stringAllocation made⟩

theorem BytesBlock.agrees {capacity : Nat} {data : List UInt8} (held : BytesBlock m b capacity data)
    (same : m.AgreesAt out b) : BytesBlock out b capacity data :=
  ⟨held.buffer.agrees same, ScalarKind.holds_agrees (k := .byte) held.bytes same⟩

theorem NodeBlock.agrees {tag : Nat} {vs : List Value} {area : List UInt8}
    (held : NodeBlock m b tag vs area) (same : m.AgreesAt out b) : NodeBlock out b tag vs area :=
  ⟨held.header.ofAgreesAt same, fun i w found => (same.load _ _).symm.trans (held.fields i w found),
    fun i byte found => (same.load _ _).symm.trans (held.area i byte found)⟩

theorem SlotsBlock.agrees {capacity : Nat} {vs : List Value} (held : SlotsBlock m b capacity vs)
    (same : m.AgreesAt out b) : SlotsBlock out b capacity vs where
  count := held.count.agrees same
  fields :=
    let ⟨⟨carrier, header⟩, sized, room, rest⟩ := held.fields
    ⟨⟨carrier, (same.load _ _).symm.trans header⟩, (same.load _ _).symm.trans sized,
      (same.load _ _).symm.trans room, rest⟩
  slots := fun i inside => (same.load _ _).symm.trans (held.slots i inside)
  writable := ⟨(same.validAccess _ _ _).symm.trans held.writable.1,
    fun i inside => (same.validAccess _ _ _).symm.trans (held.writable.2 i inside)⟩
  header := (SpecialHeader.iff_of_agreesAt same).mpr held.header

theorem ExternalBlock.agrees {cls : Nat} {shared : Bool} (held : ExternalBlock m b cls shared)
    (same : m.AgreesAt out b) (live : out.validBlock b) : ExternalBlock out b cls shared where
  count := held.count.agrees same
  tag := held.tag.agrees live same
  frees := (mallocFree_isSome_agreesAt same).trans held.frees
  words := held.words.agrees same
  header := fun plain => (SpecialHeader.iff_of_agreesAt same).mpr (held.header plain)

theorem TaskStart.agrees {count : Int32} (held : TaskStart m b count) (same : m.AgreesAt out b) :
    TaskStart out b count where
  count := held.count.agrees same
  header := (SpecialHeader.iff_of_agreesAt same).mpr held.header
  empty := (same.load _ _).symm.trans held.empty
  data := held.data.imp fun _ there => ⟨(same.load _ _).symm.trans there.1, there.2⟩
  value := (same.validAccess _ _ _).symm.trans held.value
  implementation := (same.validAccess _ _ _).symm.trans held.implementation

theorem PromiseStart.agrees {task : Block} {shared : Bool} (held : PromiseStart m b task shared)
    (same : m.AgreesAt out b) : PromiseStart out b task shared where
  count := held.count.agrees same
  header := (SpecialHeader.iff_of_agreesAt same).mpr held.header
  result := (same.load _ _).symm.trans held.result

mutual

/-- **A later memory shows the same answer** when it has the blocks of the answer unchanged. -/
theorem Made.agrees (framed : ghost.Framed) : ∀ (x : Answer) {bs : List Block} {v : Value},
    Made ghost args m x bs v → (∀ b ∈ bs, m.AgreesAt out b ∧ out.validBlock b) →
      Made ghost args out x bs v
  | .argument _, _, _, .argument, _ => .argument
  | .scalar _, _, _, .scalar, _ => .scalar
  | .tagged _, _, _, .tagged, _ => .tagged
  | .integer _, _, _, .small h, _ => .small h
  | .integer _, _, _, .big h made, kept => .big h (made.agrees framed (kept _ List.mem_cons_self).1)
  | .natural _, _, _, .word h, _ => .word h
  | .natural _, _, _, .number h made, kept =>
    .number h (made.agrees framed (kept _ List.mem_cons_self).1)
  | .text _, _, _, .text made, kept => .text (made.agrees (kept _ List.mem_cons_self).1)
  | .bytes _ _, _, _, .bytes made, kept => .bytes (made.agrees (kept _ List.mem_cons_self).1)
  | .node _ xs _, _, _, .node children made, kept =>
    .node (MadeAll.agrees framed xs children fun b inside => kept b (List.mem_append_left _ inside))
      (made.agrees (kept _ (List.mem_append_right _ List.mem_cons_self)).1)
  | .array _ xs, _, _, .array children made, kept =>
    .array (MadeAll.agrees framed xs children fun b inside => kept b (List.mem_append_left _ inside))
      (made.agrees (kept _ (List.mem_append_right _ List.mem_cons_self)).1)
  | .external _ _, _, _, .external made, kept =>
    have ⟨same, live⟩ := kept _ List.mem_cons_self
    .external (made.agrees same live)
  | .task _, _, _, .task made, kept => .task (made.agrees (kept _ List.mem_cons_self).1)
  | .promise _, _, _, .promise task made, kept =>
    .promise (task.agrees (kept _ List.mem_cons_self).1)
      (made.agrees (kept _ (List.mem_cons_of_mem _ List.mem_cons_self)).1)

/-- A later memory shows the same answers of a list when it has their blocks unchanged. -/
theorem MadeAll.agrees (framed : ghost.Framed) : ∀ (xs : List Answer) {bs : List Block} {vs : List Value},
    MadeAll ghost args m xs bs vs → (∀ b ∈ bs, m.AgreesAt out b ∧ out.validBlock b) →
      MadeAll ghost args out xs bs vs
  | [], _, _, .nil, _ => .nil
  | x :: xs, _, _, .cons head tail, kept =>
    .cons (Made.agrees framed x head fun b inside => kept b (List.mem_append_left _ inside))
      (MadeAll.agrees framed xs tail fun b inside => kept b (List.mem_append_right _ inside))

end

namespace NewBlocks

variable {bs cs : List Block}

theorem nil : NewBlocks m out [] := ⟨List.nodup_nil, by simp⟩

theorem single (old : ¬ m.validBlock b) (new : out.validBlock b) : NewBlocks m out [b] :=
  ⟨by simp, fun _ inside => List.mem_singleton.mp inside ▸ ⟨old, new⟩⟩

/-- The blocks of two steps, one after the other. -/
theorem append (one : m.PreservesExistingBlocks mid) (two : mid.PreservesExistingBlocks out)
    (first : NewBlocks m mid bs) (second : NewBlocks mid out cs) : NewBlocks m out (bs ++ cs) where
  distinct := List.nodup_append.mpr ⟨first.distinct, second.distinct,
    fun b inside c later same => (second.new c later).1 (same ▸ (first.new b inside).2)⟩
  new b inside := (List.mem_append.mp inside).elim
    (fun here => ⟨(first.new b here).1, two.validBlock (first.new b here).2⟩)
    (fun here => ⟨fun old => (second.new b here).1 (one.validBlock old), (second.new b here).2⟩)

/-- What an earlier step made is unchanged after a step that keeps all blocks. -/
theorem kept (two : mid.PreservesExistingBlocks out) (first : NewBlocks m mid bs) (b : Block)
    (inside : b ∈ bs) : mid.AgreesAt out b ∧ out.validBlock b :=
  ⟨two.agrees b (first.new b inside).2, two.validBlock (first.new b inside).2⟩

end NewBlocks

/-! ## A constructor and its fields -/

/-- A word of a field or a slot: an immediate object or a pointer. -/
def IsWord (v : Value) : Prop := (∃ n, v = .long n) ∨ ∃ b o, v = .pointer b o

/-- A field holds the word that was stored in it. -/
theorem IsWord.decode {v : Value} : IsWord v → Memory.decode .int64 (Memory.encode .int64 v) = v
  | .inl ⟨_, eq⟩ | .inr ⟨_, _, eq⟩ => by
    subst eq
    exact Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl trivial

/-- Store the words into the fields of a constructor object, and the bytes after them (`lean_ctor_set`,
lean.h:888). -/
def storeNode (b : Block) (vs : List Value) (area : List UInt8) (m : Memory.State) : Memory.State :=
  storeSlots b .int8Unsigned (fun i => i) (8 + 8 * vs.length)
    (area.map fun byte => .int byte.toUInt32) (storeObjectFields b 0 vs m)

private theorem headerStore {h : CertiLean.Runtime.Header} {n s pos : Nat} {chunk : Clight.MemoryChunk}
    {value : Value} (held : ConstructorHeaderRelation h n 0 s m b)
    (stored : m.store chunk b (Int.ofNat pos) value = some out) (above : 8 ≤ pos) :
    ConstructorHeaderRelation h n 0 s out b where
  rcRead :=
    let ⟨rc, read, encodes⟩ := held.rcRead
    ⟨rc, (Memory.State.load_store_other_same_block stored
      (.inr (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))).trans read, encodes⟩
  headerWordRead := (Memory.State.load_store_other_same_block stored
    (.inr (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))).trans held.headerWordRead
  storage := held.storage.store stored (.inr (Int.natCast_nonneg _))

/-- **The stores of a constructor give its block**, at every memory `mid` that agrees there with the one
after the allocation. So the children can be allocated in between, before or after their parent. -/
theorem NodeBlock.of_stores {tag : Nat} {vs : List Value} {area : List UInt8} {allocated : Memory.State}
    (made : ConstructorAllocationMemory m allocated tag vs.length 0 area.length)
    (same : allocated.AgreesAt mid m.nextBlock) (words : ∀ v ∈ vs, IsWord v) :
    NodeBlock (storeNode m.nextBlock vs area mid) m.nextBlock tag vs area where
  header := by
    have first : ConstructorHeaderRelation ⟨.singleThreaded 1, tag, vs.length⟩ vs.length 0 area.length
        allocated m.nextBlock :=
      ⟨⟨1, made.referenceCountRead, Nat.one_pos, by decide⟩, made.headerRead,
        .heap made.rangePermission_nextBlock made.sizeWordRead⟩
    refine storeSlots_induction (ConstructorHeaderRelation _ _ _ _ · m.nextBlock) _ _ _
      (fun _ _ _ _ above _ held stored => headerStore held stored (by omega)) ?_
    exact storeSlots_induction (ConstructorHeaderRelation _ _ _ _ · m.nextBlock) _ _ _
      (fun _ _ _ _ _ _ held stored => headerStore held stored (by omega)) (first.ofAgreesAt same)
  fields i w found := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have read := load_storeSlots_self (block := m.nextBlock) (chunk := .int64)
      (offset := fun i => 8 + 8 * i) 0 i vs mid w found
      (by
        rw [← same.validAccess, Nat.zero_add]
        exact made.objectFieldWritable i inside)
      (fun later above => by simp only [Memory.chunkSize]; omega)
    rw [Nat.zero_add, (words w (List.mem_of_getElem? found)).decode] at read
    rw [storeNode, load_storeSlots_below _ _ _
      (fun later above => by simp only [Memory.chunkSize]; omega)]
    exact read
  area i byte found := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [storeNode, load_storeSlots_self (offset := fun i => i) (8 + 8 * vs.length) i _ _
      (.int byte.toUInt32) (by simp [found]) ?_
      (fun later above => by simp only [Memory.chunkSize] <;> omega)]
    · simp only [Memory.encode, Memory.injectBytes, Memory.bytesOfNat_uint8, List.map_cons,
        List.map_nil, Memory.decode_byte]
    · apply validAccess_storeObjectFields
      rw [← same.validAccess]
      exact made.scalarSuffixWritable .int8Unsigned i
        (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
        (by simp [Memory.aligned, Memory.chunkAlignment])

/-- The stores of a constructor keep every block but its own. -/
theorem storeNode_kept {earlier : Memory.State} (old : ¬ earlier.validBlock b) (vs : List Value)
    (area : List UInt8) (kept : earlier.PreservesExistingBlocks m) :
    earlier.PreservesExistingBlocks (storeNode b vs area m) :=
  preservesExistingBlocks_storeSlots old _ _ _
    (preservesExistingBlocks_storeObjectFields old _ _ _ kept)

/-- The stores of a constructor change no other block. -/
theorem storeNode_agrees {c : Block} (other : c ≠ b) (vs : List Value) (area : List UInt8)
    (m : Memory.State) : m.AgreesAt (storeNode b vs area m) c :=
  have step {chunk : Clight.MemoryChunk} {offset : Int} {value : Value} {earlier stored : Memory.State}
      (same : m.AgreesAt earlier c) (written : earlier.store chunk b offset value = some stored) :
      m.AgreesAt stored c := same.trans (Memory.State.store_agreesAt_of_ne other written)
  storeSlots_induction (m.AgreesAt · c) _ _ _ (fun _ _ _ _ _ _ => step)
    (storeSlots_induction (m.AgreesAt · c) _ _ _ (fun _ _ _ _ _ _ => step)
      (Memory.State.AgreesAt.refl _ _))

/-- The stores of a constructor allocate nothing. -/
theorem storeNode_nextBlock (b : Block) (vs : List Value) (area : List UInt8) (m : Memory.State) :
    (storeNode b vs area m).nextBlock = m.nextBlock :=
  (nextBlock_storeSlots _ _ _).trans (nextBlock_storeObjectFields _ _ _)

end Blocks

/-! ## The canonical order -/

/-- Allocate a constructor with exactly the supplied object words and scalar bytes
(`lean_alloc_ctor`, lean.h:864, and `lean_ctor_set`, lean.h:888). -/
def answerRecord (tag : Nat) (fields : List Value) (bytes : List UInt8) (m : Memory.State) :=
  let image : ConstructorImage := ⟨tag, (List.range fields.length).map ImageValue.ref, [], bytes⟩
  image.place fields m

/-- A new external object with the C++ object `data` (`lean_alloc_external`, lean.h:1659-1665). A handle of
the event loop then gets an atomic count (`lean_mark_mt`), the word -1 in place of 1. -/
def ExternalMemory (cls data : Nat) (shared : Bool) (m out : Memory.State) : Prop :=
  ∃ allocated made,
    ConstructorAllocationMemory m allocated CertiLean.Runtime.SpecialTag.external.encode 0 2 0 ∧
    made = storeObjectFields m.nextBlock 0 (externalWords cls data) allocated ∧
    if shared then made.store .int32 m.nextBlock 0 (.int (-1)) = some out else out = made

/-- The words of a new task: no value, and a pointer to the data of the task manager. -/
def taskWords (data : Nat) : List Value :=
  [.long 0, .pointer (FrontendHelpers.positiveAdvance .one data) Offset.zero]

/-- A new task without a value (`alloc_task`, object.cpp:1190-1199), with the count word `count`. -/
def TaskMemory (count : Int32) (data : Nat) (m out : Memory.State) : Prop :=
  ∃ allocated, ConstructorAllocationMemory m allocated CertiLean.Runtime.SpecialTag.task.encode 0 2 0 ∧
    (storeObjectFields m.nextBlock 0 (taskWords data) allocated).store .int32 m.nextBlock 0
      (.int count.toUInt32) = some out

/-- A new promise of the task at `task` (`lean_promise_new`, object.cpp:1347-1349). One of the event loop then gets
an atomic count (`mk_mt_promise`, uv/util.h:76), the word -1 in place of 1. -/
def PromiseMemory (task : Block) (shared : Bool) (m out : Memory.State) : Prop :=
  ∃ allocated made,
    ConstructorAllocationMemory m allocated CertiLean.Runtime.SpecialTag.promise.encode 0 1 0 ∧
    made = storeObjectFields m.nextBlock 0 [.pointer task Offset.zero] allocated ∧
    if shared then made.store .int32 m.nextBlock 0 (.int (-1)) = some out else out = made

mutual

/-- Build the answer `x` on the arguments `args`: the later memory and the word of the answer. A handle that
is made in the memory `m` gets the C++ object `pick m`, and a task the data of the task manager there. -/
inductive Builds (pick : Memory.State → Nat) (ghost : MpzGhost) (args : List Value) :
    Answer → Memory.State → Value → Memory.State → Prop
  | argument {m i} : Builds pick ghost args (.argument i) m (args.getD i (.long (taggedWord 0))) m
  | scalar {m x} : Builds pick ghost args (.scalar x) m (EndToEnd.scalarValue x) m
  | tagged {m n} : Builds pick ghost args (.tagged n) m (.long (taggedWord n)) m
  | small {m i} (h : IntSmall i) :
      Builds pick ghost args (.integer i) m (.long (taggedWord (intPayload i))) m
  | big {m i v out} (h : ¬ IntSmall i) (made : Allocates ghost m i v out) :
      Builds pick ghost args (.integer i) m v out
  | word {m n} (h : n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
      Builds pick ghost args (.natural n) m (.long (taggedWord n)) m
  | number {m n v out} (h : ¬ n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
      (made : Allocates ghost m n v out) : Builds pick ghost args (.natural n) m v out
  | text {m s v out} (made : PrintBuffer.run m s = some (v, out)) :
      Builds pick ghost args (.text s) m v out
  | bytes {m capacity data out} (made : ByteWrite.Fresh m out capacity data) :
      Builds pick ghost args (.bytes capacity data) m (.pointer m.nextBlock Offset.zero) out
  | node {m xs vs mid tag area} (children : BuildsAll pick ghost args xs m vs mid) :
      Builds pick ghost args (.node tag xs area) m (.pointer mid.nextBlock Offset.zero)
        (answerRecord tag vs area mid)
  | array {m capacity xs vs mid allocated out} (children : BuildsAll pick ghost args xs m vs mid)
      (made : CertiLean.Source.Claim.arrayAllocationMemory mid capacity = some allocated)
      (pushes : ArrayPushes (.pointer mid.nextBlock Offset.zero) vs allocated out) :
      Builds pick ghost args (.array capacity xs) m (.pointer mid.nextBlock Offset.zero) out
  | external {m cls shared out} (made : ExternalMemory cls (pick m) shared m out) :
      Builds pick ghost args (.external cls shared) m (.pointer m.nextBlock Offset.zero) out
  | task {m kept out} (made : TaskMemory (if kept then -2 else -1) (pick m) m out) :
      Builds pick ghost args (.task kept) m (.pointer m.nextBlock Offset.zero) out
  | promise {m mid shared out} (task : TaskMemory (-1) (pick m) m mid)
      (made : PromiseMemory m.nextBlock shared mid out) :
      Builds pick ghost args (.promise shared) m (.pointer mid.nextBlock Offset.zero) out

/-- Build the answers of a list in order. -/
inductive BuildsAll (pick : Memory.State → Nat) (ghost : MpzGhost) (args : List Value) :
    List Answer → Memory.State → List Value → Memory.State → Prop
  | nil {m} : BuildsAll pick ghost args [] m [] m
  | cons {m x xs v vs mid out} (head : Builds pick ghost args x m v mid)
      (tail : BuildsAll pick ghost args xs mid vs out) :
      BuildsAll pick ghost args (x :: xs) m (v :: vs) out

end

section Order

variable {m mid out : Memory.State} {b : Block}

/-- An answer without a new object is returned in the memory of the call. -/
theorem Returned.refl {x : Answer} {v : Value} (made : Made ghost args m x [] v) :
    Returned ghost args x m v m :=
  ⟨Memory.State.PreservesExistingBlocks.refl m, [], .nil, made⟩

/-- An answer that is one new object, at the next block. -/
theorem Returned.one {x : Answer} {v : Value} (allocated : ObjectAllocationMemory m out)
    (made : Made ghost args out x [m.nextBlock] v) : Returned ghost args x m v out :=
  ⟨allocated.preservesExistingBlocks, _,
    .single (by simp [Memory.State.validBlock]) allocated.freshBlockValid, made⟩

theorem Roomy.later (room : Roomy ghost m) (kept : m.PreservesExistingBlocks mid) : Roomy ghost mid :=
  fun later above => room later (Nat.le_trans kept.frontierMonotone above)

private theorem number (room : Roomy ghost m) (i : Int) : ∃ v out, Allocates ghost m i v out ∧
    v = .pointer m.nextBlock Offset.zero ∧ ObjectAllocationMemory m out ∧
      NumberBlock ghost out m.nextBlock i :=
  let ⟨v, out, made⟩ := room m (Nat.le_refl _) i
  let ⟨eq, allocated, reading, _, count, writable⟩ := made
  ⟨v, out, made, eq, allocated, ⟨count, writable⟩, reading⟩

/-- **What the allocation of a constructor leaves**: the object at the next block, with its fields and bytes. -/
theorem NodeBlock.placed {tag : Nat} {vs : List Value} (area : List UInt8) (m : Memory.State)
    (words : ∀ v ∈ vs, IsWord v) : ObjectAllocationMemory m (answerRecord tag vs area m) ∧
      NodeBlock (answerRecord tag vs area m) m.nextBlock tag vs area := by
  let image : ConstructorImage := ⟨tag, (List.range vs.length).map ImageValue.ref, [], area⟩
  have made : ConstructorAllocationMemory m (image.allocate m) tag vs.length 0 area.length := by
    simpa [image] using image.allocate_transition m
  have same : ((List.range vs.length).map ImageValue.ref).map (ImageValue.target vs) = vs :=
    List.ext_getElem (by simp) fun i _ inside => by simp [ImageValue.target, inside]
  have eq : answerRecord tag vs area m = storeNode m.nextBlock vs area (image.allocate m) := by
    simp [answerRecord, ConstructorImage.place, storeNode, same, storeSlots, image]
  have old : ¬ m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  rw [eq]
  refine ⟨⟨storeNode_kept old _ _ made.preservesExistingBlocks, ?_, ?_⟩,
    .of_stores made (Memory.State.AgreesAt.refl _ _) words⟩
  · unfold Memory.State.validBlock
    rw [storeNode_nextBlock]
    exact made.validBlock
  · rw [storeNode_nextBlock]
    exact made.nextBlock

/-- **A constructor after its children**: the contract allows the memory after it. -/
theorem Returned.nodeLast (framed : ghost.Framed) {tag : Nat} {xs : List Answer} {vs : List Value}
    (area : List UInt8) (kept : m.PreservesExistingBlocks mid)
    (children : ∃ bs, NewBlocks m mid bs ∧ MadeAll ghost args mid xs bs vs) (words : ∀ v ∈ vs, IsWord v) :
    Returned ghost args (.node tag xs area) m (.pointer mid.nextBlock Offset.zero)
      (answerRecord tag vs area mid) :=
  have ⟨_, new, shown⟩ := children
  have ⟨old, block⟩ := NodeBlock.placed (tag := tag) area mid words
  ⟨kept.trans old.preservesExistingBlocks, _, new.append kept old.preservesExistingBlocks
      (.single (by simp [Memory.State.validBlock]) old.freshBlockValid),
    .node (shown.agrees framed xs (new.kept old.preservesExistingBlocks)) block⟩

/-- **A constructor before its children.** After its allocation the function may do anything that keeps all
blocks (`used`), such as allocate a block and free it. Then it makes the children and stores the fields. The
contract allows this memory as well. -/
theorem Returned.nodeFirst (framed : ghost.Framed) {tag : Nat} {xs : List Answer} {vs : List Value}
    {area : List UInt8} {allocated used : Memory.State}
    (parent : ConstructorAllocationMemory m allocated tag vs.length 0 area.length)
    (between : allocated.PreservesExistingBlocks used) (kept : used.PreservesExistingBlocks mid)
    (children : ∃ bs, NewBlocks used mid bs ∧ MadeAll ghost args mid xs bs vs)
    (words : ∀ v ∈ vs, IsWord v) :
    Returned ghost args (.node tag xs area) m (.pointer m.nextBlock Offset.zero)
      (storeNode m.nextBlock vs area mid) := by
  obtain ⟨bs, new, shown⟩ := children
  have old : ¬ m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have live := between.validBlock parent.validBlock
  have first := parent.preservesExistingBlocks.trans between
  have valid {c : Block} (there : mid.validBlock c) :
      (storeNode m.nextBlock vs area mid).validBlock c := by
    unfold Memory.State.validBlock at there ⊢
    rwa [storeNode_nextBlock]
  have other {c : Block} (inside : c ∈ bs) : c ≠ m.nextBlock := fun same =>
    (new.new c inside).1 (same ▸ live)
  refine ⟨storeNode_kept old vs area (first.trans kept), bs ++ [m.nextBlock], ⟨?_, fun c inside => ?_⟩,
    .node (shown.agrees framed xs fun c inside =>
        ⟨storeNode_agrees (other inside) vs area mid, valid (new.new c inside).2⟩)
      (.of_stores parent ((between.trans kept).agrees _ parent.validBlock) words)⟩
  · exact List.nodup_append.mpr ⟨new.distinct, by simp, fun c inside d last =>
      List.mem_singleton.mp last ▸ other inside⟩
  · rcases List.mem_append.mp inside with here | here
    · exact ⟨fun was => (new.new c here).1 (first.validBlock was), valid (new.new c here).2⟩
    · obtain rfl := List.mem_singleton.mp here
      exact ⟨old, valid (kept.validBlock live)⟩

/-- **An array whose slots are pushed one by one**, from every memory: the array at the next block. -/
theorem SlotsBlock.pushed {capacity : Nat} {vs : List Value} (m : Memory.State)
    (room : vs.length ≤ capacity) (fits : CertiLean.Source.Claim.arrayDataOffset + 8 * capacity < UInt64.size)
    (words : ∀ v ∈ vs, IsWord v) : ∃ allocated out,
      CertiLean.Source.Claim.arrayAllocationMemory m capacity = some allocated ∧
      ArrayPushes (.pointer m.nextBlock Offset.zero) vs allocated out ∧ ObjectAllocationMemory m out ∧
      SlotsBlock out m.nextBlock capacity vs := by
  obtain ⟨allocated, equation, none, exclusive, writable, valid⟩ :=
    CertiLean.Source.Claim.arrayAllocationMemory_exists m (capacity := capacity) fits
  obtain ⟨out, pushes, holds, sized, counted, free⟩ :=
    arrayPushes_exists vs (CertiLean.Source.Claim.arrayRep_nil _ none) none exclusive writable
      (by simpa using room) fun y member => by
        rcases words y member with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  rw [List.nil_append] at holds sized
  have old := arrayAllocationMemory_transition fits equation
  have fresh : ¬ m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have frontier := pushes.nextBlock_eq
  obtain ⟨_, _, elements, same, -, length, slots, all⟩ := holds
  cases same
  obtain rfl : elements = vs := List.ext_getElem length fun i he hv => all i hv he
  refine ⟨allocated, out, equation, pushes,
    ⟨pushes.preservesExistingBlocks fresh old.preservesExistingBlocks, ?_, frontier.trans old.nextBlock⟩,
    ⟨counted, ?_⟩, sized, slots, free, pushes.specialHeader.mpr (.arrayAllocation fits equation)⟩
  · unfold Memory.State.validBlock
    rw [frontier]
    exact valid
  · rw [pushes.validAccess]
    exact arrayAllocationMemory_countWritable equation

/-- **A function that copies a C string returns the text** (`lean_mk_string_unchecked`): the string is at the next
block, and the function allocates no other one. -/
theorem Returned.copied {source : Block} {offset : Int} {count length : Nat} {s : String}
    (made : stringAllocationMemory m source offset count length = some out)
    (held : stringRep.holds out s (.pointer m.nextBlock Offset.zero)) :
    Returned ghost args (.text s) m (.pointer m.nextBlock Offset.zero) out :=
  .one (stringAllocationMemory_objectAllocationMemory made) (.text (.of_made made held))

/-- **A function that prints a text into a buffer returns it too**: it copies the buffer into a new string and frees it.
From every memory there is such an outcome. -/
theorem Returned.printed (m : Memory.State) (s : String)
    (fits : stringDataOffset + (s.utf8ByteSize + 1) < UInt64.size) : ∃ b out,
      PrintBuffer.run m s = some (.pointer b Offset.zero, out) ∧
        Returned ghost args (.text s) m (.pointer b Offset.zero) out := by
  obtain ⟨tmp, out, allocated, eq, kept, above, below, held, same, made⟩ :=
    PrintBuffer.exists_copy m s fits
  exact ⟨_, out, eq, kept, _, .single (fun old => Nat.not_le_of_lt old above) below,
    .text ((TextBlock.of_made made held).agrees same)⟩

/-- A new byte array at the next block is an answer. -/
theorem Returned.reserved {capacity : Nat} {data : List UInt8} (made : ByteWrite.Fresh m out capacity data) :
    Returned ghost args (.bytes capacity data) m (.pointer m.nextBlock Offset.zero) out := by
  refine .one ⟨made.old, ?_, made.frontier⟩ (.bytes ⟨made.buffer, made.bytes⟩)
  unfold Memory.State.validBlock
  rw [made.frontier, FrontendHelpers.positiveSucc_toNat]
  exact Nat.lt_succ_self _

/-- A new object that is written once more is still new. -/
private theorem written {made : Memory.State} {chunk : Clight.MemoryChunk} {offset : Int} {value : Value}
    (new : ObjectAllocationMemory m made) (stored : made.store chunk m.nextBlock offset value = some out) :
    ObjectAllocationMemory m out := by
  have frontier := Memory.State.nextBlock_store stored
  refine ⟨new.preservesExistingBlocks.store (by simp [Memory.State.validBlock]) stored, ?_,
    frontier.trans new.nextBlock⟩
  unfold Memory.State.validBlock
  rw [frontier]
  exact new.freshBlockValid

/-- **What the allocation of an external object leaves**: the object at the next block, with the pointer to
its C++ object. -/
theorem ExternalMemory.block {cls data : Nat} {shared : Bool} (placed : ExternalMemory cls data shared m out) :
    ObjectAllocationMemory m out ∧ ExternalBlock out m.nextBlock cls shared ∧ out.load .int64 m.nextBlock 16 =
      some (.pointer (FrontendHelpers.positiveAdvance .one data) Offset.zero) := by
  obtain ⟨allocated, _, transition, rfl, marked⟩ := placed
  obtain ⟨made, count, writable, tagRead, frees, headed, reads⟩ :=
    ConstructorAllocationMemory.specialBlock (kind := .external)
      (words := externalWords cls data) transition
  have tag := HeaderTagRelation.mk made.freshBlockValid
    (by decide : CertiLean.Runtime.SpecialTag.external.encode < UInt32.size) tagRead
  have object : (storeObjectFields m.nextBlock 0 (externalWords cls data) allocated).load .int64
      m.nextBlock 16 = some (.pointer (FrontendHelpers.positiveAdvance .one data) Offset.zero) :=
    (reads 1 _ rfl).2 (Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl trivial)
  have words : ExternalAt _ m.nextBlock cls :=
    ⟨(reads 0 _ rfl).2 (Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl trivial), _, object⟩
  have header (plain : CertiLean.Runtime.PlainClass cls) := headed ⟨cls, plain, words.cls⟩
  cases shared with
  | false =>
    change out = _ at marked
    subst marked
    exact ⟨made, ⟨⟨count, writable⟩, tag, frees, words, header⟩, object⟩
  | true =>
    have stored : _ = some out := marked
    exact ⟨written made stored,
      ⟨⟨DecRef.CountAt.of_store (rc := -1) stored, (Memory.State.validAccess_store stored ..).trans writable⟩,
        tag.store_int32_zero stored, (mallocFree_isSome_store stored (Int.le_refl _)).trans frees,
        words.storeCount stored,
        fun plain => (SpecialHeader.iff_of_storeCount stored).mpr (header plain)⟩,
      (Memory.State.load_store_other_same_block stored (by decide)).trans object⟩

private theorem externalMemory (m : Memory.State) (cls data : Nat) (shared : Bool) :
    ∃ out, ExternalMemory cls data shared m out := by
  obtain ⟨allocated, transition⟩ := ConstructorAllocationMemory.exists_transition m
    CertiLean.Runtime.SpecialTag.external.encode 0 2 0
  cases shared with
  | false => exact ⟨_, _, _, transition, rfl, rfl⟩
  | true =>
    obtain ⟨_, _, writable, _⟩ := ConstructorAllocationMemory.specialBlock (kind := .external)
      (words := externalWords cls data) transition
    obtain ⟨out, stored⟩ := Memory.State.store_exists_of_validAccess _ .int32 m.nextBlock 0
      (.int (-1)) writable
    exact ⟨out, _, _, transition, rfl, stored⟩

/-- **What the allocation of a task leaves**: the task at the next block. -/
theorem TaskMemory.block {count : Int32} {data : Nat} (placed : TaskMemory count data m out) :
    ObjectAllocationMemory m out ∧ TaskStart out m.nextBlock count := by
  obtain ⟨allocated, transition, stored⟩ := placed
  obtain ⟨made, _, writable, _, _, headed, reads⟩ :=
    ConstructorAllocationMemory.specialBlock (kind := .task) (words := taskWords data) transition
  exact ⟨written made stored,
    ⟨DecRef.CountAt.of_store (rc := count) stored, (Memory.State.validAccess_store stored ..).trans writable⟩,
    (SpecialHeader.iff_of_storeCount stored).mpr (headed trivial),
    (Memory.State.load_store_other_same_block stored (by decide)).trans
      ((reads 0 _ rfl).2 (IsWord.decode (.inl ⟨_, rfl⟩))),
    ⟨_, (Memory.State.load_store_other_same_block stored (by decide)).trans
      ((reads 1 _ rfl).2 (IsWord.decode (.inr ⟨_, _, rfl⟩))), nofun⟩,
    (Memory.State.validAccess_store stored ..).trans (reads 0 _ rfl).1,
    (Memory.State.validAccess_store stored ..).trans (reads 1 _ rfl).1⟩

private theorem taskMemory (m : Memory.State) (count : Int32) (data : Nat) :
    ∃ out, TaskMemory count data m out := by
  obtain ⟨allocated, transition⟩ := ConstructorAllocationMemory.exists_transition m
    CertiLean.Runtime.SpecialTag.task.encode 0 2 0
  obtain ⟨_, _, writable, _⟩ := ConstructorAllocationMemory.specialBlock (kind := .task)
    (words := taskWords data) transition
  obtain ⟨out, stored⟩ := Memory.State.store_exists_of_validAccess _ .int32 m.nextBlock 0
    (.int count.toUInt32) writable
  exact ⟨out, allocated, transition, stored⟩

/-- **What the allocation of a promise leaves**: the promise at the next block, with its task. -/
theorem PromiseMemory.block {task : Block} {shared : Bool} (placed : PromiseMemory task shared m out) :
    ObjectAllocationMemory m out ∧ PromiseStart out m.nextBlock task shared := by
  obtain ⟨allocated, _, transition, rfl, marked⟩ := placed
  obtain ⟨made, count, writable, _, _, headed, reads⟩ :=
    ConstructorAllocationMemory.specialBlock (kind := .promise)
      (words := [.pointer task Offset.zero]) transition
  have result := (reads 0 _ rfl).2 (IsWord.decode (.inr ⟨_, _, rfl⟩))
  cases shared with
  | false =>
    change out = _ at marked
    subst marked
    exact ⟨made, ⟨count, writable⟩, headed trivial, result⟩
  | true =>
    have stored : _ = some out := marked
    exact ⟨written made stored,
      ⟨DecRef.CountAt.of_store (rc := -1) stored, (Memory.State.validAccess_store stored ..).trans writable⟩,
      (SpecialHeader.iff_of_storeCount stored).mpr (headed trivial),
      (Memory.State.load_store_other_same_block stored (by decide)).trans result⟩

private theorem promiseMemory (m : Memory.State) (task : Block) (shared : Bool) :
    ∃ out, PromiseMemory task shared m out := by
  obtain ⟨allocated, transition⟩ := ConstructorAllocationMemory.exists_transition m
    CertiLean.Runtime.SpecialTag.promise.encode 0 1 0
  cases shared with
  | false => exact ⟨_, _, _, transition, rfl, rfl⟩
  | true =>
    obtain ⟨_, _, writable, _⟩ := ConstructorAllocationMemory.specialBlock (kind := .promise)
      (words := [.pointer task Offset.zero]) transition
    obtain ⟨out, stored⟩ := Memory.State.store_exists_of_validAccess _ .int32 m.nextBlock 0
      (.int (-1)) writable
    exact ⟨out, _, _, transition, rfl, stored⟩

mutual

/-- **The canonical order builds each answer that fits**, whatever the C++ objects of its handles are, and
what it leaves is what the contract asks for. The arguments that the answer shares are objects. -/
theorem exists_builds (pick : Memory.State → Nat) (framed : ghost.Framed) : ∀ (x : Answer)
    {m : Memory.State}, Roomy ghost m → x.Fits →
      (∀ i ∈ x.kept, IsWord (args.getD i (.long (taggedWord 0)))) →
      ∃ v out, Builds pick ghost args x m v out ∧ Returned ghost args x m v out ∧
        (x.boxed = true → IsWord v)
  | .argument i, m, _, _, shares =>
    ⟨_, m, .argument, .refl .argument, fun _ => shares i (by simp [Answer.kept])⟩
  | .scalar _, m, _, _, _ => ⟨_, m, .scalar, .refl .scalar, nofun⟩
  | .tagged _, m, _, _, _ => ⟨_, m, .tagged, .refl .tagged, fun _ => .inl ⟨_, rfl⟩⟩
  | .integer i, m, room, _, _ => by
    by_cases small : IntSmall i
    · exact ⟨_, m, .small small, .refl (.small small), fun _ => .inl ⟨_, rfl⟩⟩
    · obtain ⟨_, out, made, rfl, allocated, block⟩ := number room i
      exact ⟨_, out, .big small made, .one allocated (.big small block), fun _ => .inr ⟨_, _, rfl⟩⟩
  | .natural n, m, room, _, _ => by
    by_cases small : n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64
    · exact ⟨_, m, .word small, .refl (.word small), fun _ => .inl ⟨_, rfl⟩⟩
    · obtain ⟨_, out, made, rfl, allocated, block⟩ := number room n
      exact ⟨_, out, .number small made, .one allocated (.number small block),
        fun _ => .inr ⟨_, _, rfl⟩⟩
  | .text s, m, _, fits, _ =>
    have ⟨_, out, made, returned⟩ := Returned.printed m s fits
    ⟨_, out, .text made, returned, fun _ => .inr ⟨_, _, rfl⟩⟩
  | .bytes capacity data, m, _, fits, _ =>
    have ⟨out, made⟩ := ByteWrite.reserve m fits.1 fits.2
    ⟨_, out, .bytes made, .reserved made, fun _ => .inr ⟨_, _, rfl⟩⟩
  | .node tag xs area, m, room, fits, shares => by
    obtain ⟨vs, mid, children, kept, made, words, -⟩ :=
      exists_buildsAll pick framed xs room fits.2.2.2 (by rwa [Answer.kept] at shares)
    exact ⟨_, _, .node children, .nodeLast framed area kept made words, fun _ => .inr ⟨_, _, rfl⟩⟩
  | .array capacity xs, m, room, fits, shares => by
    obtain ⟨vs, mid, children, kept, ⟨bs, new, shown⟩, words, count⟩ :=
      exists_buildsAll pick framed xs room fits.2.2 (by rwa [Answer.kept] at shares)
    obtain ⟨allocated, out, equation, pushes, old, block⟩ :=
      SlotsBlock.pushed mid (count ▸ fits.1) fits.2.1 words
    exact ⟨_, _, .array children equation pushes, ⟨kept.trans old.preservesExistingBlocks, _,
      new.append kept old.preservesExistingBlocks
        (.single (by simp [Memory.State.validBlock]) old.freshBlockValid),
      .array (shown.agrees framed xs (new.kept old.preservesExistingBlocks)) block⟩,
      fun _ => .inr ⟨_, _, rfl⟩⟩
  | .external cls shared, m, _, _, _ =>
    have ⟨out, made⟩ := externalMemory m cls (pick m) shared
    have ⟨allocated, block, _⟩ := made.block
    ⟨_, out, .external made, .one allocated (.external block), fun _ => .inr ⟨_, _, rfl⟩⟩
  | .task kept, m, _, _, _ =>
    have ⟨out, made⟩ := taskMemory m (if kept then -2 else -1) (pick m)
    have ⟨allocated, block⟩ := made.block
    ⟨_, out, .task made, .one allocated (.task block), fun _ => .inr ⟨_, _, rfl⟩⟩
  | .promise shared, m, _, _, _ =>
    have ⟨mid, waits⟩ := taskMemory m (-1) (pick m)
    have ⟨first, task⟩ := waits.block
    have ⟨out, made⟩ := promiseMemory mid m.nextBlock shared
    have ⟨second, block⟩ := made.block
    have old := first.preservesExistingBlocks
    have later := second.preservesExistingBlocks
    ⟨_, out, .promise waits made, ⟨old.trans later, [m.nextBlock] ++ [mid.nextBlock],
      NewBlocks.append old later (.single (by simp [Memory.State.validBlock]) first.freshBlockValid)
        (.single (by simp [Memory.State.validBlock]) second.freshBlockValid),
      .promise (task.agrees (later.agrees _ first.freshBlockValid)) block⟩, fun _ => .inr ⟨_, _, rfl⟩⟩

/-- The canonical order builds the answers of a list. -/
theorem exists_buildsAll (pick : Memory.State → Nat) (framed : ghost.Framed) : ∀ (xs : List Answer)
    {m : Memory.State}, Roomy ghost m → Answer.AllFit xs →
      (∀ i ∈ Answer.allKept xs, IsWord (args.getD i (.long (taggedWord 0)))) →
      ∃ vs out, BuildsAll pick ghost args xs m vs out ∧ m.PreservesExistingBlocks out ∧
        (∃ bs, NewBlocks m out bs ∧ MadeAll ghost args out xs bs vs) ∧ (∀ v ∈ vs, IsWord v) ∧
        vs.length = xs.length
  | [], m, _, _, _ =>
    ⟨[], m, .nil, Memory.State.PreservesExistingBlocks.refl m, ⟨[], .nil, .nil⟩, by simp, rfl⟩
  | x :: xs, m, room, fits, shares => by
    rw [Answer.allKept] at shares
    obtain ⟨v, mid, head, ⟨kept, bs, new, shown⟩, word⟩ := exists_builds pick framed x room fits.2.1
      fun i inside => shares i (List.mem_append_left _ inside)
    obtain ⟨vs, out, tail, rest, ⟨cs, more, others⟩, words, count⟩ :=
      exists_buildsAll pick framed xs (room.later kept) fits.2.2
        fun i inside => shares i (List.mem_append_right _ inside)
    refine ⟨v :: vs, out, .cons head tail, kept.trans rest,
      ⟨_, new.append kept rest more, .cons (shown.agrees framed x (new.kept rest)) others⟩, ?_,
      congrArg (· + 1) count⟩
    intro y member
    rcases List.mem_cons.mp member with rfl | member
    · exact word fits.1
    · exact words y member

end

end Order

/-! ## The premise of a claim -/

variable {m : Memory.State}

/-- An argument at the place of a string is a pointer. -/
theorem ReadsParams.isWord : ∀ {ps : List ForeignParam} {args : List Value} {inputs : List Answer},
    ReadsParams ghost m ps args inputs → ∀ i, (ps[i]?).any ForeignParam.isText = true →
      IsWord (args.getD i (.long (taggedWord 0)))
  | [], _, _, _, _, on => by simp at on
  | p :: _, _, _, ⟨_, _, _, _, eq, _, one, more⟩, i, on => by
    subst eq
    cases i with
    | zero =>
      have text : ∀ {v : Value} {x : Answer}, Shape.Has [] .text x → Spells ghost m x v → IsWord v := by
        rintro _ _ (⟨_, rfl⟩ | ⟨_, member, _⟩) held
        · obtain ⟨_, rfl, -⟩ := held
          exact .inr ⟨_, _, rfl⟩
        · cases member
      have place : p = .borrowed .text ∨ p = .owned .text := by
        have on : p.isText = true := on
        unfold ForeignParam.isText at on
        split at on
        · exact .inl rfl
        · exact .inr rfl
        · cases on
      rcases place with rfl | rfl <;> exact text one.1 one.2
    | succ i => exact ReadsParams.isWord more i on

/-- **A call that can have an answer has it in the canonical order.** -/
theorem Called.exists_builds (pick : Memory.State → Nat) (framed : ghost.Framed) {c : ForeignCall}
    {inputs : List Answer} {x : Answer} {w : Memory.State} (called : Called ghost c inputs x args m w) :
    ∃ v out, Builds pick ghost args x w v out ∧ Returned ghost args x w v out :=
  have ⟨v, out, built, returned, _⟩ := Contract.exists_builds pick framed x called.room called.fits
    fun i inside => called.reads.isWord i (List.mem_filter.mp (called.typed.shared i inside)).2
  ⟨v, out, built, returned⟩

/-- **What the contracts of the foreign calls ask of a runtime**, at a ghost with the frame law. The runtime meets
them exactly when it can give each answer of `gives`: from every memory where the model has a call with the inputs and
the answer (`Called`), it has some call that returns the answer. This is the premise of a claim about these
functions. -/
theorem includesOf_foreign_iff (framed : ghost.Framed) {gives : ForeignAnswers} {runtime : Runtime.Interface}
    {cs : List ForeignCall} :
    ContractLayer.IncludesOf (cs.map (foreignEntry gives)) runtime ghost ↔
      ∀ c ∈ cs, ∀ inputs x, gives.has c inputs x → CanGive runtime ghost c inputs x := by
  refine ⟨fun includes c inside inputs x given args m w called => ?_, includesOf_foreign⟩
  obtain ⟨v, out, -, returned⟩ := called.exists_builds (fun _ => 0) framed
  obtain ⟨v, out, -, ⟨w', called', returned⟩, run⟩ := includes.call (List.mem_map_of_mem inside)
    ⟨inputs, x, given, rfl⟩ ⟨inputs, x, given, w, called, returned⟩ ⟨w, called, returned⟩
  cases called.functional called'
  exact ⟨v, out, run, returned⟩

/-- The contract of a row at the canonical order and one choice of the C++ objects: the function has exactly
this memory after a call, for each answer that the row allows. No premise asks for it. It is what the
general contract is compared with. -/
def canonicalEntry (pick : Memory.State → Nat) (c : ForeignCall) : Entry where
  spec := foreignSpec c
  rule ghost args m v out := ∃ inputs x w, Called ghost c inputs x args m w ∧
    Builds pick ghost args x w v out
  convention := if c.visible.isEmpty then ToClight.unprototypedCallingConvention
    else Clight.defaultCallingConvention
  parts := Outcomes.Each

instance {pick : Memory.State → Nat} {c : ForeignCall} : (canonicalEntry pick c).Exact :=
  .of_each

/-- **A runtime with the calls of the canonical order meets the general contract**, at all answers and with
any choice of the C++ objects. -/
theorem includesOf_of_canonical {pick : Memory.State → Nat} (framed : ghost.Framed)
    {runtime : Runtime.Interface} {cs : List ForeignCall}
    (includes : ContractLayer.IncludesOf (cs.map (canonicalEntry pick)) runtime ghost) (gives : ForeignAnswers) :
    ContractLayer.IncludesOf (cs.map (foreignEntry gives)) runtime ghost :=
  includesOf_foreign fun c inside inputs x _ _ _ w called =>
    have ⟨v, out, built, returned⟩ := called.exists_builds pick framed
    ⟨v, out, includes.exact (entry := canonicalEntry pick c) (List.mem_map_of_mem inside)
      ⟨inputs, x, w, called, built⟩, returned⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
