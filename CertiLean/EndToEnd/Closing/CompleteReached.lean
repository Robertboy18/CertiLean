/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.StaticReached
public import CertiLean.Simulation.Concrete.Closure.Initialization
public import CertiLean.Simulation.Concrete.Data.ScalarArea
public import CertiLean.Simulation.Concrete.Data.ScalarProjLet

/-!
# Reached memories whose constructor objects have all their scalar fields

`ReachedFrom` also reaches the memories between a `lean_alloc_ctor` and the setters after it, where
a scalar area of 8 bytes or more is undefined. `CompleteFrom` places a constructor object in one
step: the allocation, the stores of its object fields, and a run of the real setters
(`ScalarInitRun`) that sets every `size_t` field and every scalar byte, to any values.

* `CompleteFrom.reachedFrom`: every such memory is reached by the steps of `ReachedFrom`, so a
  claim at the reached memories holds at the complete ones;
* `CompleteFrom.scalarHeapReady`: every constructor object has its scalar fields at its block;
* `CompleteFrom.exists_construct`: an object with any scalar values can be placed, because a run of
  the setters exists for all values (`exists_setters`);
* `StaticStart.scalarHeapReady`: the initial world with statics of a program is a start;
  `CompleteFrom.of_found`: its initial memory is a complete one.

All results hold for every program, start, code map and set of reserved blocks.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- `HeapObject.initialConstructor info fields` with the `size_t` fields `words` and the scalar
bytes `bytes`. -/
def constructorWith (info : Lean.Compiler.LCNF.CtorInfo) (fields : List SourceValue)
    (words : List UInt64) (bytes : List UInt8) : CertiLean.Runtime.HeapObject :=
  { CertiLean.Runtime.HeapObject.initialConstructor info fields with
    payload := .constructor fields words bytes }

/-- `CompleteFrom composites initial code reserved allocation state memory`: the world, the source
state and the memory are reached from one of `initial` with filled scalar areas by emitted closure
placements, stores into the reserved blocks `reserved`, and constructor objects that are placed
together with all their scalar fields (`construct`). -/
inductive CompleteFrom (composites : CompositeEnvironment)
    (initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (code : Name → Value) (reserved : Block → Prop) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  | start {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
      (started : initial allocation state memory)
      (filled : ScalarHeapReady allocation state memory) :
      CompleteFrom composites initial code reserved allocation state memory
  | place {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {function : Name} {arity : Nat}
      {fixedArgs : List SourceValue} {targets : List Value} {functionBlock : Block}
      {functionOffset : Offset}
      (complete : CompleteFrom composites initial code reserved allocation state memory)
      (arityFit : arity < 2 ^ 16) (numFixedFit : fixedArgs.length < arity)
      (codePointer : code function = .pointer functionBlock functionOffset)
      (lengths : targets.length = fixedArgs.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fixedArgs)
      (allocated :
        closureAllocationMemory memory (code function) arity fixedArgs.length =
          some allocatedMemory)
      (set : closureSetMemory memory.nextBlock 0 targets allocatedMemory = some finalMemory) :
      CompleteFrom composites initial code reserved allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory
  | construct {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
      {fields : List SourceValue} {targets : List Value} {words : List UInt64}
      {bytes : List UInt8} {finalWords : Nat → Option UInt64} {finalBytes : Nat → Option UInt8}
      (complete : CompleteFrom composites initial code reserved allocation state memory)
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (lengths : targets.length = fields.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fields)
      (allocated :
        ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
          info.ssize)
      (wordCount : words.length = info.usize) (byteCount : bytes.length = info.ssize)
      (setters :
        ScalarInitRun composites memory.nextBlock fields.length (fun _ => none) (fun _ => none)
          (storeObjectFields memory.nextBlock 0 targets allocatedMemory) finalWords finalBytes
          finalMemory)
      (wordsSet : ∀ (index : Nat) (word : UInt64), words[index]? = some word →
        finalWords (fields.length + index) = some word)
      (bytesSet : ∀ (index : Nat) (byte : UInt8), bytes[index]? = some byte →
        finalBytes (8 + 8 * (fields.length + words.length) + index) = some byte) :
      CompleteFrom composites initial code reserved allocation.extend
        (state.allocate (constructorWith info fields words bytes)).1 finalMemory
  | store {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory storedMemory : Memory.State}
      (complete : CompleteFrom composites initial code reserved allocation state memory)
      (frontier : storedMemory.nextBlock = memory.nextBlock)
      (agrees : ∀ block, ¬ reserved block → memory.AgreesAt storedMemory block) :
      CompleteFrom composites initial code reserved allocation state storedMemory

variable {composites : CompositeEnvironment}
  {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {code : Name → Value} {reserved : Block → Prop}

/-- A run of setters into a fresh block keeps every earlier block. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ScalarInitRun.preservesExistingBlocks
    {block : Block} {count : Nat} {words finalWords : Nat → Option UInt64}
    {bytes finalBytes : Nat → Option UInt8} {earlier memory final : Memory.State}
    (run : ScalarInitRun composites block count words bytes memory finalWords finalBytes final)
    (fresh : ¬ earlier.validBlock block) (kept : earlier.PreservesExistingBlocks memory) :
    earlier.PreservesExistingBlocks final := by
  induction run with
  | done => exact kept
  | scalar _ offsetFit _ _ assignment _ ih =>
      exact ih (kept.store fresh
        (ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment))
  | usize indexFit _ assignment _ ih =>
      exact ih (kept.store fresh (ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment))

/-- **The setters after an allocation are steps of `ReachedFrom`.** From the state right after the
allocation of a constructor object, a run of setters into its block reaches the state where its
scalar fields are `words` and `bytes`, unless it sets nothing. -/
theorem ReachedFrom.setters {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List SourceValue} {words : List UInt64}
    {bytes : List UInt8} {block : Block} {count : Nat} {setWords finalWords : Nat → Option UInt64}
    {setBytes finalBytes : Nat → Option UInt8} {memory final : Memory.State}
    (located : allocation.embedding state.next = block) (arity : fields.length = count)
    (wordCount : words.length = info.usize) (byteCount : bytes.length = info.ssize)
    (run : ScalarInitRun composites block count setWords setBytes memory finalWords finalBytes
      final) :
    (ReachedFrom initial code reserved allocation (state.allocateConstructor info fields).1 memory →
      ReachedFrom initial code reserved allocation
          (state.allocate (constructorWith info fields words bytes)).1 final ∨
        final = memory ∧ finalWords = setWords ∧ finalBytes = setBytes) ∧
    (ReachedFrom initial code reserved allocation
        (state.allocate (constructorWith info fields words bytes)).1 memory →
      ReachedFrom initial code reserved allocation
        (state.allocate (constructorWith info fields words bytes)).1 final) := by
  have step : ∀ {usizeFields : List UInt64} {scalarBytes : List UInt8}
      {memory stored : Memory.State} {chunk : Clight.MemoryChunk} {start : Nat} {value : Value},
      usizeFields.length = info.usize → scalarBytes.length = info.ssize →
      8 + 8 * count ≤ start → start < 2 ^ 64 →
      memory.store chunk block (Int.ofNat start) value = some stored →
      ReachedFrom initial code reserved allocation
        (state.allocate (constructorWith info fields usizeFields scalarBytes)).1 memory →
      ReachedFrom initial code reserved allocation
        (state.allocate (constructorWith info fields words bytes)).1 stored := by
    intro usizeFields scalarBytes memory stored chunk start value sizes counts beyond fit equation
      reached
    have found : (state.allocate (constructorWith info fields usizeFields scalarBytes)).1.heap
        state.next = some (constructorWith info fields usizeFields scalarBytes) := by
      simp [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert]
    have next := reached.setScalar (.intro (words := words) (bytes := bytes) found rfl
      (wordCount.trans sizes.symm) (byteCount.trans counts.symm) (arity ▸ beyond) fit
      (located ▸ equation))
    have replaced :
        (state.allocate (constructorWith info fields usizeFields scalarBytes)).1.replaceObject
          state.next { constructorWith info fields usizeFields scalarBytes with
            payload := .constructor fields words bytes } =
          (state.allocate (constructorWith info fields words bytes)).1 := by
      simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.State.allocate,
        constructorWith]
      congr 1
      funext address
      by_cases same : address = state.next <;> simp [CertiLean.Runtime.Heap.insert, same]
    exact replaced ▸ next
  have zeros : (state.allocateConstructor info fields).1 =
      (state.allocate (constructorWith info fields (List.replicate info.usize 0)
        (List.replicate info.ssize 0))).1 := rfl
  induction run with
  | done => exact ⟨fun _ => .inr ⟨rfl, rfl, rfl⟩, id⟩
  | scalar _ offsetFit beyond _ assignment _ ih =>
      have stored := ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment
      have fit : UInt32.size = 2 ^ 32 := rfl
      exact ⟨fun reached => .inl (ih.2 (step (by simp) (by simp) (by omega) (by omega) stored
          (zeros ▸ reached))),
        fun reached => ih.2 (step wordCount byteCount (by omega) (by omega) stored reached)⟩
  | usize indexFit beyond assignment _ ih =>
      have stored := ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment
      have fit : UInt32.size = 2 ^ 32 := rfl
      exact ⟨fun reached => .inl (ih.2 (step (by simp) (by simp) (by omega) (by omega) stored
          (zeros ▸ reached))),
        fun reached => ih.2 (step wordCount byteCount (by omega) (by omega) stored reached)⟩

/-- **Every complete memory is reached by the steps of `ReachedFrom`**: the constructor object by
its allocation, and each setter by one store into its scalar area. -/
theorem CompleteFrom.reachedFrom {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (complete : CompleteFrom composites initial code reserved allocation state memory)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block) :
    ReachedFrom initial code reserved allocation state memory := by
  induction complete with
  | start start _ => exact .start start
  | place _ arityFit numFixedFit codePointer lengths related objects allocated set ih =>
      exact .place ih arityFit numFixedFit codePointer lengths related objects allocated set
  | @construct allocation state memory _ _ info fields _ words bytes _ _ _ readiness arity lengths
      related objects allocated wordCount byteCount setters wordsSet bytesSet ih =>
      have relation := (ih.ready started).1.1
      have located : allocation.extend.embedding state.next = memory.nextBlock := by
        rw [relation.sourceNext_eq, BlockAllocation.extend_new, relation.targetNext_eq]
      have placed := ReachedFrom.construct ih readiness arity lengths related objects allocated
      rcases (ReachedFrom.setters located rfl wordCount byteCount setters).1 placed with
        done | ⟨same, noWords, noBytes⟩
      · exact done
      · obtain rfl : words = [] := by
          cases words with
          | nil => rfl
          | cons word _ => exact nomatch (congrFun noWords _).symm.trans (wordsSet 0 word rfl)
        obtain rfl : bytes = [] := by
          cases bytes with
          | nil => rfl
          | cons byte _ => exact nomatch (congrFun noBytes _).symm.trans (bytesSet 0 byte rfl)
        have none : (state.allocateConstructor info fields).1 =
            (state.allocate (constructorWith info fields [] [])).1 := by
          simp only [List.length_nil] at wordCount byteCount
          simp only [CertiLean.Runtime.State.allocateConstructor, constructorWith,
            CertiLean.Runtime.HeapObject.initialConstructor, ← wordCount, ← byteCount,
            List.replicate_zero]
        rw [same]
        exact none ▸ placed
  | store _ frontier agrees ih => exact .store ih frontier agrees

/-- **In a complete memory every constructor object has its scalar fields at its block**
(`ScalarHeapReady`), for every start whose memories have it. -/
theorem CompleteFrom.scalarHeapReady {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (complete : CompleteFrom composites initial code reserved allocation state memory)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block) :
    ScalarHeapReady allocation state memory := by
  induction complete with
  | start _ filled => exact filled
  | place complete _ _ codePointer lengths related objects allocated set filled =>
      have relation := ((complete.reachedFrom started).ready started).1.1
      obtain ⟨_, preservation, _⟩ := ClosureRuntimeLayer.closureInitialization_memory codePointer
        lengths related objects allocated set
      exact EmbeddedConstructorScalarHeapRelation.allocateClosure filled
        (fun _ _ lookup => relation.heapAddressBelow lookup)
        (fun _ _ lookup => relation.heapBlockValid lookup) preservation
  | @construct allocation state memory allocatedMemory finalMemory info fields targets words bytes
      _ _ complete _ _ _ _ _ allocated _ _ setters wordsSet bytesSet filled =>
      have relation := ((complete.reachedFrom started).ready started).1.1
      have located : allocation.extend.embedding state.next = memory.nextBlock := by
        rw [relation.sourceNext_eq, BlockAllocation.extend_new, relation.targetNext_eq]
      have kept : memory.PreservesExistingBlocks finalMemory :=
        setters.preservesExistingBlocks (by simp [Memory.State.validBlock])
          (preservesExistingBlocks_storeObjectFields (by simp [Memory.State.validBlock]) 0 targets
            allocatedMemory allocated.preservesExistingBlocks)
      intro address object objectFields usizeFields scalarBytes lookup payload
      simp only [CertiLean.Runtime.State.allocate] at lookup
      by_cases same : address = state.next
      · subst same
        rw [CertiLean.Runtime.Heap.insert_self] at lookup
        cases lookup
        cases payload
        rw [located]
        exact setters.scalarRelation wordsSet bytesSet
      · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
        rw [show allocation.extend.embedding address = allocation.embedding address from
          allocation.embedding.extend_old (relation.heapAddressBelow lookup)]
        exact (filled address object _ _ _ lookup payload).ofAgreesAt
          (kept.agrees _ (relation.heapBlockValid lookup))
  | store complete _ agrees filled =>
      have relation := ((complete.reachedFrom started).ready started).1.1
      intro address object _ _ _ lookup payload
      exact (filled address object _ _ _ lookup payload).ofAgreesAt
        (agrees _ (relation.avoidsReserved _ (relation.heapAddressBelow lookup)))

/-! ## A run of setters exists for all values -/

section Setters

variable {block : Block} {count : Nat}

/-- Runs of setters compose. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ScalarInitRun.trans
    {words midWords finalWords : Nat → Option UInt64}
    {bytes midBytes finalBytes : Nat → Option UInt8} {memory middle final : Memory.State}
    (first : ScalarInitRun composites block count words bytes memory midWords midBytes middle)
    (second : ScalarInitRun composites block count midWords midBytes middle finalWords finalBytes
      final) :
    ScalarInitRun composites block count words bytes memory finalWords finalBytes final := by
  induction first with
  | done => exact second
  | scalar type offsetFit beyond encoded assignment _ ih =>
      exact .scalar type offsetFit beyond encoded assignment (ih second)
  | usize indexFit beyond assignment _ ih => exact .usize indexFit beyond assignment (ih second)

/-- `lean_ctor_set_usize` at the slots from `start` on sets them to `rest`, when they are
writable. -/
theorem exists_wordSetters :
    ∀ (rest : List UInt64) (start : Nat) (words : Nat → Option UInt64)
      (bytes : Nat → Option UInt8) (memory : Memory.State),
      count ≤ start → start + rest.length ≤ UInt32.size →
      (∀ slot, start ≤ slot → slot < start + rest.length →
        memory.validAccess .int64 block (Int.ofNat (8 + 8 * slot)) .writable = true) →
      ∃ finalWords finalBytes final,
        ScalarInitRun composites block count words bytes memory finalWords finalBytes final ∧
        (∀ (index : Nat) (word : UInt64), rest[index]? = some word →
          finalWords (start + index) = some word) ∧
        (∀ slot, slot < start → finalWords slot = words slot) ∧
        ∀ chunk offset permission, final.validAccess chunk block offset permission =
          memory.validAccess chunk block offset permission
  | [], _, words, bytes, memory, _, _, _ =>
      ⟨words, bytes, memory, .done, fun _ _ found => by simp at found, fun _ _ => rfl,
        fun _ _ _ => rfl⟩
  | word :: rest, start, words, bytes, memory, beyond, fit, writable => by
      simp only [List.length_cons] at fit writable
      obtain ⟨assigned, stored⟩ := Memory.State.store_exists_of_validAccess memory _ _ _
        (.long word) (writable start (Nat.le_refl _) (by omega))
      have access : ∀ chunk offset permission, assigned.validAccess chunk block offset permission =
          memory.validAccess chunk block offset permission :=
        fun chunk offset permission => by rw [Memory.State.validAccess_store stored]
      obtain ⟨finalWords, finalBytes, final, run, set, kept, same⟩ :=
        exists_wordSetters rest (start + 1) (setWord words start word)
          (overwriteBytes bytes (8 + 8 * start) (Memory.bytesOfNat 8 word.toNat)) assigned
          (by omega) (by omega)
          (fun slot lower upper => by rw [access]; exact writable slot (by omega) (by omega))
      refine ⟨finalWords, finalBytes, final, .usize (by omega) beyond
        (ScalarSetRuntimeLayer.usizeAssignment_of_store (by omega) stored) run, ?_, ?_, ?_⟩
      · intro index value found
        cases index with
        | zero =>
            cases found
            rw [Nat.add_zero, kept start (by omega)]
            simp [setWord]
        | succ index =>
            rw [show start + (index + 1) = start + 1 + index by omega]
            exact set index value (by simpa using found)
      · intro slot below
        rw [kept slot (by omega)]
        simp [setWord, Nat.ne_of_lt below]
      · intro chunk offset permission
        rw [same, access]

/-- `lean_ctor_set_uint8` at the offsets from `start` on sets the bytes there to `rest`, when they
are writable, and keeps the slots before them. -/
theorem exists_byteSetters :
    ∀ (rest : List UInt8) (start : Nat) (words : Nat → Option UInt64)
      (bytes : Nat → Option UInt8) (memory : Memory.State),
      8 * count ≤ start → start + rest.length ≤ UInt32.size →
      (∀ offset, start ≤ offset → offset < start + rest.length →
        memory.validAccess .int8Unsigned block (Int.ofNat (8 + offset)) .writable = true) →
      ∃ finalWords finalBytes final,
        ScalarInitRun composites block count words bytes memory finalWords finalBytes final ∧
        (∀ (index : Nat) (byte : UInt8), rest[index]? = some byte →
          finalBytes (8 + start + index) = some byte) ∧
        (∀ position, position < 8 + start → finalBytes position = bytes position) ∧
        ∀ slot, 8 + 8 * slot ≤ start → finalWords slot = words slot
  | [], _, words, bytes, memory, _, _, _ =>
      ⟨words, bytes, memory, .done, fun _ _ found => by simp at found, fun _ _ => rfl,
        fun _ _ => rfl⟩
  | byte :: rest, start, words, bytes, memory, beyond, fit, writable => by
      simp only [List.length_cons] at fit writable
      obtain ⟨assigned, stored⟩ := Memory.State.store_exists_of_validAccess memory _ _ _
        (.int byte.toUInt32) (writable start (Nat.le_refl _) (by omega))
      have access : ∀ chunk offset permission, assigned.validAccess chunk block offset permission =
          memory.validAccess chunk block offset permission :=
        fun chunk offset permission => by rw [Memory.State.validAccess_store stored]
      obtain ⟨finalWords, finalBytes, final, run, set, keptBytes, keptWords⟩ :=
        exists_byteSetters rest (start + 1) (eraseWords words (8 + start) [byte].length)
          (overwriteBytes bytes (8 + start) [byte]) assigned (by omega) (by omega)
          (fun offset lower upper => by rw [access]; exact writable offset (by omega) (by omega))
      refine ⟨finalWords, finalBytes, final, .scalar .uint8 (offset := start) (by omega) beyond
        (by simp only [ScalarSetRuntimeLayer.valueChunk, Memory.encode, Memory.injectBytes,
          Memory.bytesOfNat_uint8])
        (ScalarSetRuntimeLayer.scalarAssignment_of_store (type := .uint8) (by omega) stored) run,
        ?_, ?_, ?_⟩
      · intro index value found
        cases index with
        | zero =>
            cases found
            rw [Nat.add_zero, keptBytes (8 + start) (by omega)]
            simp [overwriteBytes]
        | succ index =>
            rw [show 8 + start + (index + 1) = 8 + (start + 1) + index by omega]
            exact set index value (by simpa using found)
      · intro position below
        rw [keptBytes position (by omega)]
        simp only [overwriteBytes]
        rw [ite_eq_right (by omega)]
      · intro slot before
        rw [keptWords slot (by omega)]
        simp only [eraseWords]
        rw [ite_eq_right (by omega)]

/-- **The setters can give a new constructor object any scalar values.** After its allocation and
the stores of its object fields there is a run of setters that sets its `size_t` fields to `words`
and its scalar bytes to `bytes`, for every constructor within the runtime limits. -/
theorem exists_setters {memory allocatedMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} (targets : List Value) {words : List UInt64}
    {bytes : List UInt8} (readiness : CtorReady RuntimeLimits.lean64 info)
    (allocated :
      ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize info.ssize)
    (wordCount : words.length = info.usize) (byteCount : bytes.length = info.ssize) :
    ∃ finalWords finalBytes finalMemory,
      ScalarInitRun composites memory.nextBlock info.size (fun _ => none) (fun _ => none)
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory) finalWords finalBytes
        finalMemory ∧
      (∀ (index : Nat) (word : UInt64), words[index]? = some word →
        finalWords (info.size + index) = some word) ∧
      ∀ (index : Nat) (byte : UInt8), bytes[index]? = some byte →
        finalBytes (8 + 8 * (info.size + words.length) + index) = some byte := by
  have limits : info.size < 256 ∧ 8 * info.usize + info.ssize < 1024 := by
    unfold CertiLean.CtorReady at readiness
    simp only [RuntimeLimits.lean64] at readiness
    omega
  have large : UInt32.size = 2 ^ 32 := rfl
  obtain ⟨midWords, midBytes, middle, first, wordsSet, _, access⟩ :=
    exists_wordSetters (composites := composites) (block := memory.nextBlock) (count := info.size)
      words info.size (fun _ => none) (fun _ => none)
      (storeObjectFields memory.nextBlock 0 targets allocatedMemory) (Nat.le_refl _) (by omega)
      (fun slot lower upper => by
        apply validAccess_storeObjectFields
        have writable := allocated.scalarSuffixWritable .int64 (8 * (slot - info.size))
          (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega)
        rwa [show 8 + 8 * info.size + 8 * (slot - info.size) = 8 + 8 * slot by omega] at writable)
  obtain ⟨finalWords, finalBytes, final, second, bytesSet, _, keptWords⟩ :=
    exists_byteSetters (composites := composites) (block := memory.nextBlock) (count := info.size)
      bytes (8 * (info.size + words.length)) midWords midBytes middle (by omega) (by omega)
      (fun offset lower upper => by
        rw [access]
        apply validAccess_storeObjectFields
        have writable := allocated.scalarSuffixWritable .int8Unsigned (offset - 8 * info.size)
          (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment])
        rwa [show 8 + 8 * info.size + (offset - 8 * info.size) = 8 + offset by omega] at writable)
  refine ⟨finalWords, finalBytes, final, first.trans second, fun index word found => ?_, bytesSet⟩
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [keptWords _ (by omega)]
  exact wordsSet index word found

end Setters

/-- **A constructor object with any scalar values can be placed** in every complete memory, for
every constructor within the runtime limits and all object fields that the memory holds. -/
theorem CompleteFrom.exists_construct {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List SourceValue} {targets : List Value}
    (complete : CompleteFrom composites initial code reserved allocation state memory)
    (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
    (lengths : targets.length = fields.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fields) {words : List UInt64} {bytes : List UInt8}
    (wordCount : words.length = info.usize) (byteCount : bytes.length = info.ssize) :
    ∃ finalMemory, CompleteFrom composites initial code reserved allocation.extend
      (state.allocate (constructorWith info fields words bytes)).1 finalMemory := by
  obtain ⟨_, allocated⟩ := ConstructorAllocationMemory.exists_transition memory info.cidx info.size
    info.usize info.ssize
  obtain ⟨_, _, finalMemory, setters, wordsSet, bytesSet⟩ :=
    exists_setters (composites := composites) targets readiness allocated wordCount byteCount
  exact ⟨finalMemory, .construct complete readiness arity lengths related objects allocated
    wordCount byteCount (arity ▸ setters) (arity ▸ wordsSet) (arity ▸ bytesSet)⟩

/-- The initial world with statics meets the caller conditions, and its reserved blocks are
valid. -/
theorem StaticStart.ready {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} (projectionIds : ProjectionHeaderClight.Identifiers)
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (started : StaticStart program reserved allocation state memory) :
    ClosureCallerReady projectionIds code allocation state memory reserved ∧
      ∀ block, reserved block → memory.validBlock block :=
  ClosureStaticReached.ready (.start started) projectionIds

/-- **In the initial world with statics every scalar area is filled**: a static constructor object
has object fields only. So every such world is a start of `CompleteFrom`. -/
theorem StaticStart.scalarHeapReady {program : CheckedProgram} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (started : StaticStart program reserved allocation state memory) :
    ScalarHeapReady allocation state memory := by
  obtain ⟨_, _, _, address, objects, _, world, _, rfl⟩ := started
  intro source object objectFields usizeFields scalarBytes lookup payload
  simp only [GroundStatics.initialSourceOf] at lookup
  split at lookup
  · next below =>
      cases lookup
      obtain ⟨rfl, rfl⟩ : usizeFields = [] ∧ scalarBytes = [] := by
        obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
        rcases world.2.2.2.2.2.1 entry member with
          ⟨_, -, -, heap, -⟩ | ⟨_, -, -, _, _, -, heap⟩
        · rw [heap] at payload
          simp [CertiLean.Runtime.HeapObject.groundString,
            CertiLean.Runtime.HeapObject.withReferences,
            CertiLean.Runtime.HeapObject.initialString] at payload
        · rw [heap] at payload
          simp only [constructorStaticObject] at payload
          cases payload
          exact ⟨rfl, rfl⟩
      exact ⟨fun _ _ found => by simp at found, fun _ _ found => by simp at found⟩
  · cases lookup

/-- **The initial memory is a complete one.** A program with an initial world with statics
(`GroundValueInitialWorld`; every closing input has one with no statics,
`Closing.Input.emptyInitialWorld`) has its initial memory among the complete ones, for every code
map, at the pointer blocks of those statics. -/
theorem CompleteFrom.of_found {program : CheckedProgram}
    {declarations : List (Lean.Compiler.LCNF.Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects) :
    ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation state,
        let reserved := (GroundStatics.mk pointers address).PointerBlock program.input
        CompleteFrom composites (StaticStart program reserved) code reserved allocation state
          memory := by
  obtain ⟨memory, initialized, address, allocation, _, world⟩ := found
  have started : StaticStart program
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation _ memory :=
    ⟨_, _, _, _, _, initialized, world, fun _ inside => .inl inside, rfl⟩
  exact ⟨memory, initialized, address, allocation, _, .start started started.scalarHeapReady⟩

end CertiLean.EndToEnd
