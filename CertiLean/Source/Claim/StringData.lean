/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim.ImageCount

/-!
# The list of a string (`lean_string_data`)

In Lean 4.35, `String.toList` is `@[extern "lean_string_data"]`, so the code it generates calls the
runtime function `lean_obj_res lean_string_data(lean_obj_arg s)` (`lean.h:1460` of Lean 4.35, defined
in `object.cpp`). Its machine code in the 4.35 `libleanrt.a` (`object.cpp.o`, offset `7700`) copies
the `m_size - 1` bytes of `s` into a C++ `std::string`, runs the inline `lean_dec_ref(s)` (a count
above 1 is decremented, a count 0 is left, any other count calls `lean_dec_ref_cold`), decodes the
bytes (`utf8_decode`) into a `std::vector<unsigned>`, keeps the low 32 bits of its size `n`
(`shr $0x2,%rax; test %eax,%eax; je; mov %eax,%ebx` at offsets `77ab`-`77b3`) and then, from the
character at `n % 2 ^ 32 - 1` down to the first, makes a cons cell by
`lean_alloc_small_object_core(24)` with `m_rc = 1`, `m_other = 2`, `m_tag = 1`, the boxed character
`lean_box(c)` and the list so far (`lean_box(0)` at the start); it frees its C++ buffers and
returns the last cell (`lean_box(0)` when `n % 2 ^ 32 = 0`). A string of `2 ^ 32` characters or
more thus gives the list of its first `n % 2 ^ 32` characters.

* `stringRep_holds_store_count` (every string object, every 32-bit store at byte 0 of any block)
  and `stringRep_holds_markPersistentMemoryRun` (every run of the walk of `lean_mark_persistent`,
  from every worklist): a string object stays one, since its words and bytes lie from byte 4 on
  (`Memory.State.loadBytes_store_of_ge`: a store keeps the bytes past it);
  `stringAllocationMemory_countWritable`: the model of `lean_mk_string_unchecked` leaves the count
  word of its string writable (the word that `lean_mark_persistent` sets to 0, the `atom` rule of
  `MarkPersistentMemoryStep`);
* the model layer (namespace `Runtime.StringDataRuntimeLayer`): `stringDataChars text`, the first
  `text.length % 2 ^ 32` characters of `text.toList` (the narrowed count of the machine code), and
  `stringDataChars_of_lt`: below `2 ^ 32` characters they are `text.toList`;
  `stringDataMemory text memory` and `stringDataValue text memory`, the memory and value of the
  heap image `HeapImage.ofList Char.toNat (stringDataChars text)` built from `memory`
  (`HeapImage.target`: each cell in the memory of `lean_alloc_ctor(1, 2, 0)` on the
  `LEAN_MIMALLOC` runtime); `Call`: a call of `lean_string_data` on a string object `text` releases
  it (`DecRefRuntimeLayer.Release`) and returns `stringDataValue text` with `stringDataMemory text`
  from the memory of the release; `extend`;
* `StringDataRuntimeLayer.eq_of_externalCall`, the call-site lemma: over a base interface without a
  `lean_string_data` call (`StringDataRuntimeLayer.Layer`), every call of `lean_string_data` on a
  string object `text`, in every memory, releases it and returns the list of
  `stringDataChars text`; `eq_of_externalCall_persistent`: on a persistent string (count 0) the
  release keeps the memory;
* `holds_of_externalCall` (every string, every memory, every release): the result holds
  `stringDataChars text` by `Encoding.list Encoding.char`, and `holds_of_externalCall_of_lt` (every
  string of fewer than `2 ^ 32` characters): it holds `text.toList`;
  `holds_of_externalCall_markPersistentMemoryRun`: every run of the walk of `lean_mark_persistent`
  from the final memory keeps it held; `fresh_of_externalCall_persistent` (every persistent string
  whose `stringDataChars` is not empty): the result is a fresh list `stringDataChars text`
  (`MemRep.Fresh`) and the final memory keeps every block of the memory of the call, and
  `fresh_of_externalCall_persistent_of_lt` (every nonempty persistent string of fewer than
  `2 ^ 32` characters): a fresh list `text.toList`.

The model is trusted (`StringDataRuntimeLayer.Call` in docs/TRUST.md): that the machine code of
`lean_string_data` refines it is not proved. In the model the C++ buffers (`operator new`,
`operator delete`) are outside the memory and the decoded characters are `text.toList` (the bytes
of a `String` are its UTF-8 encoding), of which the call keeps the first `text.length % 2 ^ 32`.
Lean 4.37 has no such call: its `String.toList` is noncomputable and compiles to
`String.toListImpl` by `@[csimp]` (`Init/Data/String/Csimp.lean`), and neither its `lean.h` nor its
`libleanrt.a` has a `lean_string_data` (Lean 4.36 still declared it at `lean.h:1515` without defining
it), so the layer models the Lean 4.35 runtime only. A string whose release frees it (count 1, or a thread-shared
`-1`) has no call: `lean_dec_ref_cold` then runs `RefCountRuntimeLayer.Cascade`, whose rules
`ConstructorRelease` and `MpzRelease` read a constructor tag (at most 243) or the big-number tag
250, and a string has the tag 249. No route runs over the layer yet. Claim level: none by
itself; a callee model for level-3 routes.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A store keeps the bytes past it (`State.loadBytes_store_of_le` keeps the bytes before it). -/
theorem State.loadBytes_store_of_ge {memory stored : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (storedEquation : memory.store chunk block offset value = some stored) {readOffset : Int}
    {count : Nat} (after : offset + Int.ofNat (chunkSize chunk) ≤ readOffset) :
    stored.loadBytes block readOffset (count : Int) =
      memory.loadBytes block readOffset (count : Int) := by
  have range :=
    State.rangePermission_store storedEquation .current block readOffset
      (readOffset + (count : Int)) .readable
  simp only [State.store] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    simp only [State.loadBytes] at range ⊢
    rw [range, updateBlock_same, Int.toNat_natCast,
      getCells_setCells_of_write_before _ _ offset readOffset count
        (by simpa only [encode_length] using after)]
  · contradiction

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **A string object under a count store.** A 32-bit store at byte 0 of any block keeps every
string object: its header word, its size, capacity and length words, its bytes and its
terminator lie from byte 4 on. -/
theorem stringRep_holds_store_count {memory later : Memory.State} {storedBlock : Block}
    {value : Concrete.Value} (store : memory.store .int32 storedBlock 0 value = some later)
    {text : String} {v : Concrete.Value} (holds : stringRep.holds memory text v) :
    stringRep.holds later text v := by
  obtain ⟨block, rfl, fits, header, size, ⟨capacity, capacityRead, capacityFit⟩, length, data,
    terminator⟩ := holds
  have load : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      later.load chunk block offset = memory.load chunk block offset := by
    intro chunk offset far
    by_cases same : block = storedBlock
    · subst same
      exact Memory.State.load_store_other_same_block store
        (Or.inl (by simp [Memory.chunkSize]; omega))
    · exact ((Memory.State.store_agreesAt_of_ne same store).load chunk offset).symm
  have bytes : later.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) =
      memory.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) := by
    by_cases same : block = storedBlock
    · subst same
      exact Memory.State.loadBytes_store_of_ge store
        (by simp [Memory.chunkSize, stringDataOffset])
    · exact ((Memory.State.store_agreesAt_of_ne same store).loadBytes _ _).symm
  refine ⟨block, rfl, fits, ?_, ?_, ⟨capacity, ?_, capacityFit⟩, ?_, ?_, ?_⟩
  · rw [load _ _ (by decide)]
    exact header
  · rw [load _ _ (by decide)]
    exact size
  · rw [load _ _ (by decide)]
    exact capacityRead
  · rw [load _ _ (by decide)]
    exact length
  · rw [bytes]
    exact data
  · rw [load _ _ (by simp [stringDataOffset]; omega)]
    exact terminator

/-- **A string object under `lean_mark_persistent`.** Every run of the walk of
`lean_mark_persistent`, from every worklist, keeps every string object: a step pops a scalar or a
persistent object without a write, or stores 0 at the count word of a block. -/
theorem stringRep_holds_markPersistentMemoryRun {input : Clight.ProgramInput}
    {worklist worklist' : List Concrete.Value} {memory later : Memory.State}
    (run : MarkPersistentMemoryRun input worklist memory worklist' later)
    {text : String} {v : Concrete.Value} (holds : stringRep.holds memory text v) :
    stringRep.holds later text v := by
  induction run with
  | refl => exact holds
  | tail step _ rest =>
    apply rest
    cases step with
    | scalar => exact holds
    | persistent => exact holds
    | mark _ _ _ _ _ _ _ store | closure _ _ _ _ _ store | array _ _ _ _ _ store
    | atom _ _ _ _ _ store => exact stringRep_holds_store_count store holds

/-- The model `stringAllocationMemory` of `lean_mk_string_unchecked` leaves the count word of its
string (`memory.nextBlock`) writable: it stored the count there, and its later stores keep every
access decision. -/
theorem stringAllocationMemory_countWritable {memory finalMemory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true := by
  obtain ⟨-, _, _, _, _, _, _, _, _, -, counted, headed, sized, capacity, length, -, copied,
    terminator⟩ := stringAllocationMemory_stores allocated
  rw [Memory.State.validAccess_store terminator, Memory.State.validAccess_storeBytes copied,
    Memory.State.validAccess_store length, Memory.State.validAccess_store capacity,
    Memory.State.validAccess_store sized, Memory.State.validAccess_store headed,
    Memory.State.validAccess_store counted]
  exact Memory.State.validAccess_of_store counted

end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- The C name of the runtime function of `String.toList` in Lean 4.35 (`@[extern "lean_string_data"]`). -/
def stringDataName : String := "lean_string_data"

/-- The external payload of `lean_obj_res lean_string_data(lean_obj_arg s)` (`lean.h:1460` of Lean 4.35; Lean 4.37 has no such function). -/
def stringDataExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context stringDataName
    (ToClight.externalSignature [RuntimeHeaderClight.objectPointerType context]
      (RuntimeHeaderClight.objectPointerType context) Clight.defaultCallingConvention)

/-- The characters of the list that `lean_string_data` builds for `text`: the first
`text.length % 2 ^ 32` characters of `text.toList`. The machine code keeps the low 32 bits of the
count of decoded characters (`shr $0x2,%rax; test %eax,%eax; je; mov %eax,%ebx`, `object.cpp.o`
offsets `77ab`-`77b3`) and makes one cell per character below that count, so a string of `2 ^ 32`
characters or more gives the list of its first `text.length % 2 ^ 32` characters (`[]` at exactly
`2 ^ 32`). -/
def stringDataChars (text : String) : List Char :=
  text.toList.take (text.length % 2 ^ 32)

/-- Below `2 ^ 32` characters the characters of `lean_string_data` are `text.toList`. -/
theorem stringDataChars_of_lt {text : String} (bound : text.length < 2 ^ 32) :
    stringDataChars text = text.toList := by
  rw [stringDataChars, Nat.mod_eq_of_lt bound]
  exact List.take_of_length_le (Nat.le_of_eq String.length_toList)

/-- The memory of the list of `text` built from `memory`: the heap image of `stringDataChars text`
with the boxed characters `lean_box(c.toNat)`, its cells from the last character to the first. -/
def stringDataMemory (text : String) (memory : Memory.State) : Memory.State :=
  ((HeapImage.ofList Char.toNat (stringDataChars text)).target memory).1

/-- The value of the list of `text` built from `memory`: `lean_box(0)` when `stringDataChars text`
is empty, the pointer to the cell of its first character otherwise. -/
def stringDataValue (text : String) (memory : Memory.State) : Value :=
  (HeapImage.listTail (stringDataChars text).length).target
    ((HeapImage.ofList Char.toNat (stringDataChars text)).target memory).2

/-- The model calls of `lean_string_data` on a string object `text` at `block`: the release of the
string (`lean_dec_ref`), then the list of `stringDataChars text` built from the memory of the
release. -/
inductive Call (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value → Memory.State →
      Prop
  | data {memory released : Memory.State} {block : Block} {text : String}
      (string : stringRep.holds memory text (.pointer block Offset.zero))
      (release : DecRefRuntimeLayer.Release memory block released) :
      Call base (stringDataExternal LP64ClightContext.context) [.pointer block Offset.zero]
        memory base.emptyTrace (stringDataValue text released) (stringDataMemory text released)

/-- Extend a runtime interface with the model calls of `lean_string_data`. -/
def extend (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call base)

/-- A base interface without a call of `lean_string_data`. -/
structure Layer (base : Runtime.Interface) : Prop where
  baseExcluded :
    ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value},
      RuntimeRefinement.NamedExternal LP64ClightContext.context stringDataName external →
        ¬ base.externalCall external arguments memory trace result finalMemory

/-- **The call-site lemma of `lean_string_data`.** Over a base interface without a
`lean_string_data` call, every call of `lean_string_data` in `extend base` on a string object
`text` releases it and returns the list of `stringDataChars text` built from the memory of the
release. -/
theorem eq_of_externalCall {base : Runtime.Interface} (layer : Layer base)
    {block : Block} {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    {text : String} (string : stringRep.holds memory text (.pointer block Offset.zero))
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    ∃ released, DecRefRuntimeLayer.Release memory block released ∧
      result = stringDataValue text released ∧ finalMemory = stringDataMemory text released := by
  rcases call with baseCall | call
  · exact absurd baseCall (layer.baseExcluded ⟨_, rfl⟩)
  · cases call with
    | data string' release =>
      obtain rfl := stringRep.functional _ _ _ _ string string'
      exact ⟨_, release, rfl, rfl⟩

/-- On a persistent string (count 0) the release of `lean_string_data` keeps the memory: the call
returns the list of `stringDataChars text` built from the memory of the call. -/
theorem eq_of_externalCall_persistent {base : Runtime.Interface} (layer : Layer base)
    {block : Block} {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    {text : String} (string : stringRep.holds memory text (.pointer block Offset.zero))
    (count : DecRef.CountAt memory block Offset.zero 0)
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    result = stringDataValue text memory ∧ finalMemory = stringDataMemory text memory := by
  obtain ⟨released, release, rfl, rfl⟩ := eq_of_externalCall layer string call
  cases release with
  | decrement count' above =>
    cases DecRef.CountAt.unique count count'
    exact absurd (by decide) above
  | cold count' _ nonzero =>
    cases DecRef.CountAt.unique count count'
    exact absurd rfl nonzero
  | persistent => exact ⟨rfl, rfl⟩

/-- Every character is below the bound of small natural numbers of the 64-bit runtime, so
`lean_box(c.toNat)` boxes it. -/
theorem toNat_lt_smallNatBound (c : Char) :
    c.toNat < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by
  rw [CertiLean.Runtime.smallNatBound_lean64]
  exact Nat.lt_trans (UInt32.toNat_lt c.val) (by decide)

/-- **The result of every `lean_string_data` call holds its list.** Over a base interface without
a `lean_string_data` call, for every string object `text` and every memory, the result of every
call of `lean_string_data` on it holds `stringDataChars text` by `Encoding.list Encoding.char` in
the final memory, whichever the release. -/
theorem holds_of_externalCall {base : Runtime.Interface} (layer : Layer base)
    (projectionIds : ProjectionHeaderClight.Identifiers) {block : Block}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} {text : String}
    (string : stringRep.holds memory text (.pointer block Offset.zero))
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds finalMemory
      (stringDataChars text) result := by
  obtain ⟨released, -, rfl, rfl⟩ := eq_of_externalCall layer string call
  exact Encoding.list_holds_ofList projectionIds Char.toNat (fun _ _ h => Char.toNat_inj.mp h)
    (stringDataChars text) (fun c _ => toNat_lt_smallNatBound c) released

/-- **Below `2 ^ 32` characters the result holds `text.toList`.** Over a base interface without a
`lean_string_data` call, for every string object `text` of fewer than `2 ^ 32` characters and
every memory, the result of every call of `lean_string_data` on it holds `text.toList`. -/
theorem holds_of_externalCall_of_lt {base : Runtime.Interface} (layer : Layer base)
    (projectionIds : ProjectionHeaderClight.Identifiers) {block : Block}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} {text : String}
    (string : stringRep.holds memory text (.pointer block Offset.zero))
    (bound : text.length < 2 ^ 32)
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds finalMemory text.toList
      result :=
  stringDataChars_of_lt bound ▸ holds_of_externalCall layer projectionIds string call

/-- **`lean_mark_persistent` keeps the result of `lean_string_data`.** Every run of the walk of
`lean_mark_persistent`, from every worklist, from the final memory of every call of
`lean_string_data` on a string object `text`, keeps the result holding `stringDataChars text`. -/
theorem holds_of_externalCall_markPersistentMemoryRun {base : Runtime.Interface}
    (layer : Layer base) (projectionIds : ProjectionHeaderClight.Identifiers) {block : Block}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} {text : String}
    (string : stringRep.holds memory text (.pointer block Offset.zero))
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory)
    {input : Clight.ProgramInput} {worklist worklist' : List Value} {later : Memory.State}
    (run : MarkPersistentMemoryRun input worklist finalMemory worklist' later) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds later (stringDataChars text)
      result :=
  MemRep.image_holds_markPersistentMemoryRun
    (fun n => Encoding.listImage_fieldsFit _ (fun _ n => by cases n <;> trivial) n
      (stringDataChars text)) run
    (holds_of_externalCall layer projectionIds string call)

/-- **On a persistent string with a nonempty list the result is fresh.** Over a base interface
without a `lean_string_data` call, for every string object `text` of count 0 whose
`stringDataChars text` is not empty and every memory, the result of every call of
`lean_string_data` on it is a fresh list `stringDataChars text` from the memory of the call
(`MemRep.Fresh`), and the final memory keeps every block of that memory. -/
theorem fresh_of_externalCall_persistent {base : Runtime.Interface} (layer : Layer base)
    (projectionIds : ProjectionHeaderClight.Identifiers) {block : Block}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} {text : String}
    (string : stringRep.holds memory text (.pointer block Offset.zero))
    (count : DecRef.CountAt memory block Offset.zero 0) (nonempty : stringDataChars text ≠ [])
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).Fresh memory finalMemory
        (stringDataChars text) result ∧
      memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨rfl, rfl⟩ := eq_of_externalCall_persistent layer string count call
  exact ⟨Encoding.list_fresh_ofList projectionIds Char.toNat (fun _ _ h => Char.toNat_inj.mp h)
    (stringDataChars text) nonempty (fun c _ => toNat_lt_smallNatBound c) memory,
    HeapImage.preservesExistingBlocks_target _ memory⟩

/-- **On a persistent nonempty string below `2 ^ 32` characters the result is a fresh
`text.toList`.** Over a base interface without a `lean_string_data` call, for every nonempty
string object `text` of count 0 and fewer than `2 ^ 32` characters and every memory, the result
of every call of `lean_string_data` on it is a fresh list `text.toList` from the memory of the
call, and the final memory keeps every block of that memory. -/
theorem fresh_of_externalCall_persistent_of_lt {base : Runtime.Interface} (layer : Layer base)
    (projectionIds : ProjectionHeaderClight.Identifiers) {block : Block}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} {text : String}
    (string : stringRep.holds memory text (.pointer block Offset.zero))
    (count : DecRef.CountAt memory block Offset.zero 0) (nonempty : text ≠ "")
    (bound : text.length < 2 ^ 32)
    (call : (extend base).externalCall (stringDataExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).Fresh memory finalMemory
        text.toList result ∧
      memory.PreservesExistingBlocks finalMemory :=
  stringDataChars_of_lt bound ▸ fresh_of_externalCall_persistent layer projectionIds string count
    (stringDataChars_of_lt bound ▸ fun empty => nonempty (String.toList_eq_nil_iff.mp empty)) call

end CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer
