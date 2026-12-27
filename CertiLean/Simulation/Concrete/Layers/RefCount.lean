/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.Union
public import CertiLean.Simulation.Concrete.RefCount

/-!
# Operational runtime layer for reference-count increments, decrements and the cold release

The Clight1 header gives `lean_inc`, `lean_inc_ref`, `lean_inc_n`,
`lean_inc_ref_n`, `lean_dec`, `lean_dec_ref`, `lean_dec_ref_cold` and `lean_del_object` no
bodies, so in the concrete CompCert 3.18 model each call is an `EF_external` transition.  This layer
states those transitions through the `Int32` count model of
`CertiLean.Runtime.RcModel`, so that refinement of the count model is the
rule itself:

* a heap increment by `n` reads the count `rc` at byte 0 and either stores
  `RcModel.incRefN rc n` there, or leaves memory unchanged when
  `RcModel.incRefN rc n = rc` (persistent and stuck counts, which the C does
  not write);
* `lean_inc` and `lean_inc_n` on a tagged scalar word leave memory unchanged;
* an amount above `LEAN_RC_INC_MAX` (`lean.h:699`) takes `lean_inc_ref_huge_n`
  (`lean.h:711`, called at `lean.h:719-722`), which `RcModel.incRefN` models by
  `RcModel.incRefHugeN`, so the heap increment rule covers it; it is not an
  external of the generated program;
* `lean_dec_ref` (`lean.h:741-747`) has the effect `DecRefRuntimeLayer.Release`:
  above a count of 1 it stores the count minus 1, at a nonzero count of at
  most 1 it is `lean_dec_ref_cold` (`ColdRelease`), and at count 0 (a
  persistent object) it leaves memory unchanged; `lean_dec` (`lean.h:750`) on a
  tagged scalar word leaves memory unchanged and on an object is
  `lean_dec_ref`; `lean_dec_ref` on a tagged scalar word has no rule (the C
  reads its count); on a count that a drop keeps (`RcModel.decRef rc = some rc'`)
  the effect is the store of `rc'`, or no write when `rc' = rc`
  (`Release.of_decRef`, `exists_release_of_decRef`);
* `lean_del_object` (`lean.h:611-615`) on a tagged scalar word leaves memory
  unchanged, and on a constructor is `lean_free_object`, which frees the block
  without reading a field (`ConstructorFree`);
* `lean_dec_ref_cold` is `ColdRelease`, the Lean 4.37 `object.cpp` release
  under the worklist condition (below): a never-freed count is kept, a thread-shared count is incremented
  atomically, and a count that reaches zero runs the deletion loop
  (`Cascade`), which applies `lean_del_core` to the most recent block of the
  worklist until it is empty.  On a constructor (`ConstructorRelease`)
  `lean_del_core` runs `dec` (`FieldDrop`) on each object field in order,
  which decrements a shared field, pushes a field whose count reaches zero,
  and skips scalars and never-freed fields, and then frees the block; on a
  closure (`ClosureRelease`) it runs the same `dec` on each fixed argument in
  order and frees the block; on an array (`ArrayRelease`) it runs the same `dec` on each
  element in order and frees the block; on a thunk or a reference (`CellRelease`) it runs the
  same `dec` on each of its words that is not null, the closure of a thunk before its value, and
  frees the block; on a big number (`MpzRelease`) it releases the
  limbs, which lie outside the Clight memory, and frees the block; on a string or a scalar
  array (`ScalarRelease`) it frees the block; on an external object whose class is plain
  (`PlainClass`: a file or a lock) it closes the C object, which lies outside the Clight memory, and
  frees the block (`ScalarRelease`). A string, an array and a scalar array are freed with
  `mi_free_size`, whose size the C computes from the capacity word of the object, so their rules
  ask that the word is there and that the block has this size, and the rule of an external object
  asks that its class word names a plain class (`SizedBlock`).

The worklist links that `set_next` writes into header bytes 0..5 of a
pushed block, and the count write of a thread-shared `-1` root, land in
blocks that the loop frees, and `ColdRelease` does not write them
(`set_next` packs a pointer into an integer with `|`, which has no CompCert
value).  Instead every field drop carries the worklist condition
`fieldFresh`: no object field of a block the loop frees names that block or
a block already on the worklist, whose headers hold a link in the C.  Under
it the C reads a link only to pop the worklist, never as a count or a header
field: `Layers/RefCountLinked.lean` states the loop with its links
(`LinkedColdRelease`: a push stores the address of the worklist head into
header bytes 0..5, the pop decodes the next block from the stored link, and
`mi_free` releases the block up to the size word of `malloc`), proves that each of
its runs is a `ColdRelease` run whose final memory has the same permissions
and frontier and differs only in header bytes 0..5 of blocks it leaves
without permission (`LinkedColdRelease.coldRelease`), and conversely that
each `ColdRelease` run from a memory whose blocks with a readable count have
writable 8-byte headers, sizes of at least 8 and addresses below `2 ^ 48` is
such a run (`ColdRelease.linked`, `Layers/RefCountLinkReady.lean`).  The
condition holds on heaps whose counts are sufficient for every pushed child,
and `GeneratedFunctionStateRelation.exists_fieldDrops` derives it from
the source heap relation (distinct source objects have distinct blocks) for
the releases of generated code.  On an undercounted heap it fails and the
layer has no transition: for a root of count 1 with fields `[B, C, C]`, `B`
of count 1, `C` of count -1 (thread-shared), both with only tagged fields,
the C pushes `B`, increments `C` to 0 and pushes it, storing the link to `B`
in `C`'s header, and the second `C` field then decrements the low word of
that link as `C`'s count,
corrupting the worklist; that field names the queued `C`, so it is not
`fieldFresh` and no `FieldDrops` covers the root.

Increments are total: on the inline path Lean 4.37 `lean_internal_add_rc` adds in unsigned
arithmetic (`lean.h:408-422`), so a single-threaded count past `INT_MAX` wraps to a word in
`[INT_MIN, INT_MIN + LEAN_RC_INC_MAX)`, inside the sticky range at or below `LEAN_RC_STICKY`
(`lean.h:671`), and `IncrementMemory` stores that word (`RcModel.incRefN`) for every count.
These cases stay outside the layer, so a release that reaches one of them has no transition:

* `lean_del_core` on a task (`m_tag` 252): `deactivate_task` drops the value of a finished task
  and frees the task. Without a task manager it does so directly; otherwise the task manager does it
  under its lock, and cancels a task without a value, which the thread that runs it frees later;
* `lean_del_core` on a promise (`m_tag` 244): `deactivate_promise` resolves it, which lets the
  tasks that wait for it run;
* `lean_del_core` on an external object (`m_tag` 254): it calls the finalizer of its class, a
  foreign C function;
* `lean_del_object` on an object other than a constructor (`ConstructorFree`).

`coldRelease?` computes a `ColdRelease` transition on a concrete memory and the blocks it frees
in order (`coldRelease?_sound`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-- The external payload of a one-argument `void` runtime function. -/
def unaryExternal (context : ToClight.Context) (name : String) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature [RuntimeHeaderClight.objectPointerType context]
      .void Clight.defaultCallingConvention)

/-- The external payload of a `void (lean_object *, size_t)` runtime function. -/
def countedExternal (context : ToClight.Context) (name : String) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature
      [RuntimeHeaderClight.objectPointerType context,
        InitializationHeaderClight.sizeType context]
      .void Clight.defaultCallingConvention)

/--
The memory effect of `lean_inc_ref_n(o, n)` on the object at `block`: the
count `rc` at byte 0 becomes `RcModel.incRefN rc n`, either by a store or,
when the count does not change, by leaving memory as it is.  Every count has
an effect: a single-threaded count past `INT_MAX` wraps into the sticky range,
as the unsigned addition of `lean_internal_add_rc` does.
-/
def IncrementMemory (memory : Memory.State) (block : Block) (n : USize)
    (finalMemory : Memory.State) : Prop :=
  ∃ rc : Int32,
    DecRef.CountAt memory block Offset.zero rc ∧
      (memory.store .int32 block 0 (.int (RcModel.incRefN rc n).toUInt32) =
          some finalMemory ∨
        (RcModel.incRefN rc n = rc ∧ finalMemory = memory))

/--
`dec(c, todo)` of Lean 4.37 `object.cpp`, which `lean_del_core` runs on each object field word
`c` with the deletion worklist `todo` (most recent block first), from `memory` to `later` and
`laterTodo`:

* `scalar`: a tagged scalar word (odd) is skipped;
* `shared`: a count `rc > 1`, stated `¬ rc ≤ 1` (`FieldDrop.shared_of_lt` is the rule with
  `1 < rc`), becomes `rc - 1` (`lean_internal_sub_rc`);
* `last`: a count of 1 pushes the block;
* `neverFreed`: a count that is neither above 1 nor 1 and, read as unsigned, is at most
  `LEAN_RC_STICKY_DROP` (zero and the sticky counts, `lean_is_never_freed`) is skipped;
* `threaded`: any other count but `-1`, a live thread-shared one, becomes `rc + 1`
  (`atomic_fetch_add`);
* `threadedLast`: a thread-shared count of `-1`, the last reference, pushes the block.

A push links the worklist through header bytes 0..5 of the pushed block (`set_next`), after the count
0 that `atomic_fetch_add` leaves there when it was `-1`; those bytes are not written here, since the
block is freed before the loop ends.  `FieldDrops` runs
the rule only on a `fieldFresh` field (the worklist condition), so it never reads the count of a
block whose header holds a link; `LinkedFieldDrop` is the rule with the links, and
`LinkedFieldDrop.simulate` proves the two agree.
-/
inductive FieldDrop (memory : Memory.State) (todo : List Block) :
    Value → Memory.State → List Block → Prop
  | scalar {word : UInt64} (odd : word % 2 = 1) :
      FieldDrop memory todo (.long word) memory todo
  | shared {block : Block} {rc : Int32} {later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (above : ¬ rc ≤ 1)
      (store : memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some later) :
      FieldDrop memory todo (.pointer block Offset.zero) later todo
  | last {block : Block}
      (count : DecRef.CountAt memory block Offset.zero 1) :
      FieldDrop memory todo (.pointer block Offset.zero) memory (block :: todo)
  | neverFreed {block : Block} {rc : Int32}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (notAbove : ¬ 1 < rc)
      (notOne : rc ≠ 1)
      (frozen : rc.toUInt32 ≤ RcModel.LEAN_RC_STICKY_DROP.toUInt32) :
      FieldDrop memory todo (.pointer block Offset.zero) memory todo
  | threaded {block : Block} {rc : Int32} {later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (notAbove : ¬ 1 < rc)
      (notOne : rc ≠ 1)
      (live : RcModel.LEAN_RC_STICKY_DROP.toUInt32 < rc.toUInt32)
      (notLast : rc ≠ -1)
      (store : memory.store .int32 block 0 (.int (rc + 1).toUInt32) = some later) :
      FieldDrop memory todo (.pointer block Offset.zero) later todo
  | threadedLast {block : Block}
      (count : DecRef.CountAt memory block Offset.zero (-1)) :
      FieldDrop memory todo (.pointer block Offset.zero) memory (block :: todo)

/--
The old statement of the constructor `FieldDrop.shared`, with the hypothesis `1 < rc`
(`Int32.not_le`): a count `rc > 1` becomes `rc - 1`. The constructor states `¬ rc ≤ 1`, not
the equation `BitVec.slt (1 : Int32).toBitVec rc.toBitVec = true` that `1 < rc` unfolds to.
-/
theorem FieldDrop.shared_of_lt {memory : Memory.State} {todo : List Block} {block : Block}
    {rc : Int32} {later : Memory.State}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (above : 1 < rc)
    (store : memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some later) :
    FieldDrop memory todo (.pointer block Offset.zero) later todo :=
  .shared count (Int32.not_le.mpr above) store

/--
The worklist condition on `dec(c, todo)` while `lean_del_core` frees the constructor at
`block`: a pointer field word `c` names neither `block` nor a block already on the worklist
`todo`. In the C both of those hold a worklist link (or, for a thread-shared root, the count
0) in header bytes 0..5, not their count, so `dec` would read the link as the count; on a
heap whose counts are sufficient no other reference to such a block remains. Scalar words
always satisfy it.
-/
def fieldFresh (block : Block) (todo : List Block) : Value → Bool
  | .pointer target _ => target != block && !todo.contains target
  | _ => true

/-- `fieldFresh` on a pointer field: the field names neither the block nor a queued block. -/
theorem fieldFresh_pointer {block target : Block} {todo : List Block} {offset : Offset} :
    fieldFresh block todo (.pointer target offset) = true ↔ target ≠ block ∧ target ∉ todo := by
  simp [fieldFresh]

/--
`FieldDrops block index count memory todo later laterTodo`: `dec` on the `count` object fields
of the constructor at `block` from field `index` on, in order, each read as the 8-byte word at
byte `8 + 8 * index` of the memory left by the previous one, and each `fieldFresh` for the
worklist it runs with (the worklist condition).
-/
inductive FieldDrops (block : Block) :
    Nat → Nat → Memory.State → List Block → Memory.State → List Block → Prop
  | done {index : Nat} {memory : Memory.State} {todo : List Block} :
      FieldDrops block index 0 memory todo memory todo
  | next {index count : Nat} {memory middle later : Memory.State}
      {todo middleTodo laterTodo : List Block} {field : Value}
      (read : memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some field)
      (fresh : fieldFresh block todo field = true)
      (drop : FieldDrop memory todo field middle middleTodo)
      (rest : FieldDrops block (index + 1) count middle middleTodo later laterTodo) :
      FieldDrops block index (count + 1) memory todo later laterTodo

/-- `dec` on a `fieldFresh` word writes at most the count of another block, so it keeps the contents
and the permissions of `block`. -/
theorem FieldDrop.agreesAt {block : Block} {memory later : Memory.State}
    {todo laterTodo : List Block} {field : Value} (fresh : fieldFresh block todo field = true)
    (drop : FieldDrop memory todo field later laterTodo) : memory.AgreesAt later block := by
  cases drop with
  | scalar | last | neverFreed | threadedLast => exact Memory.State.AgreesAt.refl _ _
  | shared _ _ store | threaded _ _ _ _ _ store =>
      exact Memory.State.store_agreesAt_of_ne (fieldFresh_pointer.mp fresh).1.symm store

/-- The drops of the words of `block` keep its contents and permissions. -/
theorem FieldDrops.agreesAt {block : Block} {index count : Nat} {memory later : Memory.State}
    {todo laterTodo : List Block}
    (drops : FieldDrops block index count memory todo later laterTodo) :
    memory.AgreesAt later block := by
  induction drops with
  | done => exact Memory.State.AgreesAt.refl _ _
  | next _ fresh drop _ rest => exact (drop.agreesAt fresh).trans rest

/--
`lean_del_core` of Lean 4.37 `object.cpp` on a constructor block (`m_tag ≤ LeanMaxCtorTag`,
which is 243 in `lean.h`, `RuntimeLimits.lean64.maxCtorTag`), with the worklist `todo`: `dec`
on each of its `m_other` object fields in order, then `lean_free_small_object`, which frees the
block.  The field count `objectFields` is the value of the 8-bit `m_other` field, which
`otherFit` (below `UInt32.size`) singles out among the numbers that `UInt32.ofNat` sends to the
value read, so that the rule is functional (`RefCountRuntimeLayer.ColdRelease.functional`).  The
block is freed by CompCert's `free` (`Memory.State.mallocFree`, `extcall_free_sem`): it reads the
size word at byte `-8` that `malloc` stored, below the header, which the `set_next` links do not
write.  Big numbers are released by `MpzRelease`, closures by `ClosureRelease`, strings and
scalar arrays by `ScalarRelease`, arrays by `ArrayRelease` and thunks and references by
`CellRelease`, and external objects of a plain class by `ScalarRelease`; objects of the other kinds
(tasks, promises at tag 244, external objects of other classes) have no rule.
-/
inductive ConstructorRelease (memory : Memory.State) (block : Block) (todo : List Block) :
    Memory.State → List Block → Prop
  | intro {tag objectFields : Nat} {dropped finalMemory : Memory.State}
      {laterTodo : List Block}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat tag)))
      (tagFit : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (otherRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8)
          (.int (UInt32.ofNat objectFields)))
      (otherFit : objectFields < UInt32.size)
      (drops : FieldDrops block 0 objectFields memory todo dropped laterTodo)
      (freed : dropped.mallocFree block = some finalMemory) :
      ConstructorRelease memory block todo finalMemory laterTodo

/--
`lean_del_core` of Lean 4.37 `object.cpp` on a big number (`m_tag` is `LeanMPZ`, 250,
`SpecialTag.encode .mpz`): the machine code of the 4.37 `libleanrt.a` sends `m_tag` 250 to
`lean_del_core_other`, whose entry for it runs `mpz::~mpz` on the value at byte 8, which
releases the GMP limbs, then `mi_free` on the block, and returns the worklist unchanged (a big
number names no object). The limbs lie outside the Clight memory (no Clight block holds them),
so the rule frees the block by CompCert's `free` (`Memory.State.mallocFree`) and reads no field.
-/
inductive MpzRelease (memory : Memory.State) (block : Block) : Memory.State → Prop
  | intro {finalMemory : Memory.State}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode .mpz))))
      (freed : memory.mallocFree block = some finalMemory) :
      MpzRelease memory block finalMemory

/--
The word `m_class` at byte 8 of an external object of the class `cls` (`lean_external_object`,
`lean.h:361-364`): a pointer to the record that `lean_register_external_class`
(`object.cpp:2965`) allocated for the class. No generated code reads the record.
-/
def classWord (cls : Nat) : Value :=
  .pointer (FrontendHelpers.positiveAdvance .one cls) Offset.zero

/-- The class that a word `m_class` names, 0 for a word that names none. -/
def classOf : Value → Nat
  | .pointer block _ => block.toNat - 1
  | _ => 0

/-- A class word names its class. -/
theorem classOf_classWord (cls : Nat) : classOf (classWord cls) = cls := by
  simp only [classOf, classWord, FrontendHelpers.positiveAdvance_toNat, Clight.Positive.toNat]
  omega

/--
`SizedBlock kind memory block`: what `lean_del_core` of Lean 4.37 `object.cpp` reads to free an
object of the special kind `kind` at `block`. For a string, an array and a scalar array it is the
size that the C passes to `mi_free_size`: it can be read from the
block, and it is the size of the block, the word at byte `-8` that `malloc` stored. The C computes
the size in the 64-bit arithmetic of `size_t`:

* a string: `32 + capacity` (`lean_string_byte_size`, `lean.h:1442`;
  `lean_del_core_other.s:a73c-a740`);
* an array: `24 + 8 * capacity` (`lean_array_byte_size`, `lean.h:1042`; `a825-a829`);
* a scalar array: `24 + bytes * capacity` (`lean_sarray_byte_size`, `lean.h:1255`; `a856-a862`),
  where `bytes`, the size of an element, is the 8-bit field `m_other` without the linearity mark at
  its top bit.

The capacity is the 64-bit word at byte 16 of the block. A block of 16 bytes has no such word, and
the C would read behind its end: the condition excludes it.

For an external object it is the class: the C calls `m_class->m_finalize(m_data)`, so the word at
byte 8 names a plain class (`PlainClass`), whose finalizer touches no block of the memory.

It asks nothing of an object of another kind: `mi_free_size` gets the size of a closure from
`m_num_fixed`, which `ClosureRelease` reads, and the other kinds are freed by `mi_free`, which takes
no size.
-/
def SizedBlock (kind : SpecialTag) (memory : Memory.State) (block : Block) : Prop :=
  match kind with
  | .string => ∃ capacity : UInt64, memory.load .int64 block 16 = some (.long capacity) ∧
      memory.load .int64 block (-8) = some (.long (32 + capacity))
  | .array => ∃ capacity : UInt64, memory.load .int64 block 16 = some (.long capacity) ∧
      memory.load .int64 block (-8) = some (.long (24 + 8 * capacity))
  | .scalarArray => ∃ (other : UInt32) (capacity : UInt64),
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) (.int other) ∧
        memory.load .int64 block 16 = some (.long capacity) ∧
          memory.load .int64 block (-8) =
            some (.long (24 + (other &&& 0x7f).toUInt64 * capacity))
  | .external => ∃ cls, PlainClass cls ∧ memory.load .int64 block 8 = some (classWord cls)
  | _ => True

/-- `SizedBlock` reads the size word, the capacity word of a string, an array or a scalar array, the
field `m_other` of a scalar array and the class word of an external object, so it holds in every
memory that keeps these reads. -/
theorem SizedBlock.of_eq {kind : SpecialTag} {memory later : Memory.State} {block : Block}
    (other : kind = .scalarArray → ∀ bits : UInt32,
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) (.int bits) →
        Memory.dereference ProjectionHeaderClight.signedIntType later block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) (.int bits))
    (capacity : kind = .string ∨ kind = .array ∨ kind = .scalarArray →
      later.load .int64 block 16 = memory.load .int64 block 16)
    (cls : kind = .external → later.load .int64 block 8 = memory.load .int64 block 8)
    (size : later.load .int64 block (-8) = memory.load .int64 block (-8))
    (sized : SizedBlock kind memory block) : SizedBlock kind later block := by
  cases kind with
  | external =>
      obtain ⟨name, plain, read⟩ := sized
      exact ⟨name, plain, (cls rfl).trans read⟩
  | string | array =>
      obtain ⟨words, capacityRead, sizeRead⟩ := sized
      exact ⟨words, (capacity (by simp)).trans capacityRead, size.trans sizeRead⟩
  | scalarArray =>
      obtain ⟨bits, words, otherRead, capacityRead, sizeRead⟩ := sized
      exact ⟨bits, words, other rfl bits otherRead, (capacity (by simp)).trans capacityRead,
        size.trans sizeRead⟩
  | _ => trivial

/-- A change that keeps the contents and the permissions of the block keeps `SizedBlock`. -/
theorem SizedBlock.of_agreesAt {kind : SpecialTag} {memory later : Memory.State} {block : Block}
    (agreement : memory.AgreesAt later block) (sized : SizedBlock kind memory block) :
    SizedBlock kind later block :=
  sized.of_eq
    (fun _ _ read => by
      unfold Memory.dereference at read ⊢
      rwa [← agreement.dereferenceLocation])
    (fun _ => (agreement.load _ _).symm) (fun _ => (agreement.load _ _).symm)
    (agreement.load _ _).symm

/--
`lean_del_core` of Lean 4.37 `object.cpp` on a string (`m_tag` is `LeanString`, 249,
`SpecialTag.encode .string`) or a scalar array (`m_tag` is `LeanScalarArray`, 248,
`SpecialTag.encode .scalarArray`): the machine code of the 4.37 `libleanrt.a` sends these tags to
`lean_del_core_other`, whose jump table entries for them (`lean_del_core_other.s:a73c-a744` for a
string, `a856-a866` for a scalar array) compute the size of the block from its capacity word
(`sized`) and call `mi_free_size` on the block (`a8d3`), and return the worklist unchanged (such an
object names no object). An external object (`m_tag` is `LeanExternal`, 254,
`SpecialTag.encode .external`) of a plain class (`sized`) is the same: `object.cpp:426-429` calls the
finalizer of the class, which closes a C object outside the Clight memory and touches no block of it
(`PlainClass`), and then `lean_free_small_object` on the block. The rule frees the block by
CompCert's `free` (`Memory.State.mallocFree`).
-/
inductive ScalarRelease (memory : Memory.State) (block : Block) : Memory.State → Prop
  | intro {kind : SpecialTag} {finalMemory : Memory.State}
      (scalarKind : kind = .string ∨ kind = .scalarArray ∨ kind = .external)
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode kind))))
      (sized : SizedBlock kind memory block)
      (freed : memory.mallocFree block = some finalMemory) :
      ScalarRelease memory block finalMemory

/--
`lean_del_core` of Lean 4.37 `object.cpp` on a closure (`m_tag` is `LeanClosure`, 245,
`SpecialTag.encode .closure`), with the worklist `todo`: the machine code of the 4.37
`libleanrt.a` sends `m_tag` 245 to `lean_del_core_other`, whose jump table entry for it
(`lean_del_core_other.s:a749-a7a7`) reads the 16-bit `m_num_fixed` at byte 18, runs `dec` on each
of the `m_num_fixed` fixed arguments `m_objs[i]` at byte `24 + 8 * i` in order (the `dec` of a
constructor field, `FieldDrop`: these are the 8-byte words from word 3 on, so `FieldDrops` from
index 2), then (`a8c0-a8d3`) calls `mi_free_size`, which releases the block as CompCert's `free`
does (`Memory.State.mallocFree`), and returns the new worklist head. The function pointer at
byte 8 and the arity at byte 16 are not read.
-/
inductive ClosureRelease (memory : Memory.State) (block : Block) (todo : List Block) :
    Memory.State → List Block → Prop
  | intro {fixed : Nat} {dropped finalMemory : Memory.State} {laterTodo : List Block}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode .closure))))
      (fixedRead : memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat fixed)))
      (fixedFit : fixed < UInt32.size)
      (drops : FieldDrops block 2 fixed memory todo dropped laterTodo)
      (freed : dropped.mallocFree block = some finalMemory) :
      ClosureRelease memory block todo finalMemory laterTodo

/--
`lean_del_core` of Lean 4.37 `object.cpp` on an array (`m_tag` is `LeanArray`, 246,
`SpecialTag.encode .array`), with the worklist `todo`: the machine code of the 4.37 `libleanrt.a`
sends `m_tag` 246 to `lean_del_core_other`, whose jump table entry for it
(`lean_del_core_other.s:a7c5-a831`) reads `m_size`, the 64-bit word at byte 8, runs `dec` on each
of the `m_size` elements `m_data[i]` at byte `24 + 8 * i` in order (the `dec` of a constructor
field, `FieldDrop`, with the same pushes: the 8-byte words from word 3 on, so `FieldDrops` from
index 2), then (`a825-a831`) computes the size of the block from the capacity word (`sized`, in the
memory after the drops) and calls `mi_free_size` (`a8d3`), which releases the block as CompCert's
`free` does (`Memory.State.mallocFree`), and returns the new worklist head.
-/
inductive ArrayRelease (memory : Memory.State) (block : Block) (todo : List Block) :
    Memory.State → List Block → Prop
  | intro {size : UInt64} {dropped finalMemory : Memory.State} {laterTodo : List Block}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode .array))))
      (sizeRead : memory.load .int64 block 8 = some (.long size))
      (drops : FieldDrops block 2 size.toNat memory todo dropped laterTodo)
      (sized : SizedBlock .array dropped block)
      (freed : dropped.mallocFree block = some finalMemory) :
      ArrayRelease memory block todo finalMemory laterTodo

/--
`NullableDrops block words memory todo later laterTodo`: `if (object * c = word) dec(c, todo);`
for each word of the list `words`, in order. The word with index `index` is the 8-byte word at byte
`8 + 8 * index` of `block`, read in the memory left by the previous one. A null word (`null`) is
skipped, and on any other word (`drop`) `dec` runs as on one object field, under the worklist
condition (`FieldDrops` with count 1). `FieldDrops` has no step on a null word
(`FieldDrops.not_null`), so the two cases exclude each other.
-/
inductive NullableDrops (block : Block) :
    List Nat → Memory.State → List Block → Memory.State → List Block → Prop
  | done {memory : Memory.State} {todo : List Block} :
      NullableDrops block [] memory todo memory todo
  | null {index : Nat} {words : List Nat} {memory later : Memory.State}
      {todo laterTodo : List Block}
      (read : memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.long 0))
      (rest : NullableDrops block words memory todo later laterTodo) :
      NullableDrops block (index :: words) memory todo later laterTodo
  | drop {index : Nat} {words : List Nat} {memory middle later : Memory.State}
      {todo middleTodo laterTodo : List Block}
      (first : FieldDrops block index 1 memory todo middle middleTodo)
      (rest : NullableDrops block words middle middleTodo later laterTodo) :
      NullableDrops block (index :: words) memory todo later laterTodo

/-- `dec` has no step on a null word: 0 is not a tagged scalar and not a pointer. -/
theorem FieldDrops.not_null {block : Block} {index count : Nat} {memory later : Memory.State}
    {todo laterTodo : List Block}
    (drops : FieldDrops block index (count + 1) memory todo later laterTodo) :
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) ≠ some (.long 0) := by
  intro null
  cases drops with
  | next read _ drop _ =>
    cases Option.some.inj (null.symm.trans read)
    cases drop with
    | scalar odd => exact absurd odd (by decide)

/--
The words that `lean_del_core` drops unless they are null, in its order, for the two kinds of
objects that hold their children in such words: for a thunk its closure `m_closure` (byte 16, the
word 1 after the header) and then its value `m_value` (byte 8, the word 0); for a reference its
value `m_value` (byte 8). The other kinds have none.
-/
def nullableWords : SpecialTag → Option (List Nat)
  | .thunk => some [1, 0]
  | .ref => some [0]
  | _ => none

/--
`lean_del_core` of Lean 4.37 `object.cpp` on a thunk (`m_tag` is `LeanThunk`, 251,
`SpecialTag.encode .thunk`) or a reference (`m_tag` is `LeanRef`, 253, `SpecialTag.encode .ref`),
with the worklist `todo`: the machine code of the 4.37 `libleanrt.a` sends these tags to
`lean_del_core_other`, whose jump table entries for them (`lean_del_core_other.s:a868-a8a5` for a
thunk, `a70c-a728` for a reference) load the closure word at byte 16 (a thunk) and then the value
word at byte 8 (both kinds), skip a null word, run `dec` on any other one (the `dec` of a
constructor field, `FieldDrop`, with the same pushes), then call `mi_free` on the block (`a904`),
which releases it as CompCert's `free` does (`Memory.State.mallocFree`), and return the new worklist
head. The words and their order are `nullableWords`.
-/
inductive CellRelease (memory : Memory.State) (block : Block) (todo : List Block) :
    Memory.State → List Block → Prop
  | intro {kind : SpecialTag} {words : List Nat} {dropped finalMemory : Memory.State}
      {laterTodo : List Block}
      (cell : nullableWords kind = some words)
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode kind))))
      (drops : NullableDrops block words memory todo dropped laterTodo)
      (freed : dropped.mallocFree block = some finalMemory) :
      CellRelease memory block todo finalMemory laterTodo

/--
The deletion loop of `lean_dec_ref_cold`: `lean_del_core` on the most recent block of the
worklist with the rest of the worklist, until the worklist is empty.

The rules do not write the worklist links. Under the worklist condition of `FieldDrops` (no
field names the block being freed or a block on the worklist, whose headers hold a link in the
C) every run of the C loop, which writes them (`LinkedCascade`), is a run of `Cascade`
(`LinkedCascade.simulate`).
-/
inductive Cascade : Memory.State → List Block → Memory.State → Prop
  | done {memory : Memory.State} : Cascade memory [] memory
  | next {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : ConstructorRelease memory block todo middle laterTodo)
      (rest : Cascade middle laterTodo finalMemory) :
      Cascade memory (block :: todo) finalMemory
  | mpz {memory middle finalMemory : Memory.State} {block : Block} {todo : List Block}
      (release : MpzRelease memory block middle)
      (rest : Cascade middle todo finalMemory) :
      Cascade memory (block :: todo) finalMemory
  | closure {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : ClosureRelease memory block todo middle laterTodo)
      (rest : Cascade middle laterTodo finalMemory) :
      Cascade memory (block :: todo) finalMemory
  | scalar {memory middle finalMemory : Memory.State} {block : Block} {todo : List Block}
      (release : ScalarRelease memory block middle)
      (rest : Cascade middle todo finalMemory) :
      Cascade memory (block :: todo) finalMemory
  | array {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : ArrayRelease memory block todo middle laterTodo)
      (rest : Cascade middle laterTodo finalMemory) :
      Cascade memory (block :: todo) finalMemory
  | cell {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : CellRelease memory block todo middle laterTodo)
      (rest : Cascade middle laterTodo finalMemory) :
      Cascade memory (block :: todo) finalMemory

/--
The memory effect of `lean_dec_ref_cold(o)` of Lean 4.37 `object.cpp` on the object at
`block`, whose count is `rc`:

* `retained`: `RcModel.decRefCold rc = some rc`, the count is never freed
  (`lean_is_never_freed`) and the C returns without writing;
* `counted`: the thread-shared count moves to `rc' ≠ rc` (`atomic_fetch_add`) and the object
  is kept;
* `released`: `RcModel.decRefCold rc = none` (a count of 1, or a thread-shared count of
  `-1`), and the deletion loop runs from the worklist `[block]` (`Cascade`), freeing every
  constructor, closure, array, thunk, reference, big number, scalar array and string whose count
  reaches zero.
  Every field drop satisfies the worklist condition `fieldFresh`, which fails on the undercounted
  heap of the module docstring.

The count write of the `-1` case and the worklist links land in blocks that the loop frees and
are not written. Every run of the C that writes them (`LinkedColdRelease`) is a run of this rule
whose final memory differs only in header bytes 0..5 of blocks without permission
(`LinkedColdRelease.coldRelease`), and from a memory that satisfies `LinkReady` over a set of
object blocks every run of this rule on a block of the set is such a run of the C
(`ColdRelease.linked`).
-/
inductive ColdRelease (memory : Memory.State) (block : Block) :
    Memory.State → Prop
  | retained
      {rc : Int32}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (cold : RcModel.decRefCold rc = some rc) :
      ColdRelease memory block memory
  | counted
      {rc rc' : Int32}
      {finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (cold : RcModel.decRefCold rc = some rc')
      (changed : rc' ≠ rc)
      (store :
        memory.store .int32 block 0 (.int rc'.toUInt32) = some finalMemory) :
      ColdRelease memory block finalMemory
  | released
      {rc : Int32}
      {finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (cold : RcModel.decRefCold rc = none)
      (cascade : Cascade memory [block] finalMemory) :
      ColdRelease memory block finalMemory

/--
The memory effect of `lean_free_object(o)` of Lean 4.37 `object.cpp` on a constructor at `block`,
which `lean_del_object(o)` (`lean.h:611-615`) calls on an object that is not a scalar: the tag
`m_tag` at bits 24..31 of the header word at byte 4 is at most `LeanMaxCtorTag` (243,
`RuntimeLimits.lean64.maxCtorTag`), and CompCert's `free` (`Memory.State.mallocFree`,
`extcall_free_sem`) frees the block with the size word that `malloc` stored at byte `-8`, without
reading a field.

For every tag outside 245..250 the machine code of `lean_free_object` in the 4.37 `libleanrt.a`
(offset `440`) tail-calls `mi_free(o)`, which is
`lean_free_small_object` (`lean.h:594-603`), the release of the whole allocation. Objects of the
other kinds (promises at tag 244, closures, arrays, scalar arrays, strings, big numbers, thunks,
tasks, references, external objects) have no rule.
-/
inductive ConstructorFree (memory : Memory.State) (block : Block) : Memory.State → Prop
  | intro {tag : Nat} {finalMemory : Memory.State}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat tag)))
      (tagFit : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (freed : memory.mallocFree block = some finalMemory) :
      ConstructorFree memory block finalMemory

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/--
The memory effect of `lean_dec_ref(o)` (`lean.h:741-747` of Lean 4.37) on the
object at `block`, whose `m_rc` field holds `rc`:

* `decrement`: `rc > 1`, stated `¬ rc ≤ 1` (`Release.decrement_of_lt` is the rule with
  `1 < rc`), and `o->m_rc--` stores `rc - 1`;
* `cold`: `rc ≤ 1` and `rc ≠ 0`, and `lean_dec_ref_cold(o)` runs, with the
  effect `RefCountRuntimeLayer.ColdRelease`;
* `persistent`: `rc = 0` (a persistent object), and the body does nothing.
-/
inductive Release (memory : Memory.State) (block : Block) :
    Memory.State → Prop
  | decrement
      {rc : Int32}
      {finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (above : ¬ rc ≤ 1)
      (store :
        memory.store .int32 block 0 (.int (rc - 1).toUInt32) =
          some finalMemory) :
      Release memory block finalMemory
  | cold
      {rc : Int32}
      {finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (notAbove : ¬ 1 < rc)
      (nonzero : rc ≠ 0)
      (release : RefCountRuntimeLayer.ColdRelease memory block finalMemory) :
      Release memory block finalMemory
  | persistent
      (count : DecRef.CountAt memory block Offset.zero 0) :
      Release memory block memory

/--
The old statement of the constructor `Release.decrement`, with the hypothesis `1 < rc`
(`Int32.not_le`): `o->m_rc--` stores `rc - 1`. The constructor states `¬ rc ≤ 1`, as
`RefCountRuntimeLayer.FieldDrop.shared_of_lt` does.
-/
theorem Release.decrement_of_lt {memory : Memory.State} {block : Block} {rc : Int32}
    {finalMemory : Memory.State}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (above : 1 < rc)
    (store :
      memory.store .int32 block 0 (.int (rc - 1).toUInt32) =
        some finalMemory) :
    Release memory block finalMemory :=
  .decrement count (Int32.not_le.mpr above) store

/--
`lean_dec_ref` on an object whose `m_rc` field holds a count `rc` that a drop keeps
(`RcModel.decRef rc = some rc'`): when `rc' = rc` (the persistent count 0, or a count that
`lean_dec_ref_cold` keeps) it leaves the memory unchanged, and otherwise it stores `rc'` (`rc - 1`
above 1, the incremented thread-shared count in `lean_dec_ref_cold`).
-/
theorem Release.of_decRef {memory finalMemory : Memory.State} {block : Block} {rc rc' : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (dropped : RcModel.decRef rc = some rc')
    (effect :
      (rc' = rc ∧ finalMemory = memory) ∨
        (rc' ≠ rc ∧ memory.store .int32 block 0 (.int rc'.toUInt32) = some finalMemory)) :
    Release memory block finalMemory := by
  by_cases above : 1 < rc
  · rw [RcModel.decRef_of_one_lt above, Option.some.injEq] at dropped
    subst dropped
    rcases effect with ⟨same, -⟩ | ⟨-, stored⟩
    · have values := congrArg Int32.toInt same
      rw [RcModel.toInt_sub_one above] at values
      omega
    · exact .decrement_of_lt count above stored
  · by_cases zero : rc = 0
    · subst zero
      rw [RcModel.decRef_zero, Option.some.injEq] at dropped
      subst dropped
      rcases effect with ⟨-, rfl⟩ | ⟨different, -⟩
      · exact .persistent count
      · exact absurd rfl different
    · have cold : RcModel.decRefCold rc = some rc' := by
        have nonzeroBool : (rc != 0) = true := bne_iff_ne.mpr zero
        simpa only [RcModel.decRef, GT.gt, above, nonzeroBool, ↓reduceIte] using dropped
      rcases effect with ⟨rfl, rfl⟩ | ⟨different, stored⟩
      · exact .cold count above zero (.retained count cold)
      · exact .cold count above zero (.counted count cold different stored)

/--
`lean_dec_ref` on an object whose writable `m_rc` field holds a count `rc` that a drop keeps
(`RcModel.decRef rc = some rc'`) has an effect (`Release.of_decRef`): the store of `rc'`, or no
write when `rc' = rc`.
-/
theorem exists_release_of_decRef {memory : Memory.State} {block : Block} {rc rc' : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (writable : memory.validAccess .int32 block 0 .writable = true)
    (dropped : RcModel.decRef rc = some rc') :
    ∃ finalMemory,
      Release memory block finalMemory ∧
        (memory.store .int32 block 0 (.int rc'.toUInt32) = some finalMemory ∨
          (rc' = rc ∧ finalMemory = memory)) := by
  by_cases same : rc' = rc
  · exact ⟨memory, .of_decRef count dropped (.inl ⟨same, rfl⟩), .inr ⟨same, rfl⟩⟩
  · obtain ⟨finalMemory, stored⟩ := DecRef.store_some (.int rc'.toUInt32) writable
    exact ⟨finalMemory, .of_decRef count dropped (.inr ⟨same, stored⟩), .inl stored⟩

end CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-- The external payload of `void lean_dec_ref_known(lean_object *, unsigned)`. -/
def knownExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_dec_ref_known"
    (ToClight.externalSignature
      [RuntimeHeaderClight.objectPointerType context, RuntimeHeaderClight.uint32Type]
      .void Clight.defaultCallingConvention)

/--
`KnownDrops block index count memory finalMemory`: the loop of `lean_dec_ref_known` on an
exclusive object (`lean.h:878-881` of Lean 4.37), `lean_dec(lean_ctor_get(o, i))` on the `count`
object fields of the constructor at `block` from field `index` on, in order, each read as the
8-byte word at byte `8 + 8 * index` of the memory left by the previous one: a tagged scalar word
is skipped (`lean.h:750`), an object has the effect of `lean_dec_ref`
(`DecRefRuntimeLayer.Release`).
-/
inductive KnownDrops (block : Block) : Nat → Nat → Memory.State → Memory.State → Prop
  | done {index : Nat} {memory : Memory.State} : KnownDrops block index 0 memory memory
  | scalar {index count : Nat} {memory finalMemory : Memory.State} {word : UInt64}
      (read : memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.long word))
      (odd : word % 2 = 1)
      (rest : KnownDrops block (index + 1) count memory finalMemory) :
      KnownDrops block index (count + 1) memory finalMemory
  | heap {index count : Nat} {memory middle finalMemory : Memory.State} {target : Block}
      (read :
        memory.load .int64 block (Int.ofNat (8 + 8 * index)) =
          some (.pointer target Offset.zero))
      (release : DecRefRuntimeLayer.Release memory target middle)
      (rest : KnownDrops block (index + 1) count middle finalMemory) :
      KnownDrops block index (count + 1) memory finalMemory

/-- Concrete reference-count calls contributed by this runtime layer. -/
inductive Call (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | taggedInc
      {memory : Memory.State}
      {word : UInt64}
      (odd : word % 2 = 1) :
      Call base (unaryExternal LP64ClightContext.context "lean_inc")
        [.long word] memory base.emptyTrace .undefined memory
  | taggedIncN
      {memory : Memory.State}
      {word amount : UInt64}
      (odd : word % 2 = 1) :
      Call base (countedExternal LP64ClightContext.context "lean_inc_n")
        [.long word, .long amount] memory base.emptyTrace .undefined memory
  | heapInc
      {external : Clight.ExternalFunction}
      {memory finalMemory : Memory.State}
      {block : Block}
      (external_eq :
        external = unaryExternal LP64ClightContext.context "lean_inc" ∨
          external = unaryExternal LP64ClightContext.context "lean_inc_ref")
      (increment : IncrementMemory memory block 1 finalMemory) :
      Call base external [.pointer block Offset.zero] memory base.emptyTrace
        .undefined finalMemory
  | heapIncN
      {external : Clight.ExternalFunction}
      {memory finalMemory : Memory.State}
      {block : Block}
      {amount : UInt64}
      (external_eq :
        external = countedExternal LP64ClightContext.context "lean_inc_n" ∨
          external =
            countedExternal LP64ClightContext.context "lean_inc_ref_n")
      (increment : IncrementMemory memory block amount.toUSize finalMemory) :
      Call base external [.pointer block Offset.zero, .long amount] memory
        base.emptyTrace .undefined finalMemory
  | decRefCold
      {memory finalMemory : Memory.State}
      {block : Block}
      (release : ColdRelease memory block finalMemory) :
      Call base (unaryExternal LP64ClightContext.context "lean_dec_ref_cold")
        [.pointer block Offset.zero] memory base.emptyTrace .undefined
        finalMemory
  /-- `lean_del_object` on a tagged scalar word (`lean_is_scalar`, `lean.h:366`) does nothing
  (`lean.h:611-615`). -/
  | taggedDel
      {memory : Memory.State}
      {word : UInt64}
      (odd : word % 2 = 1) :
      Call base (unaryExternal LP64ClightContext.context "lean_del_object")
        [.long word] memory base.emptyTrace .undefined memory
  /-- `lean_del_object` on a constructor is `lean_free_object` (`ConstructorFree`). -/
  | heapDel
      {memory finalMemory : Memory.State}
      {block : Block}
      (free : ConstructorFree memory block finalMemory) :
      Call base (unaryExternal LP64ClightContext.context "lean_del_object")
        [.pointer block Offset.zero] memory base.emptyTrace .undefined
        finalMemory
  /-- `lean_dec` on a tagged scalar word (`lean_is_scalar`, `lean.h:366`) does nothing
  (`lean.h:750`). -/
  | taggedDec
      {memory : Memory.State}
      {word : UInt64}
      (odd : word % 2 = 1) :
      Call base (unaryExternal LP64ClightContext.context "lean_dec")
        [.long word] memory base.emptyTrace .undefined memory
  /-- `lean_dec` and `lean_dec_ref` on an object have the effect of `lean_dec_ref`
  (`DecRefRuntimeLayer.Release`, `lean.h:741-747,750`). -/
  | heapDec
      {external : Clight.ExternalFunction}
      {memory finalMemory : Memory.State}
      {block : Block}
      (external_eq :
        external = unaryExternal LP64ClightContext.context "lean_dec" ∨
          external = unaryExternal LP64ClightContext.context "lean_dec_ref")
      (release : DecRefRuntimeLayer.Release memory block finalMemory) :
      Call base external [.pointer block Offset.zero] memory base.emptyTrace
        .undefined finalMemory
  /-- `lean_dec_ref_known(o, n)` on an object that is not exclusive (its count is not 1,
  `lean_is_exclusive`, `lean.h:783-789`) is `lean_dec_ref(o)` (`lean.h:883-885`). -/
  | heapDecKnownShared
      {memory finalMemory : Memory.State}
      {block : Block}
      {objects : UInt32}
      {rc : Int32}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (notOne : rc ≠ 1)
      (release : DecRefRuntimeLayer.Release memory block finalMemory) :
      Call base (knownExternal LP64ClightContext.context)
        [.pointer block Offset.zero, .int objects] memory base.emptyTrace .undefined finalMemory
  /-- `lean_dec_ref_known(o, n)` on an exclusive constructor (count 1) runs `lean_dec` on its
  first `n` object fields (`KnownDrops`) and then `lean_free_object(o)` (`ConstructorFree`,
  `lean.h:878-882`). -/
  | heapDecKnownExclusive
      {memory dropped finalMemory : Memory.State}
      {block : Block}
      {objects : UInt32}
      (count : DecRef.CountAt memory block Offset.zero 1)
      (drops : KnownDrops block 0 objects.toNat memory dropped)
      (free : ConstructorFree dropped block finalMemory) :
      Call base (knownExternal LP64ClightContext.context)
        [.pointer block Offset.zero, .int objects] memory base.emptyTrace .undefined finalMemory

/-- Extend a runtime interface with the reference-count calls. -/
def extend (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call base)

/--
Every reference-count rule, read at the trace type of `runtime`, is an
external call of `runtime`.
-/
def Includes (runtime : Runtime.Interface) : Prop :=
  Runtime.Includes RefCountRuntimeLayer.Call runtime

/-- A reference-count rule read at `externalUnion runtime added` is one read at
`runtime`. -/
theorem call_transported :
    Runtime.Transported RefCountRuntimeLayer.Call := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | taggedInc odd => exact .taggedInc odd
  | taggedIncN odd => exact .taggedIncN odd
  | heapInc external_eq increment => exact .heapInc external_eq increment
  | heapIncN external_eq increment => exact .heapIncN external_eq increment
  | decRefCold release => exact .decRefCold release
  | taggedDel odd => exact .taggedDel odd
  | heapDel free => exact .heapDel free
  | taggedDec odd => exact .taggedDec odd
  | heapDec external_eq release => exact .heapDec external_eq release
  | heapDecKnownShared count notOne release => exact .heapDecKnownShared count notOne release
  | heapDecKnownExclusive count drops free => exact .heapDecKnownExclusive count drops free

/-- The extended interface includes the reference-count rules. -/
theorem includes_extend (base : Runtime.Interface) :
    RefCountRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) :=
  includes_externalUnion call_transported base

/-- Adding further rules to a runtime keeps the reference-count rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    RefCountRuntimeLayer.Includes (externalUnion runtime added) :=
  Runtime.Includes.lift call_transported includes added

/--
Extending a runtime that already includes the reference-count rules gives
back the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes runtime) :
    RefCountRuntimeLayer.extend runtime = runtime :=
  Runtime.Includes.externalUnion_eq (rules := RefCountRuntimeLayer.Call) includes

/-! ## Inhabitation: every rule has a transition on a related memory -/

/--
An increment by `n` of a count `rc` stored in a writable `m_rc` field has a
memory effect.
-/
theorem exists_incrementMemory {memory : Memory.State} {block : Block}
    {n : USize} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    ∃ finalMemory, IncrementMemory memory block n finalMemory := by
  obtain ⟨finalMemory, stored⟩ :=
    DecRef.store_some (.int (RcModel.incRefN rc n).toUInt32) writable
  exact ⟨finalMemory, rc, count, Or.inl stored⟩

/-- `lean_dec` on a tagged scalar word has a transition, leaving memory unchanged. -/
theorem exists_taggedDec_transition (base : Runtime.Interface)
    (memory : Memory.State) {word : UInt64} (odd : word % 2 = 1) :
    ∃ result finalMemory,
      Call base (unaryExternal LP64ClightContext.context "lean_dec")
        [.long word] memory base.emptyTrace result finalMemory :=
  ⟨_, _, .taggedDec odd⟩

/--
`lean_dec` and `lean_dec_ref` on an object whose `m_rc` field holds a count `rc` and is writable
have a transition when, for a nonzero count of at most 1, `lean_dec_ref_cold` has one (`cold`):
above 1 the store of `rc - 1`, at 0 none.
-/
theorem exists_heapDec_transition (base : Runtime.Interface)
    {external : Clight.ExternalFunction}
    (external_eq :
      external = unaryExternal LP64ClightContext.context "lean_dec" ∨
        external = unaryExternal LP64ClightContext.context "lean_dec_ref")
    {memory : Memory.State} {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (writable : memory.validAccess .int32 block 0 .writable = true)
    (cold : ¬ 1 < rc → rc ≠ 0 → ∃ finalMemory, ColdRelease memory block finalMemory) :
    ∃ finalMemory,
      Call base external [.pointer block Offset.zero] memory base.emptyTrace
        .undefined finalMemory := by
  cases dropped : RcModel.decRef rc with
  | some rc' =>
      obtain ⟨finalMemory, release, -⟩ :=
        DecRefRuntimeLayer.exists_release_of_decRef count writable dropped
      exact ⟨finalMemory, .heapDec external_eq release⟩
  | none =>
      have above : ¬ 1 < rc := fun above =>
        nomatch dropped.symm.trans (RcModel.decRef_of_one_lt above)
      have zero : rc ≠ 0 := by
        rintro rfl
        exact nomatch dropped.symm.trans RcModel.decRef_zero
      obtain ⟨finalMemory, release⟩ := cold above zero
      exact ⟨finalMemory, .heapDec external_eq (.cold count above zero release)⟩

/--
`dec` on object fields that are all tagged scalar words skips each of them: from field `index`
on, `count` such fields leave memory and the worklist as they are.
-/
theorem FieldDrops.of_tagged {block : Block} {memory : Memory.State} {todo : List Block} :
    ∀ {index count : Nat},
      (∀ offset, offset < count →
        ∃ word : UInt64,
          memory.load .int64 block (Int.ofNat (8 + 8 * (index + offset))) =
              some (.long word) ∧
            word % 2 = 1) →
      FieldDrops block index count memory todo memory todo
  | _, 0, _ => .done
  | index, count + 1, tagged => by
      obtain ⟨word, read, odd⟩ := tagged 0 (Nat.succ_pos count)
      exact
        .next read rfl (.scalar odd)
          (FieldDrops.of_tagged (index := index + 1) (count := count) (fun offset below => by
            obtain ⟨word, read, odd⟩ := tagged (offset + 1) (Nat.succ_lt_succ below)
            exact ⟨word, by rw [← read, Nat.add_assoc, Nat.add_comm 1 offset], odd⟩))

/--
`dec` on a heap field follows `RcModel.decRef`, the drop of Lean's reference-count model
(`Runtime.RefCount.Machine`, a copy of `tests/elab/rc_model.lean` of Lean 4.35.0): it pushes
the block onto the worklist exactly when `RcModel.decRef rc = none`, and otherwise leaves the
worklist as it was and the field holding the count `RcModel.decRef` returns.
-/
theorem FieldDrop.decRef {memory later : Memory.State} {todo laterTodo : List Block}
    {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (drop : FieldDrop memory todo (.pointer block Offset.zero) later laterTodo) :
    (RcModel.decRef rc = none ∧ laterTodo = block :: todo) ∨
      ∃ rc', RcModel.decRef rc = some rc' ∧ laterTodo = todo ∧
        DecRef.CountAt later block Offset.zero rc' := by
  cases drop with
  | shared read above store =>
      cases DecRef.CountAt.unique count read
      exact .inr ⟨rc - 1, RcModel.decRef_of_one_lt (Int32.not_le.mp above), rfl,
        DecRef.CountAt.of_store store⟩
  | last read =>
      cases DecRef.CountAt.unique count read
      exact .inl ⟨RcModel.decRef_one, rfl⟩
  | neverFreed read notAbove notOne frozen =>
      cases DecRef.CountAt.unique count read
      refine .inr ⟨rc, ?_, rfl, count⟩
      by_cases zero : rc = 0
      · subst zero
        decide
      · simp only [RcModel.decRef, RcModel.decRefCold_eq, GT.gt, notAbove, bne_iff_ne, ne_eq,
          zero, notOne, frozen, not_false_eq_true, ↓reduceIte]
  | threaded read notAbove notOne live notLast store =>
      cases DecRef.CountAt.unique count read
      have zero : rc ≠ 0 := by
        rintro rfl
        exact absurd live (by decide)
      have notFrozen : ¬ rc.toUInt32 ≤ RcModel.LEAN_RC_STICKY_DROP.toUInt32 :=
        fun frozen => absurd live (UInt32.not_lt.mpr frozen)
      refine .inr ⟨rc + 1, ?_, rfl, DecRef.CountAt.of_store store⟩
      simp only [RcModel.decRef, RcModel.decRefCold_eq, GT.gt, notAbove, bne_iff_ne, ne_eq,
        zero, notOne, notFrozen, notLast, not_false_eq_true, ↓reduceIte]
  | threadedLast read =>
      cases DecRef.CountAt.unique count read
      exact .inl ⟨RcModel.decRef_neg_one, rfl⟩

/-- `dec` on the last reference to an object, single-threaded (count `1`) or thread-shared (count
`-1`), pushes its block. -/
theorem FieldDrop.of_last {memory : Memory.State} {todo : List Block} {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc) (last : rc = 1 ∨ rc = -1) :
    FieldDrop memory todo (.pointer block Offset.zero) memory (block :: todo) := by
  rcases last with rfl | rfl
  · exact .last count
  · exact .threadedLast count

/-- `dec` on an object with a count `rc` that a drop keeps (`RcModel.decRef rc = some rc'`) pushes
nothing: it writes `rc'` into the count, or nothing when `rc' = rc`. -/
theorem FieldDrop.of_decRef {memory later : Memory.State} {todo : List Block} {block : Block}
    {rc rc' : Int32} (count : DecRef.CountAt memory block Offset.zero rc)
    (dropped : RcModel.decRef rc = some rc')
    (effect :
      (rc' = rc ∧ later = memory) ∨
        (rc' ≠ rc ∧ memory.store .int32 block 0 (.int rc'.toUInt32) = some later)) :
    FieldDrop memory todo (.pointer block Offset.zero) later todo := by
  by_cases above : 1 < rc
  · rw [RcModel.decRef_of_one_lt above, Option.some.injEq] at dropped
    subst dropped
    rcases effect with ⟨same, -⟩ | ⟨-, stored⟩
    · have values := congrArg Int32.toInt same
      rw [RcModel.toInt_sub_one above] at values
      omega
    · exact .shared_of_lt count above stored
  · by_cases one : rc = 1
    · subst one
      cases RcModel.decRef_one.symm.trans dropped
    · by_cases frozen : rc.toUInt32 ≤ RcModel.LEAN_RC_STICKY_DROP.toUInt32
      · have kept : RcModel.decRef rc = some rc := by
          by_cases zero : rc = 0
          · subst zero
            decide
          · simp only [RcModel.decRef, RcModel.decRefCold_eq, GT.gt, above, bne_iff_ne, ne_eq,
              zero, one, frozen, not_false_eq_true, ↓reduceIte]
        rcases effect with ⟨-, rfl⟩ | ⟨different, -⟩
        · exact .neverFreed count above one frozen
        · exact absurd (Option.some.inj (dropped.symm.trans kept)) different
      · have live := UInt32.not_le.mp frozen
        have zero : rc ≠ 0 := by
          rintro rfl
          exact absurd live (by decide)
        have minus : rc ≠ -1 := by
          rintro rfl
          cases RcModel.decRef_neg_one.symm.trans dropped
        have next : RcModel.decRef rc = some (rc + 1) := by
          simp only [RcModel.decRef, RcModel.decRefCold_eq, GT.gt, above, bne_iff_ne, ne_eq,
            zero, one, frozen, minus, not_false_eq_true, ↓reduceIte]
        obtain rfl := Option.some.inj (dropped.symm.trans next)
        rcases effect with ⟨same, -⟩ | ⟨-, stored⟩
        · exact absurd (Int32.add_eq_left.mp same) (by decide)
        · exact .threaded count above one live minus stored

/-! ## An executable form of the cold release

`coldRelease?` computes one transition of `ColdRelease` on a concrete memory, following the
rules in order; `coldRelease?_sound` shows that what it returns is a transition. It also returns
the blocks the deletion loop frees, in the order of the loop.
-/

/-- The count in the `m_rc` field of the object at `block`, as `DecRef.CountAt` reads it. -/
def countAt? (memory : Memory.State) (block : Block) : Option Int32 :=
  match memory.load .int32 block (Int.ofNat Offset.zero.toNat) with
  | some (.int word) => some word.toInt32
  | _ => none

/-- A count that `countAt?` reads is the count `DecRef.CountAt` reads at offset 0. -/
theorem countAt?_sound {memory : Memory.State} {block : Block} {rc : Int32}
    (read : countAt? memory block = some rc) : DecRef.CountAt memory block Offset.zero rc := by
  unfold countAt? at read
  split at read
  · rename_i word load
    cases read
    exact load
  · cases read

/-- `dec` on the field word `field` with the worklist `todo`, by the cases of `FieldDrop`. -/
def fieldDrop? (memory : Memory.State) (todo : List Block) :
    Value → Option (Memory.State × List Block)
  | .long word => if word % 2 = 1 then some (memory, todo) else none
  | .pointer block offset =>
      if offset = Offset.zero then
        match countAt? memory block with
        | none => none
        | some rc =>
            if 1 < rc then
              (memory.store .int32 block 0 (.int (rc - 1).toUInt32)).map fun later =>
                (later, todo)
            else if rc = 1 then some (memory, block :: todo)
            else if rc.toUInt32 ≤ RcModel.LEAN_RC_STICKY_DROP.toUInt32 then some (memory, todo)
            else if rc = -1 then some (memory, block :: todo)
            else
              (memory.store .int32 block 0 (.int (rc + 1).toUInt32)).map fun later =>
                (later, todo)
      else none
  | _ => none

/-- What `fieldDrop?` returns is a `FieldDrop` step. -/
theorem fieldDrop?_sound {memory later : Memory.State} {todo laterTodo : List Block}
    {field : Value}
    (run : fieldDrop? memory todo field = some (later, laterTodo)) :
    FieldDrop memory todo field later laterTodo := by
  unfold fieldDrop? at run
  split at run
  · rename_i word
    split at run
    · rename_i odd
      cases run
      exact .scalar odd
    · cases run
  · rename_i block offset
    split at run
    · rename_i zero
      subst zero
      split at run
      · cases run
      · rename_i rc read
        have count := countAt?_sound read
        split at run
        · rename_i above
          cases stored : memory.store .int32 block 0 (.int (rc - 1).toUInt32) with
          | none => rw [stored] at run; cases run
          | some stored' =>
              rw [stored] at run
              cases run
              exact .shared_of_lt count above stored
        · rename_i notAbove
          split at run
          · rename_i one
            subst one
            cases run
            exact .last count
          · rename_i notOne
            split at run
            · rename_i frozen
              cases run
              exact .neverFreed count notAbove notOne frozen
            · rename_i live
              split at run
              · rename_i last
                subst last
                cases run
                exact .threadedLast count
              · rename_i notLast
                cases stored : memory.store .int32 block 0 (.int (rc + 1).toUInt32) with
                | none => rw [stored] at run; cases run
                | some stored' =>
                    rw [stored] at run
                    cases run
                    exact .threaded count notAbove notOne (UInt32.not_le.mp live) notLast stored
    · cases run
  · cases run

/-- `dec` on `count` object fields of the block from field `index` on, as in `FieldDrops`,
failing on a field that is not `fieldFresh`. -/
def fieldDrops? (block : Block) :
    Nat → Nat → Memory.State → List Block → Option (Memory.State × List Block)
  | _, 0, memory, todo => some (memory, todo)
  | index, count + 1, memory, todo =>
      match memory.load .int64 block (Int.ofNat (8 + 8 * index)) with
      | none => none
      | some field =>
          if fieldFresh block todo field then
            match fieldDrop? memory todo field with
            | none => none
            | some (middle, middleTodo) => fieldDrops? block (index + 1) count middle middleTodo
          else none

/-- What `fieldDrops?` returns is a `FieldDrops` run. -/
theorem fieldDrops?_sound {block : Block} :
    ∀ {index count : Nat} {memory later : Memory.State} {todo laterTodo : List Block},
      fieldDrops? block index count memory todo = some (later, laterTodo) →
        FieldDrops block index count memory todo later laterTodo
  | _, 0, _, _, _, _, run => by
      unfold fieldDrops? at run
      cases run
      exact .done
  | index, count + 1, memory, later, todo, laterTodo, run => by
      unfold fieldDrops? at run
      split at run
      · cases run
      · rename_i field read
        split at run
        · rename_i fresh
          split at run
          · cases run
          · rename_i middle middleTodo drop
            exact .next read fresh (fieldDrop?_sound drop) (fieldDrops?_sound run)
        · cases run

/-- `dec` on the words `words` of the block that are not null, as in `NullableDrops`. -/
def nullableDrops? (block : Block) :
    List Nat → Memory.State → List Block → Option (Memory.State × List Block)
  | [], memory, todo => some (memory, todo)
  | index :: words, memory, todo =>
      if memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.long 0) then
        nullableDrops? block words memory todo
      else
        match fieldDrops? block index 1 memory todo with
        | none => none
        | some (middle, middleTodo) => nullableDrops? block words middle middleTodo

/-- What `nullableDrops?` returns is a `NullableDrops` run. -/
theorem nullableDrops?_sound {block : Block} :
    ∀ {words : List Nat} {memory later : Memory.State} {todo laterTodo : List Block},
      nullableDrops? block words memory todo = some (later, laterTodo) →
        NullableDrops block words memory todo later laterTodo
  | [], _, _, _, _, run => by
      unfold nullableDrops? at run
      cases run
      exact .done
  | index :: words, memory, later, todo, laterTodo, run => by
      unfold nullableDrops? at run
      split at run
      · rename_i read
        exact .null read (nullableDrops?_sound run)
      · split at run
        · cases run
        · rename_i middle middleTodo first
          exact .drop (fieldDrops?_sound first) (nullableDrops?_sound run)

/-- The 8-bit or 16-bit field of the packed header word at `position`, as `lean_del_core`
reads it. -/
def headerField? (memory : Memory.State) (block : Block) (position width : Nat) : Option Nat :=
  match Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) with
  | some (.int word) => some word.toNat
  | _ => none

/-- A header field that `headerField?` reads is the value the `Memory.dereference` of that
bit field gives. -/
theorem headerField?_sound {memory : Memory.State} {block : Block} {position width value : Nat}
    (read : headerField? memory block position width = some value) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width)
      (.int (UInt32.ofNat value)) := by
  unfold headerField? at read
  split at read
  · rename_i word load
    cases read
    unfold Memory.dereference
    rw [load, UInt32.ofNat_toNat]
  · cases read

/-- A header field that `headerField?` reads is below `UInt32.size`. -/
theorem headerField?_lt {memory : Memory.State} {block : Block} {position width value : Nat}
    (read : headerField? memory block position width = some value) : value < UInt32.size := by
  unfold headerField? at read
  split at read
  · rename_i word _
    cases read
    exact word.toNat_lt_size
  · cases read

/-- `lean_del_core` on the constructor at `block`, as in `ConstructorRelease`. -/
def constructorRelease? (memory : Memory.State) (block : Block) (todo : List Block) :
    Option (Memory.State × List Block) :=
  match headerField? memory block 24 8, headerField? memory block 16 8 with
  | some tag, some objectFields =>
      if tag ≤ RuntimeLimits.lean64.maxCtorTag then
        match fieldDrops? block 0 objectFields memory todo with
        | none => none
        | some (dropped, laterTodo) =>
            (dropped.mallocFree block).map fun finalMemory => (finalMemory, laterTodo)
      else none
  | _, _ => none

/-- What `constructorRelease?` returns is a `ConstructorRelease` step. -/
theorem constructorRelease?_sound {memory finalMemory : Memory.State} {block : Block}
    {todo laterTodo : List Block}
    (run : constructorRelease? memory block todo = some (finalMemory, laterTodo)) :
    ConstructorRelease memory block todo finalMemory laterTodo := by
  unfold constructorRelease? at run
  split at run
  · rename_i tag objectFields tagRead otherRead
    split at run
    · rename_i tagFit
      split at run
      · cases run
      · rename_i dropped middleTodo drops
        cases freed : dropped.mallocFree block with
        | none => rw [freed] at run; cases run
        | some freed' =>
            rw [freed] at run
            cases run
            exact .intro (headerField?_sound tagRead) tagFit (headerField?_sound otherRead)
              (headerField?_lt otherRead) (fieldDrops?_sound drops) freed
    · cases run
  · cases run

/--
The deletion loop from the worklist `todo`, with at most `fuel` iterations: the final memory and
the blocks freed, in the order the loop frees them.
-/
def cascade? : Nat → Memory.State → List Block → Option (Memory.State × List Block)
  | _, memory, [] => some (memory, [])
  | 0, _, _ :: _ => none
  | fuel + 1, memory, block :: todo =>
      match constructorRelease? memory block todo with
      | none => none
      | some (middle, laterTodo) =>
          (cascade? fuel middle laterTodo).map fun (finalMemory, freed) =>
            (finalMemory, block :: freed)

/-- The final memory that `cascade?` returns is the end of a `Cascade` run from `todo`. -/
theorem cascade?_sound :
    ∀ {fuel : Nat} {memory finalMemory : Memory.State} {todo freed : List Block},
      cascade? fuel memory todo = some (finalMemory, freed) → Cascade memory todo finalMemory
  | _, _, _, [], _, run => by
      unfold cascade? at run
      cases run
      exact .done
  | 0, _, _, _ :: _, _, run => by
      unfold cascade? at run
      cases run
  | fuel + 1, memory, finalMemory, block :: todo, freed, run => by
      unfold cascade? at run
      split at run
      · cases run
      · rename_i middle laterTodo release
        cases rest : cascade? fuel middle laterTodo with
        | none => rw [rest] at run; cases run
        | some result =>
            rw [rest] at run
            cases run
            exact .next (constructorRelease?_sound release) (cascade?_sound rest)

/--
`lean_dec_ref_cold` on the object at `block`, as in `ColdRelease`, with at most `fuel`
iterations of the deletion loop: the final memory and the blocks freed, in order.
-/
def coldRelease? (fuel : Nat) (memory : Memory.State) (block : Block) :
    Option (Memory.State × List Block) :=
  match countAt? memory block with
  | none => none
  | some rc =>
      match RcModel.decRefCold rc with
      | some rc' =>
          if rc' = rc then some (memory, [])
          else
            (memory.store .int32 block 0 (.int rc'.toUInt32)).map fun finalMemory =>
              (finalMemory, [])
      | none => cascade? fuel memory [block]

/-- What `coldRelease?` returns is a `ColdRelease` transition. -/
theorem coldRelease?_sound {fuel : Nat} {memory finalMemory : Memory.State} {block : Block}
    {freed : List Block}
    (run : coldRelease? fuel memory block = some (finalMemory, freed)) :
    ColdRelease memory block finalMemory := by
  unfold coldRelease? at run
  split at run
  · cases run
  · rename_i rc read
    have count := countAt?_sound read
    split at run
    · rename_i rc' cold
      split at run
      · rename_i same
        subst same
        cases run
        exact .retained count cold
      · rename_i changed
        cases stored : memory.store .int32 block 0 (.int rc'.toUInt32) with
        | none => rw [stored] at run; cases run
        | some stored' =>
            rw [stored] at run
            cases run
            exact .counted count cold changed stored
    · rename_i cold
      exact .released count cold (cascade?_sound run)

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.countedExternal
