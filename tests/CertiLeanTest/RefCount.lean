/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.KeptFields
import CertiLean.Simulation.Concrete.Layers.RefCount
import CertiLean.Simulation.Concrete.Layers.RefCountLinkReady
import CertiLean.Simulation.Concrete.Data.ReleaseMpz

/-!
# Model runs of the `lean_dec_ref_cold` contract

Kernel-checked runs of the model `RefCountRuntimeLayer.ColdRelease` on CompCert memories
constructed here; they show what the contract admits on these memories and do not check the real
Lean 4.35 deletion loop against the contract.

The first six checks release a constructor at `parentBlock` with count 1 and one object field,
which points to a leaf constructor at `childBlock` with count `childCount`, and read the final
memory, following the cases of `dec` in Lean 4.35 `object.cpp` and of `RcModel.decRef`:

* 1 and -1: the child is pushed and the loop frees both blocks;
* 2 and -2: the child count becomes 1 and -1 and only the parent is freed;
* 0 and `LEAN_RC_STICKY`: the child is never freed and keeps its count.

The next two check the constructor-tag boundary of `lean.h` on a count-1 object without fields:
with `m_tag = 243` (`LeanMaxCtorTag`) the release frees the block, and with `m_tag = 244`
(`LeanPromise`) no `ColdRelease` transition exists. None exists either for an array, a scalar array
or a string in a block of 16 bytes (`not_coldRelease_of_short`): the C reads the capacity at byte 16
for the size that it passes to `mi_free_size`. `not_coldRelease_of_undercounted` checks
an undercounted heap (a count-1 root with fields `[B, C, C]`, `B` of count 1, `C` of
thread-shared count -1): the worklist condition `fieldFresh` fails on the third field, so no
`ColdRelease` transition exists, where the real loop corrupts its worklist.

`heap_linkReady` checks the conditions of `LinkReady` over the blocks whose count can be read on
the two-block heap, with the block `n` at address `16 n`, and `linkedRelease_of_one` and
`linkedRelease_of_neg_one` turn the first two runs into runs of the loop with its links
(`LinkedColdRelease`) through `ColdRelease.linked`. `heapWithLocal` adds an unrelated 4-byte
allocation holding 7 to the heap with a child count of 1. Its count-sized read is permitted, but
its 8 header bytes cannot be written, so `LinkReady` over all readable blocks fails
(`not_linkReady_readable`). `LinkReady` over the
two object blocks holds (`heapWithLocal_linkReady`), and the loop with its links frees both
objects and leaves the local holding 7 (`linkedRelease_with_local`). A count-1 big number
(`leaf 250`, `LeanMPZ`) is released and its block freed (`release_of_mpz`), also by the loop with
its links (`linkedRelease_of_mpz`, over `mpzLeaf_linkReady`). Its block has the header of a big
number (`mpzLeaf_mpzHeader`), so the headed ghost of every ghost reads it as that ghost does. A
store of the word at byte 16 keeps that header (`mpzHeader_of_storeWord`).
A count-1 closure (`closureHeap`, `LeanClosure`) whose one fixed argument names a count-1 leaf is
released with the leaf (`release_of_closure`), also by the loop with its links
(`linkedRelease_of_closure`, over `closureHeap_linkReady`). A count-1 string (`LeanString`) and
two count-1 scalar arrays (`LeanScalarArray`), with elements of one and of 8 bytes, each in a block
of the size that the C computes from the capacity (`scalarHeap`), are released and their blocks
freed (`release_of_string`, `release_of_scalarArray`), the string also by the loop with its links
(`linkedRelease_of_string`, over `oneBlock_linkReady`, which also gives `mpzLeaf_linkReady`).
A count-1 array (`arrayHeap`, `LeanArray`) whose one element names a count-1 leaf is released with
the leaf (`release_of_array`), also by the loop with its links (`linkedRelease_of_array`, over
`twoBlocks_linkReady`, which also gives `closureHeap_linkReady`), and an array of two count-1 leaves
(`pairHeap`) is released with both (`release_of_pair`). A count-1 thunk (`cellHeap`, `LeanThunk`) is
released with the leaf of its value (`release_of_forcedThunk`) or of its closure
(`release_of_unforcedThunk`), and a reference (`LeanRef`) with the leaf of its value
(`release_of_ref`), also by the loop with its links (`linkedRelease_of_ref`).

`KeptFieldsChecks` evaluates the source premise `KeptFields` of the final `dec` of a
constructor on source states built here: a field naming a leaf of count 2 once is kept and its
release erases the parent and leaves the leaf at count 1; the same leaf named twice, or a leaf
of count 1 named once, is not kept, since the release frees it.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Checks

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-- The block of the released constructor. -/
def parentBlock : Block :=
  .one

/-- The block of the constructor its object field points to. -/
def childBlock : Block :=
  .bit0 .one

/--
The memory with the 16-byte parent (count 1, `m_cs_sz` 16, `m_other` 1, `m_tag` 0, field at
byte 8 pointing to the child) and the 8-byte child (count `childCount`, `m_cs_sz` 8, no fields,
`m_tag` 0), both allocated by `malloc`, which stores their sizes at byte `-8`.
-/
def heap (childCount : Int32) : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 16
      let second ← first.malloc 8
      let parentCount ← second.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let parentHeader ← parentCount.store .int32 parentBlock 4
        (.int (UInt32.ofNat (16 + 1 * 0x10000)))
      let parentField ← parentHeader.store .int64 parentBlock 8 (.pointer childBlock 0)
      let childCountStored ← parentField.store .int32 childBlock 0 (.int childCount.toUInt32)
      childCountStored.store .int32 childBlock 4 (.int (UInt32.ofNat 8)))
    Memory.empty

/-- Closes a `DecRef.CountAt` or `Memory.dereference` goal on a concrete memory. -/
macro "read_heap" : tactic =>
  `(tactic| ((first | unfold DecRef.CountAt | unfold Memory.dereference); decide))

/-- With a child count of 1 the child is pushed and the loop frees both blocks. -/
theorem release_of_one :
    ∃ final, ColdRelease (heap 1) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/--
With a thread-shared child count of -1 the child is pushed, no count is written and the loop frees
both blocks.
-/
theorem release_of_neg_one :
    ∃ final, ColdRelease (heap (-1)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide)
            (.threadedLast (block := childBlock) (by read_heap))
            .done)
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/-- With a child count of 2 the child count becomes 1 and only the parent is freed. -/
theorem release_of_two :
    ∃ final, ColdRelease (heap 2) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ DecRef.CountAt final childBlock Offset.zero 1 :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide)
            (.shared (block := childBlock) (rc := 2) (by read_heap) (by decide)
              (Option.eq_some_of_isSome (by decide)))
            .done)
          (Option.eq_some_of_isSome (by decide)))
        .done),
    by decide, by read_heap⟩

/--
With a thread-shared child count of -2 the child count becomes -1 and only the parent is freed.
-/
theorem release_of_neg_two :
    ∃ final, ColdRelease (heap (-2)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ DecRef.CountAt final childBlock Offset.zero (-1) :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide)
            (.threaded (block := childBlock) (rc := -2)
              (by read_heap) (by decide) (by decide) (by decide) (by decide)
              (Option.eq_some_of_isSome (by decide)))
            .done)
          (Option.eq_some_of_isSome (by decide)))
        .done),
    by decide, by read_heap⟩

/-- With a persistent child count of 0 the child is never freed and keeps its count. -/
theorem release_of_zero :
    ∃ final, ColdRelease (heap 0) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ DecRef.CountAt final childBlock Offset.zero 0 :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide)
            (.neverFreed (block := childBlock) (rc := 0)
              (by read_heap) (by decide) (by decide) (by decide))
            .done)
          (Option.eq_some_of_isSome (by decide)))
        .done),
    by decide, by read_heap⟩

/-- With the sticky child count `LEAN_RC_STICKY` the child is never freed and keeps its count. -/
theorem release_of_sticky :
    ∃ final, ColdRelease (heap RcModel.LEAN_RC_STICKY) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧
        DecRef.CountAt final childBlock Offset.zero RcModel.LEAN_RC_STICKY :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide)
            (.neverFreed (block := childBlock)
              (rc := RcModel.LEAN_RC_STICKY) (by read_heap) (by decide) (by decide) (by decide))
            .done)
          (Option.eq_some_of_isSome (by decide)))
        .done),
    by decide, by read_heap⟩

/--
The memory with one 8-byte object at `parentBlock`, allocated by `malloc`: count 1, `m_cs_sz` 8,
no object fields and `m_tag = tag`.
-/
def leaf (tag : Nat) : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 8
      let counted ← first.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      counted.store .int32 parentBlock 4 (.int (UInt32.ofNat (8 + tag * 0x1000000))))
    Memory.empty

/-- A count-1 object with `m_tag = 243`, `LeanMaxCtorTag`, is released and its block freed. -/
theorem release_of_maxCtorTag :
    ∃ final, ColdRelease (leaf RuntimeLimits.lean64.maxCtorTag) parentBlock final ∧
      final.load .int32 parentBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := RuntimeLimits.lean64.maxCtorTag) (objectFields := 0)
          (by read_heap) (Nat.le_refl _) (by read_heap) (by decide)
          .done
          (Option.eq_some_of_isSome (by decide)))
        .done),
    by decide⟩

/--
A count-1 object at `parentBlock` has no `ColdRelease` transition in two cases. The first is
`m_tag = 244`, `LeanPromise`: the deletion loop has rules for a constructor tag of at most
`RuntimeLimits.lean64.maxCtorTag` and for the tags 245, 246, 248, 249, 250, 251 and 253 of closures,
arrays, scalar arrays, strings, big numbers, thunks and references only. The second is an array, a
scalar array or a string without a word at byte 16: `lean_del_core` reads the capacity there, for
the size that it passes to `mi_free_size` (`SizedBlock`). The array has no elements.
-/
theorem not_coldRelease {memory : Memory.State} {tag : Nat}
    (one : DecRef.CountAt memory parentBlock Offset.zero 1)
    (tagWord :
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory parentBlock
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) = some (.int (UInt32.ofNat tag)))
    (kind : tag = 244 ∨ (tag = 246 ∨ tag = 248 ∨ tag = 249) ∧
      memory.load .int64 parentBlock 8 = some (.long 0) ∧
        memory.load .int64 parentBlock 16 = none) :
    ¬ ∃ final, ColdRelease memory parentBlock final := by
  rintro ⟨final, release⟩
  have released : RcModel.decRefCold 1 = none := by decide
  have same {other : Nat} (small : other < 256)
      (read : Memory.dereference ProjectionHeaderClight.signedIntType memory parentBlock
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat other))) :
      tag = other := by
    unfold Memory.dereference at read
    rw [tagWord] at read
    have word := congrArg UInt32.toNat (Value.int.inj (Option.some.inj read))
    rwa [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (m := 256) (by omega) (by decide)),
      UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le small (by decide))] at word
  cases release with
  | retained count cold =>
      cases DecRef.CountAt.unique one count
      rw [released] at cold
      cases cold
  | counted count cold _ _ =>
      cases DecRef.CountAt.unique one count
      rw [released] at cold
      cases cold
  | released _ _ cascade =>
      cases cascade with
      | next constructor _ =>
          cases constructor with
          | @intro other _ _ _ _ tagRead tagFit _ _ _ _ =>
              have fit : other ≤ 243 := tagFit
              have read := same (by omega) tagRead
              omega
      | mpz release _ =>
          cases release with
          | intro tagRead _ =>
              have read : tag = 250 := same (by decide) tagRead
              omega
      | closure release _ =>
          cases release with
          | intro tagRead =>
              have read : tag = 245 := same (by decide) tagRead
              omega
      | scalar release _ =>
          cases release with
          | intro scalarKind tagRead sized _ =>
              rcases scalarKind with rfl | rfl | rfl
              · have read : tag = 249 := same (by decide) tagRead
                obtain ⟨_, capacity, _⟩ := sized
                rw [(kind.resolve_left (by omega)).2.2] at capacity
                cases capacity
              · have read : tag = 248 := same (by decide) tagRead
                obtain ⟨_, _, _, capacity, _⟩ := sized
                rw [(kind.resolve_left (by omega)).2.2] at capacity
                cases capacity
              · have read : tag = 254 := same (by decide) tagRead
                omega
      | array release _ =>
          cases release with
          | intro tagRead sizeRead drops sized _ =>
              have read : tag = 246 := same (by decide) tagRead
              obtain ⟨_, empty, short⟩ := kind.resolve_left (by omega)
              rw [empty] at sizeRead
              cases sizeRead
              cases drops
              obtain ⟨_, capacity, _⟩ := sized
              rw [short] at capacity
              cases capacity
      | cell release _ =>
          cases release with
          | @intro kind _ _ _ _ slots tagRead =>
              cases kind <;> cases slots
              · have read : tag = 251 := same (by decide) tagRead
                omega
              · have read : tag = 253 := same (by decide) tagRead
                omega

/-- A count-1 object with `m_tag = 244`, `LeanPromise`, has no `ColdRelease` transition. -/
theorem not_coldRelease_of_promise :
    ¬ ∃ final, ColdRelease (leaf 244) parentBlock final :=
  not_coldRelease (tag := 244) (by read_heap) (by decide) (.inl rfl)

/--
The memory with one 16-byte object at `parentBlock`, allocated by `malloc`: count 1, `m_cs_sz` 0,
`m_tag = tag` and the word 0 at byte 8, which is `m_size` of an array, a scalar array and a string.
The block ends before byte 16, where these objects have their capacity.
-/
def shortHeap (tag : Nat) : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 16
      let counted ← first.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let header ← counted.store .int32 parentBlock 4 (.int (UInt32.ofNat (tag * 0x1000000)))
      header.store .int64 parentBlock 8 (.long 0))
    Memory.empty

/-- **An array, a scalar array or a string in a block of 16 bytes has no `ColdRelease` transition**:
the C would read its capacity behind the end of the block. -/
theorem not_coldRelease_of_short {tag : Nat} (kind : tag = 246 ∨ tag = 248 ∨ tag = 249) :
    ¬ ∃ final, ColdRelease (shortHeap tag) parentBlock final :=
  not_coldRelease (tag := tag) (by rcases kind with rfl | rfl | rfl <;> read_heap)
    (by rcases kind with rfl | rfl | rfl <;> decide)
    (.inr ⟨kind, by rcases kind with rfl | rfl | rfl <;> decide,
      by rcases kind with rfl | rfl | rfl <;> decide⟩)

/-- The third block of `undercounted`. -/
def cBlock : Block :=
  .bit1 .one

/--
An undercounted heap: the 32-byte root (count 1, `m_cs_sz` 32, `m_other`
3, fields `[B, C, C]`), the 8-byte `B` of count 1 and the 8-byte `C` of thread-shared count -1,
which counts one of the two fields naming it, all allocated by `malloc`.
-/
def undercounted : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 32
      let second ← first.malloc 8
      let third ← second.malloc 8
      let rootCount ← third.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let rootHeader ← rootCount.store .int32 parentBlock 4
        (.int (UInt32.ofNat (32 + 3 * 0x10000)))
      let first ← rootHeader.store .int64 parentBlock 8 (.pointer childBlock 0)
      let second ← first.store .int64 parentBlock 16 (.pointer cBlock 0)
      let third ← second.store .int64 parentBlock 24 (.pointer cBlock 0)
      let bCount ← third.store .int32 childBlock 0 (.int (1 : Int32).toUInt32)
      let bHeader ← bCount.store .int32 childBlock 4 (.int (UInt32.ofNat 8))
      let cCount ← bHeader.store .int32 cBlock 0 (.int (-1 : Int32).toUInt32)
      cCount.store .int32 cBlock 4 (.int (UInt32.ofNat 8)))
    Memory.empty

/--
The undercounted heap has no `ColdRelease` transition: the loop pushes `B`, moves `C` from -1 to
0 and pushes it, and the third field names `C`, which is on the worklist, so it is not
`fieldFresh`. The real loop stores the link to `B` in `C`'s header when it pushes `C` and the
third field decrements the low word of that link as `C`'s count.
-/
theorem not_coldRelease_of_undercounted :
    ¬ ∃ final, ColdRelease undercounted parentBlock final := by
  rintro ⟨final, release⟩
  have rootOne : DecRef.CountAt undercounted parentBlock Offset.zero 1 := by read_heap
  have bOne : DecRef.CountAt undercounted childBlock Offset.zero 1 := by read_heap
  have cShared : DecRef.CountAt undercounted cBlock Offset.zero (-1) := by read_heap
  have released : RcModel.decRefCold 1 = none := by decide
  cases release with
  | retained count cold =>
      cases DecRef.CountAt.unique rootOne count
      rw [released] at cold
      cases cold
  | counted count cold _ _ =>
      cases DecRef.CountAt.unique rootOne count
      rw [released] at cold
      cases cold
  | released _ _ cascade =>
  cases cascade with
  | mpz release _ =>
      cases release with
      | intro tagRead _ =>
          have tagWord :
              Memory.dereferenceLocation ProjectionHeaderClight.signedIntType undercounted
                parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
                  some (.int 0) := by
            decide
          unfold Memory.dereference at tagRead
          rw [tagWord] at tagRead
          exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  | closure release _ =>
      cases release with
      | intro tagRead =>
          have tagWord :
              Memory.dereferenceLocation ProjectionHeaderClight.signedIntType undercounted
                parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
                  some (.int 0) := by
            decide
          unfold Memory.dereference at tagRead
          rw [tagWord] at tagRead
          exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  | scalar release _ =>
      cases release with
      | intro scalarKind tagRead _ =>
          have tagWord :
              Memory.dereferenceLocation ProjectionHeaderClight.signedIntType undercounted
                parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
                  some (.int 0) := by
            decide
          unfold Memory.dereference at tagRead
          rw [tagWord] at tagRead
          rcases scalarKind with rfl | rfl | rfl <;>
            exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  | array release _ =>
      cases release with
      | intro tagRead =>
          have tagWord :
              Memory.dereferenceLocation ProjectionHeaderClight.signedIntType undercounted
                parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
                  some (.int 0) := by
            decide
          unfold Memory.dereference at tagRead
          rw [tagWord] at tagRead
          exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  | cell release _ =>
      cases release with
      | @intro kind _ _ _ _ slots tagRead =>
          have tagWord :
              Memory.dereferenceLocation ProjectionHeaderClight.signedIntType undercounted
                parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
                  some (.int 0) := by
            decide
          unfold Memory.dereference at tagRead
          rw [tagWord] at tagRead
          cases kind <;> cases slots <;>
            exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  | next constructor _ =>
  cases constructor with
  | @intro _ objectFields _ _ _ _ _ otherRead _ drops _ =>
  have otherWord :
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType undercounted parentBlock
        Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) = some (.int 3) := by
    decide
  unfold Memory.dereference at otherRead
  rw [otherWord] at otherRead
  have word : (3 : UInt32).toNat = (UInt32.ofNat objectFields).toNat :=
    congrArg UInt32.toNat (Value.int.inj (Option.some.inj otherRead))
  simp only [UInt32.toNat_ofNat, UInt32.toNat_ofNat', Nat.reducePow, Nat.reduceMod] at word
  obtain ⟨more, rfl⟩ : ∃ more, objectFields = more + 3 := ⟨objectFields - 3, by omega⟩
  cases drops with
  | next read fresh drop rest =>
  have field0 : undercounted.load .int64 parentBlock (Int.ofNat (8 + 8 * 0)) =
      some (.pointer childBlock 0) := by decide
  rw [field0] at read
  cases read
  cases drop with
  | shared count above _ =>
      cases DecRef.CountAt.unique bOne count
      exact absurd above (by decide)
  | neverFreed count _ notOne _ =>
      exact notOne (DecRef.CountAt.unique bOne count).symm
  | threaded count _ notOne _ _ _ =>
      exact notOne (DecRef.CountAt.unique bOne count).symm
  | threadedLast count =>
      exact absurd (DecRef.CountAt.unique bOne count) (by decide)
  | last _ =>
  cases rest with
  | next read fresh drop rest =>
  have field1 : undercounted.load .int64 parentBlock (Int.ofNat (8 + 8 * (0 + 1))) =
      some (.pointer cBlock 0) := by decide
  rw [field1] at read
  cases read
  cases drop with
  | shared count above _ =>
      cases DecRef.CountAt.unique cShared count
      exact absurd above (by decide)
  | last count =>
      exact absurd (DecRef.CountAt.unique cShared count) (by decide)
  | neverFreed count _ _ frozen =>
      cases DecRef.CountAt.unique cShared count
      exact absurd frozen (by decide)
  | threaded count _ _ _ notLast _ =>
      exact absurd (DecRef.CountAt.unique cShared count).symm notLast
  | threadedLast _ =>
  cases rest with
  | next read fresh _ _ =>
  have field2 : undercounted.load .int64 parentBlock (Int.ofNat (8 + 8 * (0 + 1 + 1))) =
      some (.pointer cBlock 0) := by decide
  rw [field2] at read
  cases read
  exact absurd fresh (by decide)


/-! ## The loop with its links on `heap` -/

/-- The permissions of `heap` are those of its two allocations. -/
theorem heap_currentPermission (childCount : Int32) :
    (heap childCount).currentPermission =
      ((Memory.empty.allocate (-8) 16).1.allocate (-8) 8).1.currentPermission :=
  rfl

/-- The only blocks of `heap` whose count can be read are the parent and the child. -/
theorem heap_readable {childCount : Int32} {block : Block}
    (readable : (heap childCount).validAccess .int32 block 0 .readable = true) :
    block = parentBlock ∨ block = childBlock := by
  by_cases one : block = parentBlock
  · exact .inl one
  by_cases two : block = childBlock
  · exact .inr two
  exfalso
  have cleared : (heap childCount).currentPermission block 0 = none := by
    rw [heap_currentPermission]
    show Memory.updateBlock
      (Memory.updateBlock (fun _ _ => none : Block → Int → Option Memory.Permission) .one _)
      (.bit0 .one) _ block 0 = none
    simp only [parentBlock, childBlock] at one two
    simp only [Memory.updateBlock, one, two, ↓reduceIte]
  simp only [Memory.State.validAccess, Memory.State.rangePermission, Memory.State.hasPermission,
    Memory.State.permissionAt, Bool.and_eq_true] at readable
  rw [show ((0 : Int) + Int.ofNat (Memory.chunkSize .int32) - 0).toNat = 3 + 1 from rfl]
    at readable
  simp only [Memory.allOffsets, cleared, Bool.false_and, Bool.false_eq_true, false_and] at readable

/-- `heap` satisfies `LinkReady` over the blocks whose count can be read, with the block `n` at
address `16 n`: the parent and the child have writable 8-byte headers and size words 16 and 8 at
byte `-8`. -/
theorem heap_linkReady (childCount : Int32) :
    LinkReady LinkEncoding.spaced
      (fun block => (heap childCount).validAccess .int32 block 0 .readable = true)
      (heap childCount) := by
  refine LinkReady.ofReadable (fun block readable => ?_) (fun block size readable read => ?_)
    (fun block readable => ?_)
  · have range : (heap childCount).rangePermission .current block 0 8 .writable =
        ((Memory.empty.allocate (-8) 16).1.allocate (-8) 8).1.rangePermission .current block 0 8
          .writable := by
      simp only [Memory.State.rangePermission, Memory.State.hasPermission,
        Memory.State.permissionAt, heap_currentPermission]
    rw [range]
    rcases heap_readable readable with rfl | rfl <;> decide
  · rcases heap_readable readable with rfl | rfl
    · have word : (heap childCount).load .int64 parentBlock (-8) = some (.long 16) := rfl
      rw [word] at read
      cases read
      decide
    · have word : (heap childCount).load .int64 childBlock (-8) = some (.long 8) := rfl
      rw [word] at read
      cases read
      decide
  · rcases heap_readable readable with rfl | rfl <;> decide

/-- A block whose count `ColdRelease` cannot read in the end cannot be read in a final memory
that agrees with it up to link bytes. -/
theorem load_none_of_agree {linked : List Block} {model real : Memory.State} {block : Block}
    (agree : LinkAgree linked model real) (unread : model.load .int32 block 0 = none) :
    real.load .int32 block 0 = none := by
  unfold Memory.State.load at unread ⊢
  rw [← agree.validAccess]
  split at unread
  · cases unread
  · rename_i invalid
    simp [invalid]

/--
With a child count of 1 the loop with its links frees both blocks of `heap 1`: the field drop
of the child stores its link (the worklist head is empty, so the link is 0), and the pop
after the parent's `mi_free` decodes it. This is `ColdRelease.linked` on `release_of_one`.
-/
theorem linkedRelease_of_one :
    ∃ final, LinkedColdRelease LinkEncoding.spaced (heap 1) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none := by
  obtain ⟨_, run, parentFreed, childFreed⟩ := release_of_one
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked (heap_linkReady 1) run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree parentFreed,
    load_none_of_agree agree childFreed⟩

/--
With a thread-shared child count of -1 the loop with its links moves the count to 0, stores
the child's link and frees both blocks of `heap (-1)`. This is `ColdRelease.linked` on
`release_of_neg_one`.
-/
theorem linkedRelease_of_neg_one :
    ∃ final, LinkedColdRelease LinkEncoding.spaced (heap (-1)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none := by
  obtain ⟨_, run, parentFreed, childFreed⟩ := release_of_neg_one
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked (heap_linkReady (-1)) run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree parentFreed,
    load_none_of_agree agree childFreed⟩

/-! ## A release next to an unrelated 4-byte allocation -/

/--
`heap 1` with an unrelated 4-byte allocation at `cBlock` that holds the int 7, as a 4-byte local
of a generated function would.
-/
def heapWithLocal : Memory.State :=
  let (withLocal, _) := (heap 1).allocate 0 4
  Option.getD (withLocal.store .int32 cBlock 0 (.int 7)) withLocal

/--
The 4-byte allocation of `heapWithLocal` can be read as a count, but its 8 header bytes cannot
be written.
-/
theorem heapWithLocal_local :
    heapWithLocal.validAccess .int32 cBlock 0 .readable = true ∧
      heapWithLocal.rangePermission .current cBlock 0 8 .writable = false := by
  decide

/--
`heapWithLocal` has no `LinkReady` over all blocks whose count can be read: the 4-byte local
fails the header condition `writable`.
-/
theorem not_linkReady_readable :
    ¬ LinkReady LinkEncoding.spaced
      (fun block => heapWithLocal.validAccess .int32 block 0 .readable = true) heapWithLocal :=
  fun ready => by
    have writable := ready.writable cBlock heapWithLocal_local.1 heapWithLocal_local.1
    rw [heapWithLocal_local.2] at writable
    cases writable

/-- The Lean object blocks of `heapWithLocal`: the parent and the child. -/
def heapObjects (block : Block) : Prop :=
  block = parentBlock ∨ block = childBlock

/-- The permissions of `heapWithLocal` are those of its three allocations. -/
theorem heapWithLocal_currentPermission :
    heapWithLocal.currentPermission =
      (((Memory.empty.allocate (-8) 16).1.allocate (-8) 8).1.allocate 0 4).1.currentPermission :=
  rfl

/-- `heapWithLocal` has no permission on the parent from byte 16 on or on the child from byte 8
on. -/
theorem heapWithLocal_cleared {block : Block} {offset : Int}
    (outside : (block = parentBlock ∧ 16 ≤ offset) ∨ (block = childBlock ∧ 8 ≤ offset)) :
    heapWithLocal.currentPermission block offset = none := by
  rw [heapWithLocal_currentPermission]
  rcases outside with ⟨rfl, high⟩ | ⟨rfl, high⟩
  · have above : ¬ offset < 16 := by omega
    simp [Memory.State.allocate, Memory.empty, Memory.updateBlock, FrontendHelpers.positiveSucc,
      parentBlock, above]
  · have above : ¬ offset < 8 := by omega
    simp [Memory.State.allocate, Memory.empty, Memory.updateBlock, FrontendHelpers.positiveSucc,
      childBlock, above]

/-- An 8-byte load from a byte without permission fails. -/
theorem load_int64_none {memory : Memory.State} {block : Block} {offset : Int}
    (cleared : memory.currentPermission block offset = none) :
    memory.load .int64 block offset = none := by
  have invalid : memory.validAccess .int64 block offset .readable = false := by
    simp only [Memory.State.validAccess, Memory.State.rangePermission, Memory.State.hasPermission,
      Memory.State.permissionAt, Bool.and_eq_false_iff]
    left
    rw [show (offset + Int.ofNat (Memory.chunkSize .int64) - offset).toNat = 7 + 1 by
      show (offset + Int.ofNat 8 - offset).toNat = 7 + 1
      simp only [Int.ofNat_eq_natCast]
      omega]
    simp only [Memory.allOffsets, cleared, Bool.false_and]
  unfold Memory.State.load
  simp [invalid]

/--
`heapWithLocal` satisfies `LinkReady` over its two object blocks: they have writable 8-byte
headers, size words 16 and 8 at byte `-8` and addresses below `2 ^ 48`, and the only object
field, the parent's, points to the child.
-/
theorem heapWithLocal_linkReady : LinkReady LinkEncoding.spaced heapObjects heapWithLocal where
  writable block member _ := by
    rcases member with rfl | rfl <;> decide
  size block size member _ read := by
    rcases member with rfl | rfl
    · have word : heapWithLocal.load .int64 parentBlock (-8) = some (.long 16) := by decide
      rw [word] at read
      cases read
      decide
    · have word : heapWithLocal.load .int64 childBlock (-8) = some (.long 8) := by decide
      rw [word] at read
      cases read
      decide
  fits block member _ := by
    rcases member with rfl | rfl <;> decide
  closed block objectFields index target member _ _ _ _ field _ := by
    rcases member with rfl | rfl
    · cases index with
      | zero =>
          have field0 : heapWithLocal.load .int64 parentBlock (Int.ofNat (8 + 8 * 0)) =
              some (.pointer childBlock 0) := by decide
          rw [field0] at field
          cases field
          exact Or.inr rfl
      | succ index =>
          rw [load_int64_none (heapWithLocal_cleared
            (Or.inl ⟨rfl, by simp only [Int.ofNat_eq_natCast]; omega⟩))] at field
          cases field
    · rw [load_int64_none (heapWithLocal_cleared
        (Or.inr ⟨rfl, by simp only [Int.ofNat_eq_natCast]; omega⟩))] at field
      cases field
  closedFixed block fixed index target member _ tagRead _ _ _ _ _ _ := by
    rcases member with rfl | rfl
    · have tagWord :
          Memory.dereferenceLocation ProjectionHeaderClight.signedIntType heapWithLocal
            parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) = some (.int 0) := by
        decide
      unfold Memory.dereference at tagRead
      rw [tagWord] at tagRead
      exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
    · have tagWord :
          Memory.dereferenceLocation ProjectionHeaderClight.signedIntType heapWithLocal
            childBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) = some (.int 0) := by
        decide
      unfold Memory.dereference at tagRead
      rw [tagWord] at tagRead
      exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  closedElements block size index target member _ tagRead _ _ _ _ _ := by
    rcases member with rfl | rfl
    · have tagWord :
          Memory.dereferenceLocation ProjectionHeaderClight.signedIntType heapWithLocal
            parentBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) = some (.int 0) := by
        decide
      unfold Memory.dereference at tagRead
      rw [tagWord] at tagRead
      exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
    · have tagWord :
          Memory.dereferenceLocation ProjectionHeaderClight.signedIntType heapWithLocal
            childBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) = some (.int 0) := by
        decide
      unfold Memory.dereference at tagRead
      rw [tagWord] at tagRead
      exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)
  closedCells block kind words index target member _ slots tagRead _ _ _ := by
    have tagWord :
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType heapWithLocal block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) = some (.int 0) := by
      rcases member with rfl | rfl <;> decide
    unfold Memory.dereference at tagRead
    rw [tagWord] at tagRead
    cases kind <;> cases slots <;>
      exact absurd (Value.int.inj (Option.some.inj tagRead)) (by decide)

/-- The release of the parent of `heapWithLocal` pushes the child and frees both blocks. -/
theorem release_with_local :
    ∃ final, ColdRelease heapWithLocal parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.next
        (.intro (tag := 0) (objectFields := 1) (by read_heap) (by decide)
          (by read_heap) (by decide)
          (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/--
The loop with its links frees the parent and the child of `heapWithLocal` and leaves the
4-byte local as it was: `ColdRelease.linked` over the two object blocks on
`release_with_local`, in a memory without `LinkReady` over all blocks whose count can be read
(`not_linkReady_readable`).
-/
theorem linkedRelease_with_local :
    ∃ final, LinkedColdRelease LinkEncoding.spaced heapWithLocal parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none ∧
      final.load .int32 cBlock 0 = some (.int 7) := by
  obtain ⟨_, run, parentFreed, childFreed⟩ := release_with_local
  obtain ⟨final, _, linkedRun, agree, _, _, frame⟩ :=
    ColdRelease.linked heapWithLocal_linkReady (Or.inl rfl) run
  have outside : ¬ heapObjects cBlock := by
    unfold heapObjects
    decide
  have kept : heapWithLocal.load .int32 cBlock 0 = some (.int 7) := by decide
  refine ⟨final, linkedRun, load_none_of_agree agree parentFreed,
    load_none_of_agree agree childFreed, ?_⟩
  rw [← (frame cBlock outside).load]
  exact kept

/-! ## A big number -/

/-- A count-1 big number, `m_tag = 250` (`LeanMPZ`), is released by `lean_del_core` on a big
number (`MpzRelease`) and its block freed. -/
theorem release_of_mpz :
    ∃ final, ColdRelease (leaf (SpecialTag.encode .mpz)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.mpz (.intro (by read_heap) (Option.eq_some_of_isSome (by decide))) .done),
    by decide⟩

/-- A block without a permission at byte 0 has no count that can be read. -/
theorem not_readable {memory : Memory.State} {block : Block}
    (cleared : memory.currentPermission block 0 = none) :
    ¬ memory.validAccess .int32 block 0 .readable = true := by
  intro readable
  simp only [Memory.State.validAccess, Memory.State.rangePermission, Memory.State.hasPermission,
    Memory.State.permissionAt, Bool.and_eq_true] at readable
  rw [show ((0 : Int) + Int.ofNat (Memory.chunkSize .int32) - 0).toNat = 3 + 1 from rfl]
    at readable
  simp only [Memory.allOffsets, cleared, Bool.false_and, Bool.false_eq_true, false_and] at readable

/-- A memory with the permissions of one allocation of 8 or 40 bytes and this size at byte `-8` of
`parentBlock` satisfies `LinkReady` over the blocks whose count can be read: `parentBlock` alone,
which has a writable 8-byte header. -/
theorem oneBlock_linkReady {memory : Memory.State} {size : Nat} (sizes : size = 8 ∨ size = 40)
    (permission : memory.currentPermission =
      (Memory.empty.allocate (-8) size).1.currentPermission)
    (sizeWord : memory.load .int64 parentBlock (-8) = some (.long (UInt64.ofNat size))) :
    LinkReady LinkEncoding.spaced
      (fun block => memory.validAccess .int32 block 0 .readable = true) memory := by
  have only : ∀ block, memory.validAccess .int32 block 0 .readable = true → block = parentBlock :=
    fun block readable => Classical.byContradiction fun other => not_readable (by
      rw [permission]
      show Memory.updateBlock (fun _ _ => none : Block → Int → Option Memory.Permission) .one _
        block 0 = none
      simp only [parentBlock] at other
      simp only [Memory.updateBlock, other, ↓reduceIte]) readable
  refine LinkReady.ofReadable (fun block readable => ?_) (fun block size readable read => ?_)
    (fun block readable => ?_) <;> obtain rfl := only block readable
  · have range : memory.rangePermission .current parentBlock 0 8 .writable =
        (Memory.empty.allocate (-8) size).1.rangePermission .current parentBlock 0 8 .writable := by
      simp only [Memory.State.rangePermission, Memory.State.hasPermission,
        Memory.State.permissionAt, permission]
    rw [range]
    rcases sizes with rfl | rfl <;> decide
  · rw [sizeWord] at read
    cases read
    rcases sizes with rfl | rfl <;> decide
  · decide

/-- `leaf 250` satisfies `LinkReady` over the blocks whose count can be read. -/
theorem mpzLeaf_linkReady :
    LinkReady LinkEncoding.spaced
      (fun block => (leaf (SpecialTag.encode .mpz)).validAccess .int32 block 0 .readable = true)
      (leaf (SpecialTag.encode .mpz)) :=
  oneBlock_linkReady (size := 8) (.inl rfl) rfl rfl

/--
The loop with its links frees the big number of `leaf 250`: `lean_del_core_other` frees the
block and keeps the empty worklist (`LinkedMpzRelease`). This is `ColdRelease.linked` on
`release_of_mpz`.
-/
theorem linkedRelease_of_mpz :
    ∃ final, LinkedColdRelease LinkEncoding.spaced (leaf (SpecialTag.encode .mpz)) parentBlock
        final ∧ final.load .int32 parentBlock 0 = none := by
  obtain ⟨_, run, freed⟩ := release_of_mpz
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked mpzLeaf_linkReady run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree freed⟩

/-- A store of the word at byte 16 keeps the header of a big number, whose release computes no size:
`SpecialHeader.iff_of_eq` asks for the capacity word of a string, an array and a scalar array
only. -/
theorem mpzHeader_of_storeWord {memory later : Memory.State} {block : Block} {word : Value}
    (stored : memory.store .int64 block 16 word = some later) :
    MpzHeader later block ↔ MpzHeader memory block :=
  SpecialHeader.iff_of_eq
    (by
      simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
        ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk]
      rw [Memory.State.load_store_other_same_block stored (.inr (by decide))])
    (Memory.State.load_store_other_same_block stored (.inr (by decide)))
    fun high => Memory.State.rangePermission_store stored .current block (-8) high .freeable

/--
`leaf 250` has the header of a big number at `parentBlock` (`MpzHeader`): the `m_tag` byte 250
and the size word 8 at byte `-8`, whose bytes are freeable.
-/
theorem mpzLeaf_mpzHeader : MpzHeader (leaf (SpecialTag.encode .mpz)) parentBlock :=
  ⟨by read_heap, ⟨8, by decide, by decide⟩, trivial⟩

/-- The headed ghost of every ghost reads the block of `leaf 250` as that ghost does. -/
example (ghost : MpzGhost) :
    ghost.headed.mpzOf (leaf (SpecialTag.encode .mpz)) parentBlock =
      ghost.mpzOf (leaf (SpecialTag.encode .mpz)) parentBlock := by
  simp only [MpzGhost.headed, mpzLeaf_mpzHeader, ↓reduceIte]

/-! ## A string and a scalar array -/

/--
The memory with a string or a scalar array at `parentBlock`, allocated by `malloc` with count 1: the
block of `size` bytes has `m_cs_sz` 0, `m_other` `other`, the `m_tag` of `kind` (249, `LeanString`,
or 248, `LeanScalarArray`) and the capacity 8 at byte 16.
-/
def scalarHeap (kind : SpecialTag) (other : Nat) (size : Int) : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc size
      let counted ← first.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let header ← counted.store .int32 parentBlock 4
        (.int (UInt32.ofNat (other * 0x10000 + SpecialTag.encode kind * 0x1000000)))
      header.store .int64 parentBlock 16 (.long 8))
    Memory.empty

/-- A count-1 string of capacity 8 is released by `lean_del_core` on a string (`ScalarRelease`),
which frees its block of `32 + 8` bytes and pushes nothing. -/
theorem release_of_string :
    ∃ final, ColdRelease (scalarHeap .string 0 40) parentBlock final ∧
      final.load .int32 parentBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.scalar (.intro (.inl rfl) (by read_heap) ⟨8, by decide, by decide⟩
        (Option.eq_some_of_isSome (by decide))) .done),
    by decide⟩

/-- A count-1 scalar array of capacity 8 is released by `lean_del_core` on a scalar array
(`ScalarRelease`), which frees its block and pushes nothing: with elements of one byte (`m_other` 1)
the block has `24 + 8` bytes, and with elements of 8 bytes and the linearity mark (`m_other` 0x88)
it has `24 + 8 * 8`. -/
theorem release_of_scalarArray :
    (∃ final, ColdRelease (scalarHeap .scalarArray 1 32) parentBlock final ∧
      final.load .int32 parentBlock 0 = none) ∧
    ∃ final, ColdRelease (scalarHeap .scalarArray 0x88 88) parentBlock final ∧
      final.load .int32 parentBlock 0 = none :=
  ⟨⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.scalar (.intro (.inr (.inl rfl)) (by read_heap) ⟨1, 8, by read_heap, by decide, by decide⟩
        (Option.eq_some_of_isSome (by decide))) .done),
    by decide⟩, _,
    .released (rc := 1) (by read_heap) (by decide)
      (.scalar (.intro (.inr (.inl rfl)) (by read_heap) ⟨0x88, 8, by read_heap, by decide, by decide⟩
        (Option.eq_some_of_isSome (by decide))) .done),
    by decide⟩

/--
The loop with its links frees the string of `scalarHeap`: `lean_del_core_other` frees the block and
keeps the empty worklist (`LinkedSpecialRelease`). This is `ColdRelease.linked` on
`release_of_string`.
-/
theorem linkedRelease_of_string :
    ∃ final, LinkedColdRelease LinkEncoding.spaced (scalarHeap .string 0 40) parentBlock final ∧
      final.load .int32 parentBlock 0 = none := by
  obtain ⟨_, run, freed⟩ := release_of_string
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked (oneBlock_linkReady (memory := scalarHeap .string 0 40) (size := 40)
      (.inr rfl) rfl rfl) run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree freed⟩

/-! ## A closure -/

/--
The memory with a closure at `parentBlock` and a leaf constructor at `childBlock`, both
allocated by `malloc` with count 1: the 32-byte closure has `m_cs_sz` 0 (as in
`ClosureBlockRelation`), `m_tag = 245` (`LeanClosure`), `m_num_fixed` 1 at byte 18 and its fixed
argument at byte 24, which points to the 8-byte leaf with `m_tag = 0`.
-/
def closureHeap : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 32
      let second ← first.malloc 8
      let closureCount ← second.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let closureHeader ← closureCount.store .int32 parentBlock 4
        (.int (UInt32.ofNat (SpecialTag.encode .closure * 0x1000000)))
      let fixedCount ← closureHeader.store .int16Unsigned parentBlock 18 (.int 1)
      let fixedArgument ← fixedCount.store .int64 parentBlock 24 (.pointer childBlock 0)
      let childCount ← fixedArgument.store .int32 childBlock 0 (.int (1 : Int32).toUInt32)
      childCount.store .int32 childBlock 4 (.int (UInt32.ofNat 8)))
    Memory.empty

/-- A count-1 closure is released by `lean_del_core` on a closure (`ClosureRelease`): the `dec`
of its fixed argument pushes the count-1 leaf, and the loop frees both blocks. -/
theorem release_of_closure :
    ∃ final, ColdRelease closureHeap parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.closure
        (.intro (fixed := 1) (by read_heap) (by decide) (by decide)
          (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/-- The permissions of `closureHeap` are those of its two allocations. -/
theorem closureHeap_currentPermission :
    closureHeap.currentPermission =
      ((Memory.empty.allocate (-8) 32).1.allocate (-8) 8).1.currentPermission :=
  rfl

/-- In a memory with the permissions of a 32-byte and then an 8-byte allocation, the only blocks
whose count can be read are `parentBlock` and `childBlock`. -/
theorem twoBlocks_readable {memory : Memory.State} {block : Block}
    (permission : memory.currentPermission =
      ((Memory.empty.allocate (-8) 32).1.allocate (-8) 8).1.currentPermission)
    (readable : memory.validAccess .int32 block 0 .readable = true) :
    block = parentBlock ∨ block = childBlock := by
  by_cases one : block = parentBlock
  · exact .inl one
  by_cases two : block = childBlock
  · exact .inr two
  refine absurd readable (not_readable ?_)
  rw [permission]
  show Memory.updateBlock
    (Memory.updateBlock (fun _ _ => none : Block → Int → Option Memory.Permission) .one _)
    (.bit0 .one) _ block 0 = none
  simp only [parentBlock, childBlock] at one two
  simp only [Memory.updateBlock, one, two, ↓reduceIte]

/-- A memory with the permissions of a 32-byte and then an 8-byte allocation and the size words 32
and 8 at byte `-8` of `parentBlock` and `childBlock` satisfies `LinkReady` over the blocks whose
count can be read: both have writable 8-byte headers. -/
theorem twoBlocks_linkReady {memory : Memory.State}
    (permission : memory.currentPermission =
      ((Memory.empty.allocate (-8) 32).1.allocate (-8) 8).1.currentPermission)
    (parentSize : memory.load .int64 parentBlock (-8) = some (.long 32))
    (childSize : memory.load .int64 childBlock (-8) = some (.long 8)) :
    LinkReady LinkEncoding.spaced
      (fun block => memory.validAccess .int32 block 0 .readable = true) memory := by
  refine LinkReady.ofReadable (fun block readable => ?_) (fun block size readable read => ?_)
    (fun block readable => ?_)
  · have range : memory.rangePermission .current block 0 8 .writable =
        ((Memory.empty.allocate (-8) 32).1.allocate (-8) 8).1.rangePermission .current block 0 8
          .writable := by
      simp only [Memory.State.rangePermission, Memory.State.hasPermission,
        Memory.State.permissionAt, permission]
    rw [range]
    rcases twoBlocks_readable permission readable with rfl | rfl <;> decide
  · rcases twoBlocks_readable permission readable with rfl | rfl
    · rw [parentSize] at read
      cases read
      decide
    · rw [childSize] at read
      cases read
      decide
  · rcases twoBlocks_readable permission readable with rfl | rfl <;> decide

/-- The only blocks of `closureHeap` whose count can be read are the closure and the leaf. -/
theorem closureHeap_readable {block : Block}
    (readable : closureHeap.validAccess .int32 block 0 .readable = true) :
    block = parentBlock ∨ block = childBlock :=
  twoBlocks_readable closureHeap_currentPermission readable

/-- `closureHeap` satisfies `LinkReady` over the blocks whose count can be read: the closure and
the leaf have writable 8-byte headers and size words 32 and 8 at byte `-8`. -/
theorem closureHeap_linkReady :
    LinkReady LinkEncoding.spaced
      (fun block => closureHeap.validAccess .int32 block 0 .readable = true) closureHeap :=
  twoBlocks_linkReady closureHeap_currentPermission rfl rfl

/--
The loop with its links frees the closure of `closureHeap` and the leaf its fixed argument
names: `lean_del_core_other` pushes the leaf with a link (`LinkedClosureRelease`). This is
`ColdRelease.linked` on `release_of_closure`.
-/
theorem linkedRelease_of_closure :
    ∃ final, LinkedColdRelease LinkEncoding.spaced closureHeap parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none := by
  obtain ⟨_, run, parentFreed, childFreed⟩ := release_of_closure
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked closureHeap_linkReady run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree parentFreed,
    load_none_of_agree agree childFreed⟩

/-! ## An array -/

/--
The memory with an array at `parentBlock` and a leaf constructor at `childBlock`, both allocated
by `malloc` with count 1: the 32-byte array has `m_cs_sz` 0 and `m_other` 0, `m_tag = 246`
(`LeanArray`), `m_size` 1 at byte 8, `m_capacity` 1 at byte 16 and its element at byte 24, which
points to the 8-byte leaf with `m_tag = 0`.
-/
def arrayHeap : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 32
      let second ← first.malloc 8
      let arrayCount ← second.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let arrayHeader ← arrayCount.store .int32 parentBlock 4
        (.int (UInt32.ofNat (SpecialTag.encode .array * 0x1000000)))
      let size ← arrayHeader.store .int64 parentBlock 8 (.long 1)
      let capacity ← size.store .int64 parentBlock 16 (.long 1)
      let element ← capacity.store .int64 parentBlock 24 (.pointer childBlock 0)
      let childCount ← element.store .int32 childBlock 0 (.int (1 : Int32).toUInt32)
      childCount.store .int32 childBlock 4 (.int (UInt32.ofNat 8)))
    Memory.empty

/-- A count-1 array is released by `lean_del_core` on an array (`ArrayRelease`): the `dec` of its
one element pushes the count-1 leaf, and the loop frees both blocks. -/
theorem release_of_array :
    ∃ final, ColdRelease arrayHeap parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.array
        (.intro (size := 1) (by read_heap) (by decide)
          (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
          ⟨1, by decide, by decide⟩ (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/-- The permissions of `arrayHeap` are those of its two allocations. -/
theorem arrayHeap_currentPermission :
    arrayHeap.currentPermission =
      ((Memory.empty.allocate (-8) 32).1.allocate (-8) 8).1.currentPermission :=
  rfl

/--
The loop with its links frees the array of `arrayHeap` and the leaf its element names:
`lean_del_core_other` pushes the leaf with a link (`LinkedArrayRelease`). This is
`ColdRelease.linked` on `release_of_array`, over `twoBlocks_linkReady`.
-/
theorem linkedRelease_of_array :
    ∃ final, LinkedColdRelease LinkEncoding.spaced arrayHeap parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none := by
  obtain ⟨_, run, parentFreed, childFreed⟩ := release_of_array
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked (twoBlocks_linkReady arrayHeap_currentPermission rfl rfl)
      run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree parentFreed,
    load_none_of_agree agree childFreed⟩

/-- The block of the second leaf of `pairHeap`. -/
def secondChildBlock : Block :=
  .bit1 .one

/--
The memory with an array of two leaves, all three allocated by `malloc` with count 1: the 40-byte
array at `parentBlock` has `m_tag = 246` (`LeanArray`), `m_size` and `m_capacity` 2 and its elements
at bytes 24 and 32, which point to the 8-byte leaves at `childBlock` and `secondChildBlock`.
-/
def pairHeap : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 40
      let second ← first.malloc 8
      let third ← second.malloc 8
      let arrayCount ← third.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let arrayHeader ← arrayCount.store .int32 parentBlock 4
        (.int (UInt32.ofNat (SpecialTag.encode .array * 0x1000000)))
      let size ← arrayHeader.store .int64 parentBlock 8 (.long 2)
      let capacity ← size.store .int64 parentBlock 16 (.long 2)
      let element ← capacity.store .int64 parentBlock 24 (.pointer childBlock 0)
      let elements ← element.store .int64 parentBlock 32 (.pointer secondChildBlock 0)
      let childCount ← elements.store .int32 childBlock 0 (.int (1 : Int32).toUInt32)
      let childHeader ← childCount.store .int32 childBlock 4 (.int (UInt32.ofNat 8))
      let secondCount ← childHeader.store .int32 secondChildBlock 0 (.int (1 : Int32).toUInt32)
      secondCount.store .int32 secondChildBlock 4 (.int (UInt32.ofNat 8)))
    Memory.empty

/-- **The release of a count-1 array of two count-1 constructors frees all three blocks**: the `dec`
of each element in order pushes its leaf (`ArrayRelease`), and the loop frees the second leaf, which
it pushed last, before the first. -/
theorem release_of_pair :
    ∃ final, ColdRelease pairHeap parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none ∧
        final.load .int32 secondChildBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.array
        (.intro (size := 2) (by read_heap) (by decide)
          (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap))
            (.next (by decide) (by decide) (.last (block := secondChildBlock) (by read_heap))
              .done))
          ⟨2, by decide, by decide⟩ (Option.eq_some_of_isSome (by decide)))
        (.next (block := secondChildBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          (.next (block := childBlock)
            (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
              (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
            .done))),
    by decide, by decide, by decide⟩

/-! ## A thunk and a reference -/

/--
The memory with a thunk or a reference at `parentBlock` and a leaf constructor at `childBlock`,
both allocated by `malloc` with count 1: the parent has the `m_tag` of `kind` (251, `LeanThunk`, or
253, `LeanRef`), the word `value` at byte 8 (`m_value`) and the word `closure` at byte 16
(`m_closure`, which a reference does not have), and the 8-byte leaf has `m_tag = 0`.
-/
def cellHeap (kind : SpecialTag) (value closure : Value) : Memory.State :=
  Option.getD
    (do
      let first ← Memory.empty.malloc 32
      let second ← first.malloc 8
      let cellCount ← second.store .int32 parentBlock 0 (.int (1 : Int32).toUInt32)
      let cellHeader ← cellCount.store .int32 parentBlock 4
        (.int (UInt32.ofNat (SpecialTag.encode kind * 0x1000000)))
      let valueWord ← cellHeader.store .int64 parentBlock 8 value
      let closureWord ← valueWord.store .int64 parentBlock 16 closure
      let childCount ← closureWord.store .int32 childBlock 0 (.int (1 : Int32).toUInt32)
      childCount.store .int32 childBlock 4 (.int (UInt32.ofNat 8)))
    Memory.empty

/-- A count-1 forced thunk is released by `lean_del_core` on a thunk (`CellRelease`): its closure
word is null and is skipped, the `dec` of its value pushes the count-1 leaf, and the loop frees both
blocks. -/
theorem release_of_forcedThunk :
    ∃ final, ColdRelease (cellHeap .thunk (.pointer childBlock 0) (.long 0)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.cell
        (.intro (kind := .thunk) rfl (by read_heap)
          (.null (by decide)
            (.drop
              (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
              .done))
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/-- A count-1 thunk that was not forced is released with its closure: the `dec` of its closure word
pushes the count-1 leaf, its value word is null and is skipped, and the loop frees both blocks. -/
theorem release_of_unforcedThunk :
    ∃ final, ColdRelease (cellHeap .thunk (.long 0) (.pointer childBlock 0)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.cell
        (.intro (kind := .thunk) rfl (by read_heap)
          (.drop
            (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
            (.null (by decide) .done))
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/-- A count-1 reference is released by `lean_del_core` on a reference (`CellRelease`): the `dec` of
its value pushes the count-1 leaf, and the loop frees both blocks. -/
theorem release_of_ref :
    ∃ final, ColdRelease (cellHeap .ref (.pointer childBlock 0) (.long 0)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none :=
  ⟨_,
    .released (rc := 1) (by read_heap) (by decide)
      (.cell
        (.intro (kind := .ref) rfl (by read_heap)
          (.drop
            (.next (by decide) (by decide) (.last (block := childBlock) (by read_heap)) .done)
            .done)
          (Option.eq_some_of_isSome (by decide)))
        (.next (block := childBlock)
          (.intro (tag := 0) (objectFields := 0) (by read_heap) (by decide)
            (by read_heap) (by decide) .done (Option.eq_some_of_isSome (by decide)))
          .done)),
    by decide, by decide⟩

/--
The loop with its links frees the reference of `cellHeap` and the leaf its value names:
`lean_del_core_other` pushes the leaf with a link (`LinkedCellRelease`). This is
`ColdRelease.linked` on `release_of_ref`, over `twoBlocks_linkReady`.
-/
theorem linkedRelease_of_ref :
    ∃ final, LinkedColdRelease LinkEncoding.spaced
        (cellHeap .ref (.pointer childBlock 0) (.long 0)) parentBlock final ∧
      final.load .int32 parentBlock 0 = none ∧ final.load .int32 childBlock 0 = none := by
  obtain ⟨_, run, parentFreed, childFreed⟩ := release_of_ref
  obtain ⟨final, _, linkedRun, agree, _⟩ :=
    ColdRelease.linked
      (twoBlocks_linkReady (memory := cellHeap .ref (.pointer childBlock 0) (.long 0)) rfl rfl rfl)
      run.count_readable run
  exact ⟨final, linkedRun, load_none_of_agree agree parentFreed,
    load_none_of_agree agree childFreed⟩

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Checks

namespace CertiLean.Runtime.KeptFieldsChecks

open CertiLean.Runtime

/-- A constructor without fields at single-threaded count `count`. -/
def leaf (count : Nat) : HeapObject where
  header := { references := .singleThreaded count, tag := 1, other := 0 }
  payload := .constructor [] [] []

/-- A constructor of count 1 whose object fields are `fields`. -/
def parent (fields : List Value) : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := fields.length }
  payload := .constructor fields [] []

/--
The source state with `parent fields` at address 0, the leaf of count `count` at address 1,
and the parent bound to the free variable `x`.
-/
def state (fields : List Value) (count : Nat) : State where
  locals := fun _ => some (.heap 0)
  heap := (Heap.empty.insert 0 (parent fields)).insert 1 (leaf count)
  next := 2

/-- One field naming the leaf of count 2: the release keeps it. -/
example : KeptFields (state [.heap 1, .tagged 3] 2) [.heap 1, .tagged 3] := by
  intro address member
  simp only [List.mem_cons, Value.heap.injEq, reduceCtorEq, List.not_mem_nil, or_false]
    at member
  subst member
  exact ⟨leaf 2, rfl, .inr (.inr ⟨2, rfl, by decide⟩)⟩

/-- Two fields naming the leaf of count 2: the second decrement frees it. -/
example : ¬ KeptFields (state [.heap 1, .heap 1] 2) [.heap 1, .heap 1] := by
  intro kept
  obtain ⟨object, lookup, counted⟩ := kept 1 (List.mem_cons_self ..)
  obtain rfl : leaf 2 = object := Option.some.inj lookup
  rcases counted with uncounted | stuck | ⟨references, single, below⟩
  · cases uncounted
  · cases stuck
  · cases single
    exact absurd below (by decide)

/-- One field naming the leaf of count 1: the release frees it. -/
example : ¬ KeptFields (state [.heap 1] 1) [.heap 1] := by
  intro kept
  obtain ⟨object, lookup, counted⟩ := kept 1 (List.mem_cons_self ..)
  obtain rfl : leaf 1 = object := Option.some.inj lookup
  rcases counted with uncounted | stuck | ⟨references, single, below⟩
  · cases uncounted
  · cases stuck
  · cases single
    exact absurd below (by decide)

/--
The source release of the parent with one field naming the leaf of count 2 and one tagged
field erases the parent and leaves the leaf at count 1.
-/
example :
    SynchronousRelease [.heap 0] (state [.heap 1, .tagged 3] 2) []
      (((state [.heap 1, .tagged 3] 2).eraseObject 0).replaceObject 1
        ((leaf 2).withReferences (.singleThreaded 1))) :=
  .tail (.final (object := parent [.heap 1, .tagged 3]) rfl .singleThreaded rfl)
    (.tail (.nonfinal (object := leaf 2) rfl rfl)
      (.tail (.tagged 3 [] _) (.refl _ _)))

/-- `heapCount` counts the heap fields. -/
example : heapCount [.heap 1, .tagged 3, .heap 1] = 2 := rfl

end CertiLean.Runtime.KeptFieldsChecks

namespace CertiLean.Runtime.RcModel

/- Adapted from Lean 4 v4.35.0 tests/elab/rc_model.lean (Apache 2.0).
See CertiLean/Runtime/RefCount/Machine.lean for provenance and changes. -/
/-!
Concrete sequences, to pin down that the model is not vacuous. Upstream proves them with
{lit}`native_decide`; here the {name}`USize` amounts are first read as numbers, after which
{lit}`decide` evaluates the rest in the kernel.
-/

/-- Ordinary reference counting: the object is freed exactly when the last reference goes. -/
example : run (some 3) [.inc 2, .dec, .dec, .dec, .dec] = some 1 := by
  simp only [run, Option.bind, Op.apply, incRefN_ofNat 3 (k := 2) (by decide)]
  decide
example : run (some 3) [.inc 2, .dec, .dec, .dec, .dec, .dec] = none := by
  simp only [run, Option.bind, Op.apply, incRefN_ofNat 3 (k := 2) (by decide)]
  decide

/--
One increment can overflow a live count. The implementation freezes at {name}`LEAN_RC_STUCK_ST`,
where no drop frees it again; the count that cannot overflow goes on tracking, and the two never
meet again.
-/
example : run (some 1) [.inc 0x7fffffff, .dec, .dec] = some LEAN_RC_STUCK_ST := by
  have hbig : (0x7fffffff : USize) > LEAN_RC_INC_MAX := by
    rw [GT.gt, USize.lt_iff_toNat_lt, toNat_LEAN_RC_INC_MAX, toNat_ofNat_usize (by decide)]
    decide
  have hover : (0x7fffffff : USize) > (Int32.maxValue - 1).toUInt32.toUSize := by
    rw [GT.gt, USize.lt_iff_toNat_lt, UInt32.toNat_toUSize, toNat_ofNat_usize (by decide)]
    decide
  have hinc : incRefN 1 0x7fffffff = LEAN_RC_STUCK_ST := by
    rw [incRefN_eq]
    simp only [hbig, ↓reduceIte, incRefHugeN, show isSt 1 = true by decide, hover]
  simp only [run, Option.bind, Op.apply, hinc, LEAN_RC_STUCK_ST_eq]
  decide
example : runIdeal (some 1) [.inc 0x7fffffff, .dec, .dec] = some 0x7ffffffe := by
  simp only [runIdeal, Option.bind, Op.applyIdeal, toNat_ofNat_usize (k := 0x7fffffff) (by decide)]
  decide

/--
The never-freed range is wide enough to move around in: a count in the band between the two
thresholds still takes increments. That is why {name}`run_never_frees` can only say the count stays
in the range, not that it stays put.
-/
example : run (some LEAN_RC_STICKY_DROP) [.inc 1] = some (LEAN_RC_STICKY_DROP - 1) := by
  simp only [run, Option.bind, Op.apply, incRefN_ofNat LEAN_RC_STICKY_DROP (k := 1) (by decide)]
  decide

/-- Sharing an object whose single-threaded count wrapped freezes it as a shared count. -/
example : markMtRc (incRefN Int32.maxValue 1) = LEAN_RC_STICKY := by
  rw [incRefN_ofNat Int32.maxValue (k := 1) (by decide)]
  simp only [markMtRc, isUnshared, LEAN_RC_STUCK_ST_eq]
  decide

/--
Sharing a count too large for the live thread-shared range freezes it at the same count, rather than
where negating it lands, among the overflowed single-threaded counts.
-/
example : markMtRc Int32.maxValue = LEAN_RC_STICKY := by
  simp only [markMtRc, isUnshared, LEAN_RC_STUCK_ST_eq]
  decide

end CertiLean.Runtime.RcModel
