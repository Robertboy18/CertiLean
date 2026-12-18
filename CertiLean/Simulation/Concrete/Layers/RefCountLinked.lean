/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad
import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# The deletion loop of `lean_dec_ref_cold` with its worklist links

`RefCountRuntimeLayer.ColdRelease` does not write the worklist links of the Lean 4.35 deletion
loop. This file states the loop of the machine code of `lean_dec_ref_cold` with its
links (`LinkedColdRelease`), for any injective assignment of nonzero addresses to blocks
(`LinkEncoding`):

* a push (`533-53e`) stores the address of the worklist head, 0 for an empty worklist, in
  header bytes 0..5 of the pushed block and writes bytes 6 and 7 back, an 8-byte store that
  needs write permission (`LinkStore`);
* after each `lean_del_core` the pop (`56d`, masked at `570`) loads the link of the new head
  (`LinkPop`), so each block of the worklist argument of `LinkedCascade` after the head is the
  block the link of the block before it decodes to (`LinkLoad.unique`);
* a thread-shared root gets the count 0 (`lock incl`), the counts and header fields are read
  from the memory these stores leave, and `mi_free` releases the block as CompCert's `free`
  does (`Memory.State.mallocFree`): from byte -8 to the size word that `malloc` stored there;
* a big number (`m_tag` 250) goes to `lean_del_core_other` (`578-57e`), which releases its limbs
  outside the Clight memory, frees the block by `mi_free` and keeps the worklist
  (`LinkedSpecialRelease`, `LinkedMpzRelease`);
* a closure (`m_tag` 245) goes to `lean_del_core_other`, which runs `dec` on its fixed arguments
  with the same pushes and frees the block by `mi_free` (`LinkedClosureRelease`);
* an array (`m_tag` 246) goes to `lean_del_core_other`, which runs `dec` on its elements with the
  same pushes and frees the block by `mi_free_size` (`LinkedArrayRelease`);
* a string (`m_tag` 249) or a scalar array (`m_tag` 248) goes to `lean_del_core_other`, which
  frees the block by `mi_free_size` and keeps the worklist (`LinkedSpecialRelease`).

Every field drop carries the worklist condition `fieldFresh`.

`LinkedColdRelease.coldRelease`: every run of the linked loop is a `ColdRelease` run whose
final memory has the same permissions and frontier and the same contents except in header
bytes 0..5 of blocks whose 8 header bytes both runs leave without permission. So under the
worklist condition no link byte is read as a count or a header field: the field drops read
counts only of blocks that are neither queued nor freed, and `lean_del_core` reads only
`m_other` and `m_tag` (bytes 6 and 7), which a link store rewrites with their own value.

`ColdRelease.linked` is the converse: from a memory with a set of Lean object blocks that contains
the released block, where every object block whose count can be read has a writable 8-byte header, a
size word at byte -8 of at least 8 and an address below `2 ^ 48`, and every object field of an
object block (a constructor field, a fixed argument of a closure or an element of an array) that
points to a block whose count can be read points to an object block (`LinkReady`), every
`ColdRelease` run is a run of the linked loop, with the same relation between the final memories,
that leaves every block outside the set as it was. Other storage, such as a 4-byte local of a
generated function, needs no object header. `LinkReady.ofReadable` gives `LinkReady` over all blocks
whose count can be read from the three header conditions.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-! ## Block addresses -/

/--
The machine addresses of blocks, which the worklist links hold: `address block` is the address
of the first header byte of `block` in the running program. Different blocks have different
addresses, and no block has the address 0, the null pointer that ends the worklist.
-/
structure LinkEncoding where
  /-- The address of the first header byte of each block. -/
  address : Block → Nat
  /-- Different blocks have different addresses. -/
  injective : ∀ {first second : Block}, address first = address second → first = second
  /-- No block is at the null address. -/
  positive : ∀ block, 0 < address block

namespace LinkEncoding

/-- The worklist head register (`rbx` in `lean_dec_ref_cold.s`): 0 for the empty worklist, the
address of the head block otherwise. -/
def headAddress (encoding : LinkEncoding) : Option Block → Nat
  | none => 0
  | some block => encoding.address block

/-- Different worklist heads have different head addresses. -/
theorem headAddress_injective (encoding : LinkEncoding) {first second : Option Block}
    (same : encoding.headAddress first = encoding.headAddress second) : first = second := by
  cases first with
  | none =>
      cases second with
      | none => rfl
      | some second =>
          exact absurd same (Nat.ne_of_lt (encoding.positive second))
  | some first =>
      cases second with
      | none =>
          exact absurd same (Nat.ne_of_gt (encoding.positive first))
      | some second =>
          exact congrArg some (encoding.injective same)

/-- Block `n` at address `16 n`, the spacing of mimalloc's smallest size class. -/
def spaced : LinkEncoding where
  address block := 16 * block.toNat
  injective same := Clight.Positive.toNat_injective (by omega)
  positive block := by have := Clight.Positive.toNat_pos block; omega

end LinkEncoding

/-! ## The loop with its links -/

/--
`set_next(c, todo)` as `lean_dec_ref_cold.s:533-53e` runs it on a pushed block, when the
worklist head is `next`: the 8-byte store at `block` of `(*(uint16_t *)(block + 6) << 48) |
head`. It writes the 6 little-endian bytes of the address of `next` (0 for the empty worklist)
into header bytes 0..5 and writes header bytes 6 and 7 back; the address is below `2 ^ 48`, so
the `or` does not reach them. The store needs write permission on the 8 header bytes.
-/
def LinkStore (encoding : LinkEncoding) (memory : Memory.State) (block : Block)
    (next : Option Block) (later : Memory.State) : Prop :=
  encoding.headAddress next < 2 ^ 48 ∧
    memory.storeBytes block 0
      (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress next)) ++
        [memory.contents block 6, memory.contents block 7]) = some later

/--
The pop of `lean_dec_ref_cold.s:56d-570` at the worklist head `block`: the 8-byte load at
`block` (`56d`), masked to its low 48 bits (`570`), is the address of `next`, the worklist head
after `block` (0 when the worklist ends with `block`). The load needs read permission on the 8
header bytes and concrete bytes in header bytes 0..5; the mask drops bytes 6 and 7.
-/
def LinkLoad (encoding : LinkEncoding) (memory : Memory.State) (block : Block)
    (next : Option Block) : Prop :=
  ∃ cells link, memory.loadBytes block 0 8 = some cells ∧
    Memory.projectBytes (cells.take 6) = some link ∧
    Memory.natOfBytes link = encoding.headAddress next

/-- The stored link determines the next block: two pops of the same block in the same memory
give the same next block. -/
theorem LinkLoad.unique {encoding : LinkEncoding} {memory : Memory.State} {block : Block}
    {first second : Option Block} (loadFirst : LinkLoad encoding memory block first)
    (loadSecond : LinkLoad encoding memory block second) : first = second := by
  obtain ⟨cells, link, loaded, projected, decoded⟩ := loadFirst
  obtain ⟨cells', link', loaded', projected', decoded'⟩ := loadSecond
  rw [loaded] at loaded'
  cases loaded'
  rw [projected] at projected'
  cases projected'
  exact encoding.headAddress_injective (decoded.symm.trans decoded')

/--
The pop before `lean_del_core` runs on the next worklist head (`lean_dec_ref_cold.s:565-573`):
nothing when the worklist is empty, and otherwise the link of its head, which is the address of
the head after it.
-/
def LinkPop (encoding : LinkEncoding) (memory : Memory.State) : List Block → Prop
  | [] => True
  | head :: rest => LinkLoad encoding memory head rest.head?

/--
`dec(c, todo)` of the loop (`lean_dec_ref_cold.s:51d-553`): as `FieldDrop`, except that a push
writes the address of the worklist head into the pushed block (`last`, and `threadedLast` for
a thread-shared count of -1, which `lock incl` first moves to 0).
-/
inductive LinkedFieldDrop (encoding : LinkEncoding) (memory : Memory.State) (todo : List Block) :
    Value → Memory.State → List Block → Prop
  | scalar {word : UInt64} (odd : word % 2 = 1) :
      LinkedFieldDrop encoding memory todo (.long word) memory todo
  | shared {block : Block} {rc : Int32} {later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (above : 1 < rc)
      (store : memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some later) :
      LinkedFieldDrop encoding memory todo (.pointer block Offset.zero) later todo
  | last {block : Block} {later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero 1)
      (link : LinkStore encoding memory block todo.head? later) :
      LinkedFieldDrop encoding memory todo (.pointer block Offset.zero) later (block :: todo)
  | neverFreed {block : Block} {rc : Int32}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (notAbove : ¬ 1 < rc)
      (notOne : rc ≠ 1)
      (frozen : rc.toUInt32 ≤ RcModel.LEAN_RC_STICKY_DROP.toUInt32) :
      LinkedFieldDrop encoding memory todo (.pointer block Offset.zero) memory todo
  | threaded {block : Block} {rc : Int32} {later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (notAbove : ¬ 1 < rc)
      (notOne : rc ≠ 1)
      (live : RcModel.LEAN_RC_STICKY_DROP.toUInt32 < rc.toUInt32)
      (notLast : rc ≠ -1)
      (store : memory.store .int32 block 0 (.int (rc + 1).toUInt32) = some later) :
      LinkedFieldDrop encoding memory todo (.pointer block Offset.zero) later todo
  | threadedLast {block : Block} {stored later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero (-1))
      (store : memory.store .int32 block 0 (.int 0) = some stored)
      (link : LinkStore encoding stored block todo.head? later) :
      LinkedFieldDrop encoding memory todo (.pointer block Offset.zero) later (block :: todo)

/-- `dec` on the object fields of the block, in order, under the worklist condition, as
`FieldDrops`. -/
inductive LinkedFieldDrops (encoding : LinkEncoding) (block : Block) :
    Nat → Nat → Memory.State → List Block → Memory.State → List Block → Prop
  | done {index : Nat} {memory : Memory.State} {todo : List Block} :
      LinkedFieldDrops encoding block index 0 memory todo memory todo
  | next {index count : Nat} {memory middle later : Memory.State}
      {todo middleTodo laterTodo : List Block} {field : Value}
      (read : memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some field)
      (fresh : fieldFresh block todo field = true)
      (drop : LinkedFieldDrop encoding memory todo field middle middleTodo)
      (rest : LinkedFieldDrops encoding block (index + 1) count middle middleTodo later laterTodo) :
      LinkedFieldDrops encoding block index (count + 1) memory todo later laterTodo

/--
`lean_del_core` on a constructor block in the loop (`lean_dec_ref_cold.s:4f0-565`): it reads
the header word at byte 4 for `m_tag` and `m_other`, runs `dec` on the object fields and calls
`mi_free`, which releases the block as CompCert's `free` does (`Memory.State.mallocFree`): it
reads the size word `size` at byte -8 that `malloc` stored, at least the 8 header bytes, and
frees the bytes from -8 to `size`. Bytes 4 and 5 of the header word, which a link overwrites,
held bytes in the memory `initial` where `lean_dec_ref_cold` started.
-/
inductive LinkedConstructorRelease (encoding : LinkEncoding) (initial memory : Memory.State) (block : Block)
    (todo : List Block) : Memory.State → List Block → Prop
  | intro {tag objectFields : Nat} {size : UInt64} {dropped finalMemory : Memory.State}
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
      (headerBytes :
        (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b)
      (drops : LinkedFieldDrops encoding block 0 objectFields memory todo dropped laterTodo)
      (sizeWord : dropped.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : dropped.mallocFree block = some finalMemory) :
      LinkedConstructorRelease encoding initial memory block todo finalMemory laterTodo

/--
`lean_del_core` in the loop on a block of the special kind `kind` that names no object: a big
number (`m_tag` 250, `LeanMPZ`, `SpecialTag.encode .mpz`), a string (249, `LeanString`) or a
scalar array (248, `LeanScalarArray`). `lean_dec_ref_cold.s:4f0-4fb` reads the header word at
byte 4 and sends `m_tag` to `lean_del_core_other` (`578-57e`, with the worklist head in `rdx`).
Its jump table entry for 250 (`lean_del_core_other.s:a289-a2a0`) runs `mpz::~mpz` on the value
at byte 8, which releases the limbs outside the Clight memory, and calls `mi_free`; its entries
for a string (`a21c-a224`) and a scalar array (`a336-a346`) compute the size of the block from
its capacity and call `mi_free_size` (`a3b3`). Both release the block as CompCert's `free` does
(`Memory.State.mallocFree`): they read the size word `size` at byte -8 that `malloc` stored, at
least the 8 header bytes, and free the bytes from -8 to `size`. The entry returns the worklist
head unchanged (`a3e9`), so the loop pops the rest of the worklist (`583-589`). Bytes 4 and 5 of
the header word, which a link overwrites, held bytes in the memory `initial` where
`lean_dec_ref_cold` started.
-/
inductive LinkedSpecialRelease (kind : SpecialTag) (initial memory : Memory.State) (block : Block) :
    Memory.State → Prop
  | intro {size : UInt64} {finalMemory : Memory.State}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode kind))))
      (headerBytes :
        (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b)
      (sizeWord : memory.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : memory.mallocFree block = some finalMemory) :
      LinkedSpecialRelease kind initial memory block finalMemory

/-- `lean_del_core` on a big number in the loop (`LinkedSpecialRelease` at `m_tag` 250). -/
abbrev LinkedMpzRelease : Memory.State → Memory.State → Block → Memory.State → Prop :=
  LinkedSpecialRelease .mpz

/--
`lean_del_core` on a closure in the loop: `lean_dec_ref_cold.s:4f0-4fb` reads the header word at
byte 4 and sends `m_tag` 245 (`LeanClosure`, `SpecialTag.encode .closure`) to
`lean_del_core_other` (`578-57e`, with the worklist head in `rdx`), whose jump table entry for 245
(`lean_del_core_other.s:a229-a287`) reads `m_num_fixed`, the 16-bit field at byte 18, and runs
`dec` on the fixed arguments at bytes 24, 32, …, the 8-byte words with index 2 and on, in order,
with the same pushes as the loop, and calls `mi_free` (`a3a0-a3b3`), which releases the block as
CompCert's `free` does (`Memory.State.mallocFree`): it reads the size word `size` at byte -8 that
`malloc` stored, at least the 8 header bytes, and frees the bytes from -8 to `size`. It returns
the new worklist head (`a3e9`), so the loop pops it (`583-589`). Bytes 4 and 5 of the header
word, which a link overwrites, held bytes in the memory `initial` where `lean_dec_ref_cold`
started.
-/
inductive LinkedClosureRelease (encoding : LinkEncoding) (initial memory : Memory.State)
    (block : Block) (todo : List Block) : Memory.State → List Block → Prop
  | intro {fixed : Nat} {size : UInt64} {dropped finalMemory : Memory.State}
      {laterTodo : List Block}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode .closure))))
      (fixedRead : memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat fixed)))
      (fixedFit : fixed < UInt32.size)
      (headerBytes :
        (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b)
      (drops : LinkedFieldDrops encoding block 2 fixed memory todo dropped laterTodo)
      (sizeWord : dropped.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : dropped.mallocFree block = some finalMemory) :
      LinkedClosureRelease encoding initial memory block todo finalMemory laterTodo

/--
`lean_del_core` on an array in the loop: `lean_dec_ref_cold.s:4f0-4fb` reads the header word at
byte 4 and sends `m_tag` 246 (`LeanArray`, `SpecialTag.encode .array`) to `lean_del_core_other`
(`578-57e`, with the worklist head in `rdx`), whose jump table entry for 246
(`lean_del_core_other.s:a2a5-a311`) reads `m_size`, the 64-bit word at byte 8, and runs `dec` on
the elements at bytes 24, 32, …, the 8-byte words with index 2 and on, in order, with the same
pushes as the loop, and calls `mi_free_size` (`a3b3`), which releases the block as CompCert's
`free` does (`Memory.State.mallocFree`): it reads the size word `size` at byte -8 that `malloc`
stored, at least the 8 header bytes, and frees the bytes from -8 to `size`. It returns the new
worklist head (`a3e9`), so the loop pops it (`583-589`). Bytes 4 and 5 of the header word, which
a link overwrites, held bytes in the memory `initial` where `lean_dec_ref_cold` started.
-/
inductive LinkedArrayRelease (encoding : LinkEncoding) (initial memory : Memory.State)
    (block : Block) (todo : List Block) : Memory.State → List Block → Prop
  | intro {elements size : UInt64} {dropped finalMemory : Memory.State}
      {laterTodo : List Block}
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode .array))))
      (sizeRead : memory.load .int64 block 8 = some (.long elements))
      (headerBytes :
        (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b)
      (drops : LinkedFieldDrops encoding block 2 elements.toNat memory todo dropped laterTodo)
      (sizeWord : dropped.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : dropped.mallocFree block = some finalMemory) :
      LinkedArrayRelease encoding initial memory block todo finalMemory laterTodo

/--
The loop of `lean_dec_ref_cold.s:4f0-589`: `lean_del_core` on the worklist head (a constructor,
`next`, a big number, `mpz`, a closure, `closure`, a string or scalar array, `scalar`, or an array,
`array`) until the worklist is empty. The list argument is the worklist: its head is the block in
`rdi`, and each block after it is the one whose address the link of the block before it holds. After
each `lean_del_core` the pop (`LinkPop`) loads the link of the new head from its header and masks
it, and the block it gives is the next element of the list, so each block is the one the stored link
decodes to (`LinkLoad.unique`).
-/
inductive LinkedCascade (encoding : LinkEncoding) (initial : Memory.State) :
    Memory.State → List Block → Memory.State → Prop
  | done {memory : Memory.State} : LinkedCascade encoding initial memory [] memory
  | next {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : LinkedConstructorRelease encoding initial memory block todo middle laterTodo)
      (pop : LinkPop encoding middle laterTodo)
      (rest : LinkedCascade encoding initial middle laterTodo finalMemory) :
      LinkedCascade encoding initial memory (block :: todo) finalMemory
  | mpz {memory middle finalMemory : Memory.State} {block : Block} {todo : List Block}
      (release : LinkedMpzRelease initial memory block middle)
      (pop : LinkPop encoding middle todo)
      (rest : LinkedCascade encoding initial middle todo finalMemory) :
      LinkedCascade encoding initial memory (block :: todo) finalMemory
  | closure {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : LinkedClosureRelease encoding initial memory block todo middle laterTodo)
      (pop : LinkPop encoding middle laterTodo)
      (rest : LinkedCascade encoding initial middle laterTodo finalMemory) :
      LinkedCascade encoding initial memory (block :: todo) finalMemory
  | scalar {memory middle finalMemory : Memory.State} {block : Block} {todo : List Block}
      {kind : SpecialTag} (scalarKind : kind = .string ∨ kind = .scalarArray)
      (release : LinkedSpecialRelease kind initial memory block middle)
      (pop : LinkPop encoding middle todo)
      (rest : LinkedCascade encoding initial middle todo finalMemory) :
      LinkedCascade encoding initial memory (block :: todo) finalMemory
  | array {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : LinkedArrayRelease encoding initial memory block todo middle laterTodo)
      (pop : LinkPop encoding middle laterTodo)
      (rest : LinkedCascade encoding initial middle laterTodo finalMemory) :
      LinkedCascade encoding initial memory (block :: todo) finalMemory

/--
`lean_dec_ref_cold(o)` as `lean_dec_ref_cold.s:4c0-4d3` enters the loop: a count of 1 runs it
from `[o]` without a write, a thread-shared count of -1 is moved to 0 by `lock incl` first, and
the other counts are kept or moved as in `ColdRelease`.
-/
inductive LinkedColdRelease (encoding : LinkEncoding) (memory : Memory.State) (block : Block) :
    Memory.State → Prop
  | retained {rc : Int32}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (cold : RcModel.decRefCold rc = some rc) :
      LinkedColdRelease encoding memory block memory
  | counted {rc rc' : Int32} {finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (cold : RcModel.decRefCold rc = some rc')
      (changed : rc' ≠ rc)
      (store : memory.store .int32 block 0 (.int rc'.toUInt32) = some finalMemory) :
      LinkedColdRelease encoding memory block finalMemory
  | released {finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero 1)
      (cascade : LinkedCascade encoding memory memory [block] finalMemory) :
      LinkedColdRelease encoding memory block finalMemory
  | releasedShared {stored finalMemory : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero (-1))
      (store : memory.store .int32 block 0 (.int 0) = some stored)
      (cascade : LinkedCascade encoding memory stored [block] finalMemory) :
      LinkedColdRelease encoding memory block finalMemory

/-! ## Memories that differ only in link bytes -/

/-- Header bytes 0..5 of one of the blocks `linked`. -/
def LinkBytes (linked : List Block) (block : Block) (offset : Int) : Prop :=
  block ∈ linked ∧ 0 ≤ offset ∧ offset < 6

/-- `model` and `real` have the same permissions and frontier, and the same contents outside
header bytes 0..5 of the blocks `linked`. -/
structure LinkAgree (linked : List Block) (model real : Memory.State) : Prop where
  currentPermission : model.currentPermission = real.currentPermission
  maximumPermission : model.maximumPermission = real.maximumPermission
  nextBlock : model.nextBlock = real.nextBlock
  contents :
    ∀ block offset, ¬ LinkBytes linked block offset →
      model.contents block offset = real.contents block offset

/-- No current permission is left on the 8 header bytes of `block`. -/
def HeaderFreed (memory : Memory.State) (block : Block) : Prop :=
  ∀ offset, 0 ≤ offset → offset < 8 → memory.currentPermission block offset = none

private theorem getCells_congr {f g : Int → Memory.MemValue} :
    ∀ {offset : Int} {count : Nat}, (∀ i : Nat, i < count → f (offset + i) = g (offset + i)) →
      Memory.getCells f offset count = Memory.getCells g offset count
  | _, 0, _ => rfl
  | offset, count + 1, same => by
      simp only [Memory.getCells]
      have head := same 0 (Nat.succ_pos count)
      simp only [Int.natCast_zero, Int.add_zero] at head
      rw [head]
      congr 1
      exact getCells_congr (fun i below => by
        have := same (i + 1) (Nat.succ_lt_succ below)
        rwa [show offset + ((i + 1 : Nat) : Int) = offset + 1 + (i : Int) by omega] at this)

private theorem setCells_congr {P : Int → Prop} :
    ∀ (cells : List Memory.MemValue) {offset : Int} {f g : Int → Memory.MemValue},
      (∀ q, ¬ P q → f q = g q) →
        ∀ q, ¬ P q → Memory.setCells cells offset f q = Memory.setCells cells offset g q
  | [], _, _, _, same, q, outside => same q outside
  | _ :: cells, _, _, _, same, q, outside => by
      simp only [Memory.setCells]
      refine setCells_congr cells (fun r notIn => ?_) q outside
      simp only [Memory.updateOffset]
      split
      · rfl
      · exact same r notIn

namespace LinkAgree

/-- Every memory agrees with itself off the link bytes of any blocks `linked`. -/
theorem refl (linked : List Block) (memory : Memory.State) : LinkAgree linked memory memory :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Memories that agree off the link bytes have the same `validAccess` for every chunk, block, offset and permission. -/
theorem validAccess {linked : List Block} {model real : Memory.State}
    (agree : LinkAgree linked model real) (chunk : Clight.MemoryChunk) (block : Block)
    (offset : Int) (requested : Memory.Permission) :
    model.validAccess chunk block offset requested =
      real.validAccess chunk block offset requested := by
  simp only [Memory.State.validAccess, Memory.State.rangePermission, Memory.State.hasPermission,
    Memory.State.permissionAt, agree.currentPermission]

/-- Memories that agree off the link bytes of `linked` load the same value from `block` at `offset` when no byte of the
loaded chunk is a link byte. -/
theorem load {linked : List Block} {model real : Memory.State}
    (agree : LinkAgree linked model real) {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Int}
    (outside : ∀ i : Nat, i < Memory.chunkSize chunk → ¬ LinkBytes linked block (offset + i)) :
    model.load chunk block offset = real.load chunk block offset := by
  unfold Memory.State.load
  rw [agree.validAccess, getCells_congr (fun i below => agree.contents _ _ (outside i below))]

/-- If `model` and `real` agree off the link bytes of `linked` and a store succeeds in `real`, the same store succeeds
in `model` and the two results agree off the same link bytes. -/
theorem store {linked : List Block} {model real real' : Memory.State}
    (agree : LinkAgree linked model real) {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Int} {value : Value}
    (stored : real.store chunk block offset value = some real') :
    ∃ model', model.store chunk block offset value = some model' ∧
      LinkAgree linked model' real' := by
  unfold Memory.State.store at stored ⊢
  rw [agree.validAccess]
  split at stored
  · rename_i writable
    cases stored
    simp only [writable, ↓reduceIte]
    refine ⟨_, rfl, agree.currentPermission,
      agree.maximumPermission, agree.nextBlock, fun query offset' notLink => ?_⟩
    simp only [Memory.updateBlock]
    split
    · rename_i same
      subst same
      exact setCells_congr (P := LinkBytes linked query) _
        (fun q notIn => agree.contents query q notIn) offset' notLink
    · exact agree.contents query offset' notLink
  · cases stored

/-- If `model` and `real` agree off the link bytes of `linked` and freeing a range succeeds in `real`, the same free
succeeds in `model` and the two results agree off the same link bytes. -/
theorem free {linked : List Block} {model real real' : Memory.State}
    (agree : LinkAgree linked model real) {block : Block} {low high : Int}
    (freed : real.free block low high = some real') :
    ∃ model', model.free block low high = some model' ∧ LinkAgree linked model' real' := by
  unfold Memory.State.free at freed ⊢
  have range :
      model.rangePermission .current block low high .freeable =
        real.rangePermission .current block low high .freeable := by
    simp only [Memory.State.rangePermission, Memory.State.hasPermission,
      Memory.State.permissionAt, agree.currentPermission]
  rw [range]
  split at freed
  · rename_i freeable
    cases freed
    simp only [freeable, ↓reduceIte]
    exact ⟨_, rfl, by simp only [agree.currentPermission],
      by simp only [agree.maximumPermission], agree.nextBlock, agree.contents⟩
  · cases freed

/-- A write into header bytes 0..5 of `block` of `real` only adds `block` to the linked
blocks. -/
theorem write {linked : List Block} {model real : Memory.State}
    (agree : LinkAgree linked model real) {block : Block} {real' : Memory.State}
    (permission : real'.currentPermission = real.currentPermission)
    (maximum : real'.maximumPermission = real.maximumPermission)
    (next : real'.nextBlock = real.nextBlock)
    (frame : ∀ query offset, (query ≠ block ∨ offset < 0 ∨ 6 ≤ offset) →
      real'.contents query offset = real.contents query offset) :
    LinkAgree (block :: linked) model real' := by
  refine ⟨agree.currentPermission.trans permission.symm,
    agree.maximumPermission.trans maximum.symm, agree.nextBlock.trans next.symm,
    fun query offset notLink => ?_⟩
  have notOld : ¬ LinkBytes linked query offset :=
    fun ⟨member, low, high⟩ => notLink ⟨List.mem_cons_of_mem _ member, low, high⟩
  have outside : query ≠ block ∨ offset < 0 ∨ 6 ≤ offset := by
    by_cases same : query = block
    · subst same
      right
      by_cases low : 0 ≤ offset
      · exact .inr (Int.not_lt.mp fun high => notLink ⟨List.mem_cons_self .., low, high⟩)
      · exact .inl (Int.not_le.mp low)
    · exact .inl same
  rw [frame query offset outside]
  exact agree.contents query offset notOld

/-- The cells of a link store at header bytes 6 and 7 are the ones the block held. -/
private theorem setCells_link (contents : Int → Memory.MemValue) (address index : Nat)
    (low : 6 ≤ index) (high : index < 8) :
    Memory.setCells
        (Memory.injectBytes (Memory.bytesOfNat 6 address) ++ [contents 6, contents 7]) 0
        contents (index : Int) =
      contents (index : Int) := by
  have inside := Memory.setCells_inside
    (Memory.injectBytes (Memory.bytesOfNat 6 address) ++ [contents 6, contents 7]) contents 0
    index (by simp only [Memory.injectBytes, List.length_append, List.length_map,
      Memory.bytesOfNat_length, List.length_cons, List.length_nil]; omega)
  rw [Int.zero_add] at inside
  rw [inside]
  rcases (by omega : index = 6 ∨ index = 7) with rfl | rfl <;>
    simp [Memory.injectBytes, Memory.bytesOfNat]

/-- A `LinkStore` into `block` in `real` keeps `real` in agreement with an unchanged `model` off the link bytes of
`block :: linked`. -/
theorem link {encoding : LinkEncoding} {linked : List Block} {model real real' : Memory.State}
    (agree : LinkAgree linked model real) {block : Block} {next : Option Block}
    (stored : LinkStore encoding real block next real') :
    LinkAgree (block :: linked) model real' := by
  obtain ⟨-, stored⟩ := stored
  unfold Memory.State.storeBytes at stored
  split at stored
  · cases stored
    refine agree.write rfl rfl rfl (fun query offset outside => ?_)
    simp only [Memory.updateBlock]
    split
    · rename_i same
      subst same
      rcases outside with different | low | high
      · exact absurd rfl different
      · exact Memory.setCells_of_lt _ _ low
      · by_cases above : 8 ≤ offset
        · apply Memory.setCells_of_ge
          simp only [Memory.injectBytes, List.length_append, List.length_map,
            Memory.bytesOfNat_length, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
          omega
        · obtain ⟨index, rfl⟩ : ∃ index : Nat, offset = (index : Int) := ⟨offset.toNat, by omega⟩
          exact setCells_link _ _ index (by omega) (by omega)
    · rfl
  · cases stored

/-- An `int32` store at offset 0 of `block` in `real` keeps `real` in agreement with an unchanged `model` off the link
bytes of `block :: linked`. -/
theorem storeCount {linked : List Block} {model real real' : Memory.State}
    (agree : LinkAgree linked model real) {block : Block} {value : Value}
    (stored : real.store .int32 block 0 value = some real') :
    LinkAgree (block :: linked) model real' := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    refine agree.write rfl rfl rfl (fun query offset outside => ?_)
    simp only [Memory.updateBlock]
    split
    · rename_i same
      subst same
      rcases outside with different | low | high
      · exact absurd rfl different
      · exact Memory.setCells_of_lt _ _ low
      · apply Memory.setCells_of_ge
        rw [Memory.encode_length]
        simp only [Memory.chunkSize, Int.ofNat_eq_natCast]
        omega
    · rfl
  · cases stored

end LinkAgree

/-- A store preserves `HeaderFreed` of every block. -/
theorem HeaderFreed.store {memory memory' : Memory.State} {block : Block}
    {chunk : Clight.MemoryChunk} {target : Block} {offset : Int} {value : Value}
    (freed : HeaderFreed memory block)
    (stored : memory.store chunk target offset value = some memory') :
    HeaderFreed memory' block := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    exact freed
  · cases stored

/-- A `LinkStore` preserves `HeaderFreed` of every block. -/
theorem HeaderFreed.link {encoding : LinkEncoding} {memory memory' : Memory.State}
    {block target : Block} {next : Option Block} (freed : HeaderFreed memory block)
    (stored : LinkStore encoding memory target next memory') :
    HeaderFreed memory' block := by
  obtain ⟨_, stored⟩ := stored
  unfold Memory.State.storeBytes at stored
  split at stored
  · cases stored
    exact freed
  · cases stored

/-- A successful `free` preserves `HeaderFreed` of every block. -/
theorem HeaderFreed.free {memory memory' : Memory.State} {block target : Block}
    {low high : Int} (freed : HeaderFreed memory block)
    (released : memory.free target low high = some memory') :
    HeaderFreed memory' block := by
  unfold Memory.State.free at released
  split at released
  · cases released
    intro offset nonneg below
    simp only [Memory.clearRange]
    split
    · rfl
    · exact freed offset nonneg below
  · cases released

/-- A free of `[low, high)` with `low ≤ 0` and `8 ≤ high` frees the 8 header bytes. -/
theorem HeaderFreed.of_free {memory memory' : Memory.State} {block : Block} {low high : Int}
    (lower : low ≤ 0) (header : 8 ≤ high) (released : memory.free block low high = some memory') :
    HeaderFreed memory' block := by
  unfold Memory.State.free at released
  split at released
  · cases released
    intro offset nonneg below
    have inside : low ≤ offset ∧ offset < high := ⟨by omega, by omega⟩
    simp only [Memory.clearRange, inside, and_self, ↓reduceIte]
  · cases released

/-- A freed header has no count to read. -/
theorem HeaderFreed.not_countAt {memory : Memory.State} {block : Block} {rc : Int32}
    (freed : HeaderFreed memory block) (count : DecRef.CountAt memory block Offset.zero rc) :
    False := by
  unfold DecRef.CountAt Memory.State.load at count
  split at count
  · rename_i valid
    have noPermission := freed 0 (Int.le_refl 0) (by decide)
    simp only [Memory.State.validAccess, Memory.State.rangePermission,
      Memory.State.hasPermission, Memory.State.permissionAt, Bool.and_eq_true] at valid
    obtain ⟨valid, -⟩ := valid
    rw [show (Int.ofNat (UInt64.toNat Offset.zero) +
          Int.ofNat (Memory.chunkSize Clight.MemoryChunk.int32) -
          Int.ofNat (UInt64.toNat Offset.zero)).toNat = 3 + 1 from rfl,
      show Int.ofNat (UInt64.toNat Offset.zero) = 0 from rfl] at valid
    simp only [Memory.allOffsets, noPermission, Bool.false_and, Bool.false_eq_true] at valid
  · cases count

/-! ## Header reads -/

private theorem dereferenceLocation_header (memory : Memory.State) (block : Block)
    (position width : Int)
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed) :
    Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) =
      match memory.load .int32 block 4 with
      | some (.int carrier) =>
          some (.int (Memory.extractBitfield .i32 .unsigned position width carrier))
      | _ => none := by
  have packedOffset : Int.ofNat Layout.packedHeaderOffset.toNat = 4 := by
    apply Offset.intOfNat_toNat_ofInt <;> decide
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq, ProjectionHeaderClight.signedIntType, valid, signedness,
    Memory.bitfieldCarrierChunk, packedOffset, decide_true, Bool.and_true, ite_true]
  generalize memory.load .int32 block 4 = loaded
  rcases loaded with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> rfl

private theorem header_iff {memory : Memory.State} {block : Block} {position width : Int}
    {value : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value) ↔
      ∃ carrier, memory.load .int32 block 4 = some (.int carrier) ∧
        Memory.extractBitfield .i32 .unsigned position width carrier = value := by
  unfold Memory.dereference
  rw [dereferenceLocation_header memory block position width valid signedness]
  constructor
  · intro read
    split at read
    · rename_i carrier loaded
      exact ⟨carrier, loaded, Value.int.inj (Option.some.inj read)⟩
    · cases read
  · rintro ⟨carrier, loaded, extracted⟩
    rw [loaded]
    subst extracted
    rfl

private theorem extract_toNat (x : UInt32) (p : Nat) :
    (Memory.extractBitfield .i32 .unsigned (Int.ofNat p) 8 x).toNat = x.toNat / 2 ^ p % 256 := by
  simp [Memory.extractBitfield, FixedWidth.unsignedShiftRight, FixedWidth.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem extract_eq_of_high {x y : UInt32} (high : x.toNat / 65536 = y.toNat / 65536)
    {position : Int} (at16 : position = 16 ∨ position = 24) :
    Memory.extractBitfield .i32 .unsigned position 8 x =
      Memory.extractBitfield .i32 .unsigned position 8 y := by
  rcases at16 with rfl | rfl
  · apply UInt32.toNat_inj.mp
    have hx := extract_toNat x 16
    have hy := extract_toNat y 16
    simp only [Int.ofNat_eq_natCast, Int.cast_ofNat_Int] at hx hy
    rw [hx, hy]
    omega
  · apply UInt32.toNat_inj.mp
    have hx := extract_toNat x 24
    have hy := extract_toNat y 24
    simp only [Int.ofNat_eq_natCast, Int.cast_ofNat_Int] at hx hy
    rw [hx, hy]
    omega

private theorem ofNat_bytes_high (a b c d : UInt8) :
    (UInt32.ofNat
        (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 * 0))))).toNat /
      65536 = c.toNat + 256 * d.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  rw [UInt32.toNat_ofNat_of_lt' (by show _ < 4294967296; omega)]
  omega

private theorem projectBytes_cons_eq_some {cell : Memory.MemValue}
    {cells : List Memory.MemValue} {bytes : List UInt8}
    (project : Memory.projectBytes (cell :: cells) = some bytes) :
    ∃ byte rest, cell = .byte byte ∧ Memory.projectBytes cells = some rest ∧
      bytes = byte :: rest := by
  cases cell with
  | byte byte =>
      simp only [Memory.projectBytes, Option.map_eq_some_iff] at project
      obtain ⟨rest, restEq, bytesEq⟩ := project
      exact ⟨byte, rest, rfl, restEq, bytesEq.symm⟩
  | undefined => simp [Memory.projectBytes] at project
  | fragment => simp [Memory.projectBytes] at project

private theorem decode_int32_eq_int {w x y z : Memory.MemValue} {carrier : UInt32}
    (decoded : Memory.decode .int32 [w, x, y, z] = .int carrier) :
    ∃ a b c d, w = .byte a ∧ x = .byte b ∧ y = .byte c ∧ z = .byte d := by
  unfold Memory.decode at decoded
  split at decoded
  · rename_i bytes project
    obtain ⟨a, r1, rfl, p1, -⟩ := projectBytes_cons_eq_some project
    obtain ⟨b, r2, rfl, p2, -⟩ := projectBytes_cons_eq_some p1
    obtain ⟨c, r3, rfl, p3, -⟩ := projectBytes_cons_eq_some p2
    obtain ⟨d, r4, rfl, -, -⟩ := projectBytes_cons_eq_some p3
    exact ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩
  · simp at decoded

private theorem load_int32_four (memory : Memory.State) (block : Block) :
    memory.load .int32 block 4 =
      if memory.validAccess .int32 block 4 .readable then
        some (Memory.decode .int32 [memory.contents block 4, memory.contents block 5,
          memory.contents block 6, memory.contents block 7])
      else none :=
  rfl

/-- A header word at byte 4 that loads as an integer is four concrete bytes. -/
private theorem header_bytes {memory : Memory.State} {block : Block} {carrier : UInt32}
    (loaded : memory.load .int32 block 4 = some (.int carrier)) :
    memory.validAccess .int32 block 4 .readable = true ∧
      ∃ a b c d, memory.contents block 4 = .byte a ∧ memory.contents block 5 = .byte b ∧
        memory.contents block 6 = .byte c ∧ memory.contents block 7 = .byte d ∧
        carrier = UInt32.ofNat
          (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 * 0)))) := by
  rw [load_int32_four] at loaded
  split at loaded
  · rename_i valid
    obtain ⟨a, b, c, d, ea, eb, ec, ed⟩ := decode_int32_eq_int (Option.some.inj loaded)
    refine ⟨valid, a, b, c, d, ea, eb, ec, ed, ?_⟩
    have := Option.some.inj loaded
    rw [ea, eb, ec, ed] at this
    exact (Value.int.inj this).symm
  · cases loaded

/-- A block whose `m_tag` (bits 24..31 of the header word at byte 4) can be read holds bytes at
bytes 4 and 5. -/
private theorem tag_bytes {memory : Memory.State} {block : Block} {value : UInt32}
    (tagRead :
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int value)) :
    (∃ a, memory.contents block 4 = .byte a) ∧ ∃ b, memory.contents block 5 = .byte b := by
  have tagValid : Memory.bitfieldRangeValid .i32 24 8 = true := by decide
  have tagSignedness : Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by decide
  obtain ⟨_, loaded, _⟩ := (header_iff tagValid tagSignedness).mp tagRead
  obtain ⟨_, a, b, _, _, e4, e5, _⟩ := header_bytes loaded
  exact ⟨⟨a, e4⟩, ⟨b, e5⟩⟩

/--
`m_other` and `m_tag` (bits 16..23 and 24..31 of the header word at byte 4) of `real` are
those of `model` when both have the same permissions and the same bytes 6 and 7, and the bytes
4 and 5 of `model` are concrete: bytes 4 and 5 do not reach those bits.
-/
private theorem headerField_of_high {model real : Memory.State} {block : Block}
    (permission : model.currentPermission = real.currentPermission)
    (same6 : model.contents block 6 = real.contents block 6)
    (same7 : model.contents block 7 = real.contents block 7)
    (byte4 : ∃ a, model.contents block 4 = .byte a)
    (byte5 : ∃ b, model.contents block 5 = .byte b)
    {position : Int} (at16 : position = 16 ∨ position = 24) {value : UInt32}
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType real block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) (.int value)) :
    Memory.dereference ProjectionHeaderClight.signedIntType model block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) (.int value) := by
  have valid : Memory.bitfieldRangeValid .i32 position 8 = true := by
    rcases at16 with rfl | rfl <;> decide
  have signedness : Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by decide
  obtain ⟨carrier, loaded, extracted⟩ := (header_iff valid signedness).mp read
  obtain ⟨access, a, b, c, d, _, _, e6, e7, carrierEq⟩ := header_bytes loaded
  obtain ⟨a', e4⟩ := byte4
  obtain ⟨b', e5⟩ := byte5
  refine (header_iff valid signedness).mpr ⟨UInt32.ofNat
    (a'.toNat + 256 * (b'.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 * 0)))), ?_, ?_⟩
  · have access' : model.validAccess .int32 block 4 .readable = true := by
      rw [← access]
      simp only [Memory.State.validAccess, Memory.State.rangePermission,
        Memory.State.hasPermission, Memory.State.permissionAt, permission]
    rw [load_int32_four, ite_eq_left access', e4, e5, same6, same7, e6, e7]
    rfl
  · rw [← extracted, carrierEq]
    apply extract_eq_of_high _ at16
    rw [ofNat_bytes_high, ofNat_bytes_high]

/-- The `m_cs_sz` field of `initial` is that of `model` when both have the same header word
contents at bytes 4..7 and `model` may read the word. -/
private theorem headerField_of_kept {initial model : Memory.State} {block : Block}
    (kept : ∀ offset, 4 ≤ offset → offset < 8 →
      model.contents block offset = initial.contents block offset)
    (access : model.validAccess .int32 block 4 .readable = true)
    {position width : Int} {value : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType initial block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value)) :
    Memory.dereference ProjectionHeaderClight.signedIntType model block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value) := by
  obtain ⟨carrier, loaded, extracted⟩ := (header_iff valid signedness).mp read
  refine (header_iff valid signedness).mpr ⟨carrier, ?_, extracted⟩
  rw [← loaded, load_int32_four, load_int32_four, ite_eq_left access,
    ite_eq_left (header_bytes loaded).1,
    kept 4 (by decide) (by decide), kept 5 (by decide) (by decide),
    kept 6 (by decide) (by decide), kept 7 (by decide) (by decide)]

/-! ## The simulation -/

/--
The invariant of the simulation of the linked loop (`real`) by `Cascade` (`model`), both from
`initial`, with the blocks `linked` that hold a link or the count 0 of a thread-shared root,
when the blocks `active` (the block being freed and the worklist) are not yet freed: the
memories differ only in the link bytes, every linked block is active or has a freed header,
and `model` keeps the header words at bytes 4..7 of `initial`.
-/
structure LinkInvariant (initial : Memory.State) (linked active : List Block)
    (model real : Memory.State) : Prop where
  agree : LinkAgree linked model real
  queued : ∀ block ∈ linked, block ∈ active ∨ HeaderFreed real block
  kept :
    ∀ block offset, 4 ≤ offset → offset < 8 →
      model.contents block offset = initial.contents block offset

private theorem kept_store {initial model model' : Memory.State} {block : Block} {value : Value}
    (kept : ∀ block offset, 4 ≤ offset → offset < 8 →
      model.contents block offset = initial.contents block offset)
    (stored : model.store .int32 block 0 value = some model') :
    ∀ query offset, 4 ≤ offset → offset < 8 →
      model'.contents query offset = initial.contents query offset := by
  intro query offset low high
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    simp only [Memory.updateBlock]
    split
    · rename_i same
      subst same
      rw [Memory.setCells_of_ge _ _ (by
        rw [Memory.encode_length]
        simp only [Memory.chunkSize, Int.ofNat_eq_natCast]
        omega)]
      exact kept _ offset low high
    · exact kept query offset low high
  · cases stored

private theorem kept_free {initial model model' : Memory.State} {block : Block} {low high : Int}
    (kept : ∀ block offset, 4 ≤ offset → offset < 8 →
      model.contents block offset = initial.contents block offset)
    (released : model.free block low high = some model') :
    ∀ query offset, 4 ≤ offset → offset < 8 →
      model'.contents query offset = initial.contents query offset := by
  unfold Memory.State.free at released
  split at released
  · cases released
    exact kept
  · cases released

/-- A count that `real` reads at a block that is not active is the count `model` reads. -/
private theorem LinkInvariant.countAt {initial model real : Memory.State}
    {linked active : List Block} (invariant : LinkInvariant initial linked active model real)
    {block : Block} (inactive : block ∉ active) {rc : Int32}
    (count : DecRef.CountAt real block Offset.zero rc) :
    block ∉ linked ∧ DecRef.CountAt model block Offset.zero rc := by
  have notLinked : block ∉ linked := fun member =>
    (invariant.queued block member).elim inactive (fun freed => freed.not_countAt count)
  refine ⟨notLinked, ?_⟩
  unfold DecRef.CountAt at count ⊢
  rw [invariant.agree.load (fun _ _ ⟨member, _, _⟩ => notLinked member)]
  exact count

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked drop of a field that is fresh for `block` and
`todo` is simulated by a `FieldDrop` in `model`, after which the invariant holds with active blocks `block :: todo'`. -/
theorem LinkedFieldDrop.simulate {encoding : LinkEncoding} {initial model real real' : Memory.State}
    {linked todo todo' : List Block} {block : Block} {field : Value}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (fresh : fieldFresh block todo field = true)
    (drop : LinkedFieldDrop encoding real todo field real' todo') :
    ∃ model' linked', FieldDrop model todo field model' todo' ∧
      LinkInvariant initial linked' (block :: todo') model' real' := by
  have inactive : ∀ {target offset}, field = .pointer target offset → target ∉ block :: todo := by
    rintro target offset rfl member
    obtain ⟨different, notQueued⟩ := fieldFresh_pointer.mp fresh
    rcases List.mem_cons.mp member with same | queued
    · exact different same
    · exact notQueued queued
  cases drop with
  | scalar odd => exact ⟨model, linked, .scalar odd, invariant⟩
  | shared count above stored =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      obtain ⟨model', stored', agree'⟩ := invariant.agree.store stored
      exact ⟨model', linked, .shared_of_lt count' above stored',
        ⟨agree', fun b member => (invariant.queued b member).imp id (·.store stored),
          kept_store invariant.kept stored'⟩⟩
  | last count stored =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      refine ⟨model, _ :: linked, .last count', ⟨invariant.agree.link stored, ?_, invariant.kept⟩⟩
      intro b member
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rcases invariant.queued b member with active | freed
        · rcases List.mem_cons.mp active with rfl | queued
          · exact .inl (List.mem_cons_self ..)
          · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ queued))
        · exact .inr (freed.link stored)
  | neverFreed count notAbove notOne frozen =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      exact ⟨model, linked, .neverFreed count' notAbove notOne frozen, invariant⟩
  | threaded count notAbove notOne live notLast stored =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      obtain ⟨model', stored', agree'⟩ := invariant.agree.store stored
      have drop := FieldDrop.threaded (todo := todo) count' notAbove notOne live stored'
      rw [ite_eq_right notLast] at drop
      exact ⟨model', linked, drop,
        ⟨agree', fun b member => (invariant.queued b member).imp id (·.store stored),
          kept_store invariant.kept stored'⟩⟩
  | threadedLast count stored linkStored =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      have zero : ((-1 : Int32) + 1).toUInt32 = 0 := by decide
      rw [← zero] at stored
      obtain ⟨model', stored', agree'⟩ := invariant.agree.store stored
      have drop := FieldDrop.threaded (todo := todo) count' (by decide) (by decide) (by decide)
        stored'
      rw [ite_eq_left rfl] at drop
      refine ⟨model', _ :: linked, drop,
        ⟨agree'.link linkStored, ?_, kept_store invariant.kept stored'⟩⟩
      intro b member
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rcases invariant.queued b member with active | freed
        · rcases List.mem_cons.mp active with rfl | queued
          · exact .inl (List.mem_cons_self ..)
          · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ queued))
        · exact .inr ((freed.store stored).link linkStored)

/-- Under `LinkInvariant` with active blocks `block :: todo`, the linked drops of `count` fields of `block` from `index`
are simulated by `FieldDrops` in `model`, after which the invariant holds with active blocks `block :: todo'`. -/
theorem LinkedFieldDrops.simulate {encoding : LinkEncoding} {initial : Memory.State}
    {block : Block} :
    ∀ {index count : Nat} {model real real' : Memory.State} {linked todo todo' : List Block},
      LinkInvariant initial linked (block :: todo) model real →
      LinkedFieldDrops encoding block index count real todo real' todo' →
      ∃ model' linked', FieldDrops block index count model todo model' todo' ∧
        LinkInvariant initial linked' (block :: todo') model' real'
  | _, _, model, _, _, linked, _, _, invariant, .done => ⟨model, linked, .done, invariant⟩
  | index, _, _, _, _, _, _, _, invariant, .next read fresh drop rest => by
      have read' := (invariant.agree.load (chunk := .int64) (block := block)
        (offset := Int.ofNat (8 + 8 * index)) (fun i below ⟨_, low, high⟩ => by
          simp only [Memory.chunkSize] at below
          simp only [Int.ofNat_eq_natCast] at high
          omega)).trans read
      obtain ⟨middle, middleLinked, drop', middleInvariant⟩ :=
        LinkedFieldDrop.simulate invariant fresh drop
      obtain ⟨later, laterLinked, rest', laterInvariant⟩ :=
        LinkedFieldDrops.simulate middleInvariant rest
      exact ⟨later, laterLinked, .next read' fresh drop' rest', laterInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, the release of `block` by `mi_free`
in `real` (CompCert's `free` of the bytes from -8 to a size word of at least 8) is one in `model`,
after which the invariant holds with active blocks `todo`. -/
private theorem LinkInvariant.freeHead {initial model real real' : Memory.State}
    {linked todo : List Block} {block : Block} {size : UInt64}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (sizeWord : real.load .int64 block (-8) = some (.long size)) (header : 8 ≤ size.toNat)
    (freed : real.mallocFree block = some real') :
    ∃ model', model.mallocFree block = some model' ∧
      LinkInvariant initial linked todo model' real' := by
  have realFree := (Memory.State.mallocFree_eq_free sizeWord).symm.trans freed
  have modelWord : model.load .int64 block (-8) = some (.long size) :=
    (invariant.agree.load (chunk := .int64) (block := block) (offset := -8)
      (fun i below ⟨_, low, _⟩ => by simp only [Memory.chunkSize] at below; omega)).trans sizeWord
  obtain ⟨finalModel, freed', finalAgree⟩ := invariant.agree.free realFree
  refine ⟨finalModel, (Memory.State.mallocFree_eq_free modelWord).trans freed',
    ⟨finalAgree, fun b member => ?_, kept_free invariant.kept freed'⟩⟩
  rcases invariant.queued b member with active | headerFreed
  · rcases List.mem_cons.mp active with rfl | queued
    · exact .inr (HeaderFreed.of_free (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)
        realFree)
    · exact .inl queued
  · exact .inr (headerFreed.free realFree)

/-- Under `LinkInvariant` with `block` active, an `m_tag` read in `real`, whose header bytes 4 and 5
held bytes in `initial`, is the same read in `model`. -/
private theorem LinkInvariant.tagRead {initial model real : Memory.State} {linked todo : List Block}
    {block : Block} {tag : UInt32}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (headerBytes :
      (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b)
    (tagRead :
      Memory.dereference ProjectionHeaderClight.signedIntType real block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag)) :
    Memory.dereference ProjectionHeaderClight.signedIntType model block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) := by
  obtain ⟨⟨a, e4⟩, ⟨b, e5⟩⟩ := headerBytes
  exact headerField_of_high invariant.agree.currentPermission
    (invariant.agree.contents block 6 (fun ⟨_, _, below⟩ => by omega))
    (invariant.agree.contents block 7 (fun ⟨_, _, below⟩ => by omega))
    ⟨a, (invariant.kept block 4 (by decide) (by decide)).trans e4⟩
    ⟨b, (invariant.kept block 5 (by decide) (by decide)).trans e5⟩ (.inr rfl) tagRead

/-- Under `LinkInvariant` with active blocks `block :: todo`, linked drops of the fields of `block`
from index `index` in `real`, then the release of `block` by `mi_free`, are simulated by the same
drops and release in `model`, after which the invariant holds with active blocks `todo'`. -/
private theorem LinkInvariant.dropsFree {encoding : LinkEncoding}
    {initial model real dropped real' : Memory.State} {linked todo todo' : List Block}
    {block : Block} {index count : Nat} {size : UInt64}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (drops : LinkedFieldDrops encoding block index count real todo dropped todo')
    (sizeWord : dropped.load .int64 block (-8) = some (.long size)) (header : 8 ≤ size.toNat)
    (freed : dropped.mallocFree block = some real') :
    ∃ droppedModel model' linked', FieldDrops block index count model todo droppedModel todo' ∧
      droppedModel.mallocFree block = some model' ∧
        LinkInvariant initial linked' todo' model' real' := by
  obtain ⟨droppedModel, droppedLinked, drops', droppedInvariant⟩ :=
    LinkedFieldDrops.simulate invariant drops
  obtain ⟨finalModel, freed', finalInvariant⟩ := droppedInvariant.freeHead sizeWord header freed
  exact ⟨droppedModel, finalModel, droppedLinked, drops', freed', finalInvariant⟩
/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the constructor object `block` is
simulated by a `ConstructorRelease` in `model`, after which the invariant holds with active blocks `todo'`. -/
theorem LinkedConstructorRelease.simulate {encoding : LinkEncoding}
    {initial model real real' : Memory.State} {linked todo todo' : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedConstructorRelease encoding initial real block todo real' todo') :
    ∃ model' linked', ConstructorRelease model block todo model' todo' ∧
      LinkInvariant initial linked' todo' model' real' := by
  cases release with
  | @intro tag objectFields size dropped _ _ tagRead tagFit otherRead otherFit headerBytes drops
      sizeWord header freed =>
  obtain ⟨⟨a, e4⟩, ⟨b, e5⟩⟩ := headerBytes
  have byte4 : ∃ a, model.contents block 4 = .byte a :=
    ⟨a, (invariant.kept block 4 (by decide) (by decide)).trans e4⟩
  have byte5 : ∃ b, model.contents block 5 = .byte b :=
    ⟨b, (invariant.kept block 5 (by decide) (by decide)).trans e5⟩
  have high : ∀ offset, 6 ≤ offset → model.contents block offset = real.contents block offset :=
    fun offset above => invariant.agree.contents block offset (fun ⟨_, _, below⟩ => by omega)
  have tagRead' := headerField_of_high invariant.agree.currentPermission
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inr rfl) tagRead
  have otherRead' := headerField_of_high invariant.agree.currentPermission
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inl rfl) otherRead
  obtain ⟨_, finalModel, linked', drops', freed', finalInvariant⟩ :=
    invariant.dropsFree drops sizeWord header freed
  exact ⟨finalModel, linked', .intro tagRead' tagFit otherRead' otherFit drops' freed',
    finalInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the block `block`
of the special kind `kind` is simulated in `model` by the read of the same tag and CompCert's
`free` of the block, after which the invariant holds with active blocks `todo`. -/
theorem LinkedSpecialRelease.simulate {kind : SpecialTag} {initial model real real' : Memory.State}
    {linked todo : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedSpecialRelease kind initial real block real') :
    ∃ model', Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat (SpecialTag.encode kind))) ∧
      model.mallocFree block = some model' ∧ LinkInvariant initial linked todo model' real' := by
  cases release with
  | intro tagRead headerBytes sizeWord header freed =>
  obtain ⟨finalModel, freed', finalInvariant⟩ := invariant.freeHead sizeWord header freed
  exact ⟨finalModel, invariant.tagRead headerBytes tagRead, freed', finalInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the big number
`block` is simulated by an `MpzRelease` in `model`, after which the invariant holds with active
blocks `todo`. -/
theorem LinkedMpzRelease.simulate {initial model real real' : Memory.State}
    {linked todo : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedMpzRelease initial real block real') :
    ∃ model', MpzRelease model block model' ∧ LinkInvariant initial linked todo model' real' :=
  let ⟨model', tagRead, freed, invariant'⟩ := LinkedSpecialRelease.simulate invariant release
  ⟨model', .intro tagRead freed, invariant'⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the closure
`block` is simulated by a `ClosureRelease` in `model`, after which the invariant holds with active
blocks `todo'`. -/
theorem LinkedClosureRelease.simulate {encoding : LinkEncoding}
    {initial model real real' : Memory.State} {linked todo todo' : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedClosureRelease encoding initial real block todo real' todo') :
    ∃ model' linked', ClosureRelease model block todo model' todo' ∧
      LinkInvariant initial linked' todo' model' real' := by
  cases release with
  | @intro fixed size dropped _ _ tagRead fixedRead fixedFit headerBytes drops sizeWord header
      freed =>
  have fixedRead' := (invariant.agree.load (chunk := .int16Unsigned) (block := block)
    (offset := 18) (fun i below ⟨_, low, high⟩ => by omega)).trans fixedRead
  obtain ⟨_, finalModel, linked', drops', freed', finalInvariant⟩ :=
    invariant.dropsFree drops sizeWord header freed
  exact ⟨finalModel, linked', .intro (invariant.tagRead headerBytes tagRead) fixedRead' fixedFit
    drops' freed', finalInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the array
`block` is simulated by an `ArrayRelease` in `model`, after which the invariant holds with active
blocks `todo'`. -/
theorem LinkedArrayRelease.simulate {encoding : LinkEncoding}
    {initial model real real' : Memory.State} {linked todo todo' : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedArrayRelease encoding initial real block todo real' todo') :
    ∃ model' linked', ArrayRelease model block todo model' todo' ∧
      LinkInvariant initial linked' todo' model' real' := by
  cases release with
  | intro tagRead sizeRead headerBytes drops sizeWord header freed =>
  have sizeRead' := (invariant.agree.load (chunk := .int64) (block := block)
    (offset := 8) (fun i below ⟨_, low, high⟩ => by omega)).trans sizeRead
  obtain ⟨_, finalModel, linked', drops', freed', finalInvariant⟩ :=
    invariant.dropsFree drops sizeWord header freed
  exact ⟨finalModel, linked', .intro (invariant.tagRead headerBytes tagRead) sizeRead' drops'
    freed', finalInvariant⟩

/-- A linked cascade from the worklist `todo` is simulated, from every `model` related by `LinkInvariant` with active
blocks `todo`, by a `Cascade` in `model`, after which the invariant holds with no active block. -/
theorem LinkedCascade.simulate {encoding : LinkEncoding} {initial : Memory.State} :
    ∀ {real : Memory.State} {todo : List Block} {real' : Memory.State},
      LinkedCascade encoding initial real todo real' →
      ∀ {model : Memory.State} {linked : List Block},
        LinkInvariant initial linked todo model real →
        ∃ model' linked', Cascade model todo model' ∧ LinkInvariant initial linked' [] model' real'
  | _, _, _, .done, model, linked, invariant => ⟨model, linked, .done, invariant⟩
  | _, _, _, .next release _ rest, _, _, invariant => by
      obtain ⟨middle, middleLinked, release', middleInvariant⟩ :=
        LinkedConstructorRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .next release' rest', finalInvariant⟩
  | _, _, _, .mpz release _ rest, _, _, invariant => by
      obtain ⟨middle, release', middleInvariant⟩ := LinkedMpzRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .mpz release' rest', finalInvariant⟩
  | _, _, _, .closure release _ rest, _, _, invariant => by
      obtain ⟨middle, middleLinked, release', middleInvariant⟩ :=
        LinkedClosureRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .closure release' rest', finalInvariant⟩
  | _, _, _, .scalar scalarKind release _ rest, _, _, invariant => by
      obtain ⟨middle, tagRead, freed, middleInvariant⟩ :=
        LinkedSpecialRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .scalar (.intro scalarKind tagRead freed) rest', finalInvariant⟩
  | _, _, _, .array release _ rest, _, _, invariant => by
      obtain ⟨middle, middleLinked, release', middleInvariant⟩ :=
        LinkedArrayRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .array release' rest', finalInvariant⟩

/--
Every run of the loop with its worklist links (`LinkedColdRelease`) is a run of `ColdRelease`
from the same memory whose final memory has the same permissions and frontier as the linked
one, and the same contents except in header bytes 0..5 of blocks `linked` whose 8 header bytes
the linked run leaves without permission.
-/
theorem LinkedColdRelease.coldRelease {encoding : LinkEncoding} {memory final : Memory.State}
    {block : Block} (run : LinkedColdRelease encoding memory block final) :
    ∃ modelFinal linked, ColdRelease memory block modelFinal ∧
      LinkAgree linked modelFinal final ∧ ∀ freedBlock ∈ linked, HeaderFreed final freedBlock := by
  cases run with
  | retained count cold =>
      exact ⟨memory, [], .retained count cold, LinkAgree.refl _ _, fun _ member => nomatch member⟩
  | counted count cold changed store =>
      exact ⟨final, [], .counted count cold changed store, LinkAgree.refl _ _,
        fun _ member => nomatch member⟩
  | released count cascade =>
      obtain ⟨modelFinal, linked, cascade', invariant⟩ :=
        LinkedCascade.simulate cascade (model := memory) (linked := [])
          ⟨LinkAgree.refl _ _, fun _ member => (nomatch member), fun _ _ _ _ => rfl⟩
      exact ⟨modelFinal, linked, .released count (by decide) cascade', invariant.agree,
        fun b member => (invariant.queued b member).resolve_left (fun empty => nomatch empty)⟩
  | releasedShared count store cascade =>
      obtain ⟨modelFinal, linked, cascade', invariant⟩ :=
        LinkedCascade.simulate cascade (model := memory) (linked := [block])
          ⟨(LinkAgree.refl [] memory).storeCount store, fun b member => .inl member,
            fun _ _ _ _ => rfl⟩
      exact ⟨modelFinal, linked, .released count (by decide) cascade', invariant.agree,
        fun b member => (invariant.queued b member).resolve_left (fun empty => nomatch empty)⟩

/-! ## A linked run for every `ColdRelease` run -/

/--
Conditions on the memory where `lean_dec_ref_cold` starts, over a set `objects` of Lean object
blocks, under which every `ColdRelease` run from it on a block of `objects` is a run of the loop
with its links (`ColdRelease.linked`): every object block whose count can be read has its 8
header bytes writable (for the link store), a size word at byte -8 of at least the 8 header
bytes (`mi_free`, CompCert's `free`, releases the bytes from -8 to it), and an address below
`2 ^ 48` (x86-64 user-space addresses are
below `2 ^ 47`); and the frame condition `closed`: an object field of an object block whose count
can be read (one of its first `m_other` 8-byte words after the header) that points to a block
whose count can be read points to an object block, and so do a fixed argument of a closure
(`closedFixed`) and an element of an array (`closedElements`), so the release visits only object
blocks.
Blocks outside `objects` are not constrained. With `objects` the blocks whose count can be read
`closed` holds trivially (`LinkReady.ofReadable`).
-/
structure LinkReady (encoding : LinkEncoding) (objects : Block → Prop) (memory : Memory.State) :
    Prop where
  /-- An object block whose count can be read may be written in its 8 header bytes. -/
  writable : ∀ block, objects block → memory.validAccess .int32 block 0 .readable = true →
    memory.rangePermission .current block 0 8 .writable = true
  /-- An object block whose count can be read has a size word at byte -8 of at least 8. -/
  size : ∀ block (size : UInt64), objects block →
    memory.validAccess .int32 block 0 .readable = true →
    memory.load .int64 block (-8) = some (.long size) → 8 ≤ size.toNat
  /-- An object block whose count can be read has an address below `2 ^ 48`. -/
  fits : ∀ block, objects block → memory.validAccess .int32 block 0 .readable = true →
    encoding.address block < 2 ^ 48
  /-- An object field (index below `m_other`, the field count below `UInt32.size` that the
  8-bit `m_other` field reads) of an object block whose count can be read that points to a block
  whose count can be read points to an object block. -/
  closed : ∀ block objectFields index target, objects block →
    memory.validAccess .int32 block 0 .readable = true →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) (.int (UInt32.ofNat objectFields)) →
    objectFields < UInt32.size → index < objectFields →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target
  /-- A fixed argument (the 8-byte word with index `index`, from 2 to below 2 plus the
  `m_num_fixed` field at byte 18, a count below `UInt32.size`) of a closure block (`m_tag` 245)
  of `objects` whose count can be read that points to a block whose count can be read points to
  an object block. -/
  closedFixed : ∀ block fixed index target, objects block →
    memory.validAccess .int32 block 0 .readable = true →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode .closure))) →
    memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat fixed)) →
    fixed < UInt32.size → 2 ≤ index → index < 2 + fixed →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target
  /-- An element (the 8-byte word with index `index`, from 2 to below 2 plus the `m_size` word at
  byte 8) of an array block (`m_tag` 246) of `objects` whose count can be read that points to a
  block whose count can be read points to an object block. -/
  closedElements : ∀ block (size : UInt64) index target, objects block →
    memory.validAccess .int32 block 0 .readable = true →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode .array))) →
    memory.load .int64 block 8 = some (.long size) → 2 ≤ index → index < 2 + size.toNat →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target

/-- The worklist links of `todo` in `memory`: the link of each block holds the address of the
block after it, and the link of the last block holds 0. -/
def LinkChain (encoding : LinkEncoding) (memory : Memory.State) : List Block → Prop
  | [] => True
  | head :: rest => LinkLoad encoding memory head rest.head? ∧ LinkChain encoding memory rest

private theorem rangePermission_congr {first second : Memory.State} {block : Block}
    (permission : ∀ offset, first.currentPermission block offset =
      second.currentPermission block offset)
    (low high : Int) (requested : Memory.Permission) :
    first.rangePermission .current block low high requested =
      second.rangePermission .current block low high requested := by
  simp only [Memory.State.rangePermission, Memory.State.hasPermission,
    Memory.State.permissionAt, permission]

private theorem validAccess_congr {first second : Memory.State} {block : Block}
    (permission : ∀ offset, first.currentPermission block offset =
      second.currentPermission block offset)
    (chunk : Clight.MemoryChunk) (offset : Int) (requested : Memory.Permission) :
    first.validAccess chunk block offset requested =
      second.validAccess chunk block offset requested := by
  simp only [Memory.State.validAccess, rangePermission_congr permission]

private theorem validAccess_of_load {memory : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (loaded : memory.load chunk block offset = some value) :
    memory.validAccess chunk block offset .readable = true := by
  unfold Memory.State.load at loaded
  split at loaded
  · assumption
  · cases loaded

private theorem countAt_readable {memory : Memory.State} {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc) :
    memory.validAccess .int32 block 0 .readable = true :=
  validAccess_of_load count

/-- After a free of `[low, high)` with `low ≤ 0 < high` the count of the block cannot be
read. -/
private theorem not_readable_of_free {memory memory' : Memory.State} {block : Block}
    {low high : Int} (lower : low ≤ 0) (positive : 0 < high)
    (freed : memory.free block low high = some memory') :
    memory'.validAccess .int32 block 0 .readable = false := by
  unfold Memory.State.free at freed
  split at freed
  · cases freed
    have cleared : Memory.clearRange memory.currentPermission block low high block 0 = none := by
      simp only [Memory.clearRange, lower, positive, and_self, ↓reduceIte]
    simp only [Memory.State.validAccess, Memory.State.rangePermission,
      Memory.State.hasPermission, Memory.State.permissionAt, Bool.and_eq_false_iff]
    left
    rw [show ((0 : Int) + Int.ofNat (Memory.chunkSize .int32) - 0).toNat = 3 + 1 from rfl]
    simp only [Memory.allOffsets, cleared, Bool.false_and]
  · cases freed

private theorem store_other {memory memory' : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (stored : memory.store chunk block offset value = some memory') {query : Block}
    (different : query ≠ block) :
    ∀ offset', memory'.contents query offset' = memory.contents query offset' := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    intro offset'
    simp only [Memory.updateBlock, different, ↓reduceIte]
  · cases stored

private theorem store_high {memory memory' : Memory.State} {block : Block} {value : Value}
    (stored : memory.store .int32 block 0 value = some memory') (query : Block) :
    ∀ offset', 4 ≤ offset' → memory'.contents query offset' = memory.contents query offset' := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    intro offset' high
    simp only [Memory.updateBlock]
    split
    · rename_i same
      subst same
      apply Memory.setCells_of_ge
      rw [Memory.encode_length]
      simp only [Memory.chunkSize, Int.ofNat_eq_natCast]
      omega
    · rfl
  · cases stored

private theorem storeBytes_permission {memory memory' : Memory.State} {block : Block}
    {offset : Int} {cells : List Memory.MemValue}
    (stored : memory.storeBytes block offset cells = some memory') :
    memory'.currentPermission = memory.currentPermission := by
  unfold Memory.State.storeBytes at stored
  split at stored
  · cases stored
    rfl
  · cases stored

private theorem storeBytes_other {memory memory' : Memory.State} {block : Block}
    {offset : Int} {cells : List Memory.MemValue}
    (stored : memory.storeBytes block offset cells = some memory') {query : Block}
    (different : query ≠ block) :
    ∀ offset', memory'.contents query offset' = memory.contents query offset' := by
  unfold Memory.State.storeBytes at stored
  split at stored
  · cases stored
    intro offset'
    simp only [Memory.updateBlock, different, ↓reduceIte]
  · cases stored

private theorem free_other {memory memory' : Memory.State} {block : Block} {low high : Int}
    (freed : memory.free block low high = some memory') {query : Block}
    (different : query ≠ block) :
    ∀ offset, memory'.currentPermission query offset = memory.currentPermission query offset := by
  unfold Memory.State.free at freed
  split at freed
  · cases freed
    intro offset
    simp only [Memory.clearRange, different, false_and, ↓reduceIte]
  · cases freed

private theorem free_contents {memory memory' : Memory.State} {block : Block} {low high : Int}
    (freed : memory.free block low high = some memory') :
    memory'.contents = memory.contents := by
  unfold Memory.State.free at freed
  split at freed
  · cases freed
    rfl
  · cases freed

/-- A header field read only depends on the permissions of the block and its bytes 4..7. -/
private theorem header_transfer {source target : Memory.State} {block : Block}
    (permission : ∀ offset, target.currentPermission block offset =
      source.currentPermission block offset)
    (same : ∀ offset, 4 ≤ offset → offset < 8 →
      target.contents block offset = source.contents block offset)
    {position width : Int} {value : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType source block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value)) :
    Memory.dereference ProjectionHeaderClight.signedIntType target block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value) := by
  obtain ⟨_, loaded, _⟩ := (header_iff valid signedness).mp read
  have access : target.validAccess .int32 block 4 .readable = true := by
    rw [validAccess_congr permission]
    exact (header_bytes loaded).1
  exact headerField_of_kept same access valid signedness read

/-- A 4-byte store at offset 0 of a block leaves every load from offset 4 on as it was. -/
private theorem load_store_high {memory memory' : Memory.State} {block : Block} {value : Value}
    (stored : memory.store .int32 block 0 value = some memory') (query : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (high : 4 ≤ offset) :
    memory'.load chunk query offset = memory.load chunk query offset := by
  have permission := Memory.State.currentPermission_store stored
  unfold Memory.State.load
  rw [validAccess_congr (first := memory') (second := memory) (block := query)
      (fun _ => by rw [permission]) chunk offset .readable,
    getCells_congr (f := memory'.contents query) (g := memory.contents query) (offset := offset)
      (count := Memory.chunkSize chunk)
      (fun i _ => store_high stored query (offset + i) (by omega))]

/-- A 4-byte store at offset 0 of a block keeps every header field. -/
private theorem header_store {memory memory' : Memory.State} {storedBlock : Block} {value : Value}
    (stored : memory.store .int32 storedBlock 0 value = some memory') {block : Block}
    {position width : Int} {field : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int field)) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory' block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int field) :=
  header_transfer (fun _ => by rw [Memory.State.currentPermission_store stored])
    (fun offset high _ => store_high stored block offset high) valid signedness read

namespace LinkReady

/-- `LinkReady` over the blocks whose count can be read, from the three block conditions on each
of them: `closed`, `closedFixed` and `closedElements` hold since their conclusion is their last
premise. -/
theorem ofReadable {encoding : LinkEncoding} {memory : Memory.State}
    (writable : ∀ block, memory.validAccess .int32 block 0 .readable = true →
      memory.rangePermission .current block 0 8 .writable = true)
    (size : ∀ block (size : UInt64), memory.validAccess .int32 block 0 .readable = true →
      memory.load .int64 block (-8) = some (.long size) → 8 ≤ size.toNat)
    (fits : ∀ block, memory.validAccess .int32 block 0 .readable = true →
      encoding.address block < 2 ^ 48) :
    LinkReady encoding (fun block => memory.validAccess .int32 block 0 .readable = true)
      memory where
  writable block readable _ := writable block readable
  size block size' readable _ read := size block size' readable read
  fits block readable _ := fits block readable
  closed _ _ _ _ _ _ _ _ _ _ readable := readable
  closedFixed _ _ _ _ _ _ _ _ _ _ _ _ readable := readable
  closedElements _ _ _ _ _ _ _ _ _ _ _ readable := readable

/-- A 4-byte store at offset 0 of a block keeps `LinkReady`. -/
theorem store {encoding : LinkEncoding} {objects : Block → Prop} {memory memory' : Memory.State}
    {block : Block} {value : Value} (ready : LinkReady encoding objects memory)
    (stored : memory.store .int32 block 0 value = some memory') :
    LinkReady encoding objects memory' := by
  have permission := Memory.State.currentPermission_store stored
  have same : ∀ query offset, memory'.currentPermission query offset =
      memory.currentPermission query offset := fun _ _ => by rw [permission]
  refine ⟨fun query member readable => ?_, fun query size member readable read => ?_,
    fun query member readable => ?_,
    fun query objectFields index target member readable other fit below field
      targetReadable => ?_,
    fun query fixed index target member readable tagRead fixedRead fixedFit low below field
      targetReadable => ?_,
    fun query size index target member readable tagRead sizeRead low below field
      targetReadable => ?_⟩
  · rw [validAccess_congr (same query)] at readable
    rw [rangePermission_congr (same query)]
    exact ready.writable query member readable
  · rw [validAccess_congr (same query)] at readable
    refine ready.size query size member readable (Eq.trans ?_ read)
    by_cases different : query = block
    · subst different
      exact (Memory.State.load_store_other_same_block stored
        (.inr (by have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl; omega))).symm
    · exact (Memory.State.store_agreesAt_of_ne different stored).load .int64 (-8)
  · rw [validAccess_congr (same query)] at readable
    exact ready.fits query member readable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [load_store_high stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    exact ready.closed query objectFields index target member readable
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        other)
      fit below field targetReadable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [load_store_high stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    rw [load_store_high stored query .int16Unsigned (by omega)] at fixedRead
    exact ready.closedFixed query fixed index target member readable
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        tagRead)
      fixedRead fixedFit low below field targetReadable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [load_store_high stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    rw [load_store_high stored query .int64 (by omega)] at sizeRead
    exact ready.closedElements query size index target member readable
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        tagRead)
      sizeRead low below field targetReadable

/-- Freeing a block from an offset `low ≤ 0` to a positive bound keeps `LinkReady`. -/
theorem free {encoding : LinkEncoding} {objects : Block → Prop} {memory memory' : Memory.State}
    {block : Block} {low high : Int} (ready : LinkReady encoding objects memory)
    (lower : low ≤ 0) (positive : 0 < high) (freed : memory.free block low high = some memory') :
    LinkReady encoding objects memory' := by
  have other : ∀ query, memory'.validAccess .int32 query 0 .readable = true → query ≠ block := by
    rintro query readable rfl
    rw [not_readable_of_free lower positive freed] at readable
    cases readable
  refine ⟨fun query member readable => ?_, fun query size member readable read => ?_,
    fun query member readable => ?_,
    fun query objectFields index target member readable otherRead fit below field
      targetReadable => ?_,
    fun query fixed index target member readable tagRead fixedRead fixedFit low below field
      targetReadable => ?_,
    fun query size index target member readable tagRead sizeRead low below field
      targetReadable => ?_⟩
  · have same := free_other freed (other query readable)
    rw [validAccess_congr same] at readable
    rw [rangePermission_congr same]
    exact ready.writable query member readable
  · have different := other query readable
    rw [validAccess_congr (free_other freed different)] at readable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at read
    exact ready.size query size member readable read
  · have same := free_other freed (other query readable)
    rw [validAccess_congr same] at readable
    exact ready.fits query member readable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    exact ready.closed query objectFields index target member readable
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) otherRead)
      fit below field targetReadable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at fixedRead
    exact ready.closedFixed query fixed index target member readable
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) tagRead)
      fixedRead fixedFit low below field targetReadable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at sizeRead
    exact ready.closedElements query size index target member readable
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) tagRead)
      sizeRead low below field targetReadable

end LinkReady

/-- `LinkAgree` is symmetric in the two memories. -/
theorem LinkAgree.symm {linked : List Block} {model real : Memory.State}
    (agree : LinkAgree linked model real) : LinkAgree linked real model :=
  ⟨agree.currentPermission.symm, agree.maximumPermission.symm, agree.nextBlock.symm,
    fun block offset notLink => (agree.contents block offset notLink).symm⟩

private theorem LinkLoad.frame {encoding : LinkEncoding} {memory later : Memory.State}
    {block : Block} {next : Option Block}
    (permission : ∀ offset, later.currentPermission block offset =
      memory.currentPermission block offset)
    (same : ∀ offset, later.contents block offset = memory.contents block offset)
    (load : LinkLoad encoding memory block next) : LinkLoad encoding later block next := by
  obtain ⟨cells, link, loaded, projected, decoded⟩ := load
  refine ⟨cells, link, ?_, projected, decoded⟩
  unfold Memory.State.loadBytes at loaded ⊢
  rw [rangePermission_congr permission,
    getCells_congr (fun i _ => same _)]
  exact loaded

private theorem LinkChain.frame {encoding : LinkEncoding} {memory later : Memory.State} :
    ∀ {todo : List Block},
      (∀ block ∈ todo, (∀ offset, later.currentPermission block offset =
        memory.currentPermission block offset) ∧
        ∀ offset, later.contents block offset = memory.contents block offset) →
      LinkChain encoding memory todo → LinkChain encoding later todo
  | [], _, _ => trivial
  | head :: _, same, ⟨load, chain⟩ =>
      ⟨LinkLoad.frame (same head (List.mem_cons_self ..)).1 (same head (List.mem_cons_self ..)).2
          load,
        LinkChain.frame (fun block member => same block (List.mem_cons_of_mem _ member)) chain⟩

/-- A count store at a block that is not on the worklist keeps its links. -/
private theorem LinkChain.store {encoding : LinkEncoding} {memory later : Memory.State}
    {todo : List Block} {block : Block} {value : Value} (absent : block ∉ todo)
    (stored : memory.store .int32 block 0 value = some later)
    (chain : LinkChain encoding memory todo) : LinkChain encoding later todo :=
  LinkChain.frame (fun query member => ⟨fun offset => by rw [Memory.State.currentPermission_store stored],
    store_other stored (fun same => absent (same ▸ member))⟩) chain

/-- A link store at a block that is not on the worklist keeps its links. -/
private theorem LinkChain.link {encoding : LinkEncoding} {memory later : Memory.State}
    {todo : List Block} {block : Block} {next : Option Block} (absent : block ∉ todo)
    (stored : LinkStore encoding memory block next later)
    (chain : LinkChain encoding memory todo) : LinkChain encoding later todo :=
  LinkChain.frame (fun query member => ⟨fun offset => by rw [storeBytes_permission stored.2],
    storeBytes_other stored.2 (fun same => absent (same ▸ member))⟩) chain

/-- A free of a block that is not on the worklist keeps its links. -/
private theorem LinkChain.free {encoding : LinkEncoding} {memory later : Memory.State}
    {todo : List Block} {block : Block} {low high : Int} (absent : block ∉ todo)
    (freed : memory.free block low high = some later)
    (chain : LinkChain encoding memory todo) : LinkChain encoding later todo :=
  LinkChain.frame (fun query member => ⟨free_other freed (fun same => absent (same ▸ member)),
    fun offset => by rw [free_contents freed]⟩) chain

/-- A pop after a link store reads the stored link. -/
private theorem LinkStore.load {encoding : LinkEncoding} {memory later : Memory.State}
    {block : Block} {next : Option Block} (stored : LinkStore encoding memory block next later) :
    LinkLoad encoding later block next := by
  obtain ⟨fits, stored⟩ := stored
  unfold Memory.State.storeBytes at stored
  split at stored
  · rename_i writable
    cases stored
    have length :
        (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress next)) ++
          [memory.contents block 6, memory.contents block 7]).length = 8 := by
      simp only [Memory.injectBytes, List.length_append, List.length_map,
        Memory.bytesOfNat_length, List.length_cons, List.length_nil]
    rw [length] at writable
    let cells := Memory.getCells (Memory.updateBlock memory.contents block
      (Memory.setCells (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress next)) ++
        [memory.contents block 6, memory.contents block 7]) 0 (memory.contents block)) block) 0 8
    refine ⟨cells, Memory.bytesOfNat 6 (encoding.headAddress next), ?_, ?_, ?_⟩
    · exact ite_eq_left
        (Memory.State.rangePermission_readable_of_writable _ _ _ _ _ writable)
    · simp only [cells, Memory.updateBlock, ↓reduceIte]
      rw [← length,
        Memory.getCells_setCells, List.take_left' (by
          simp only [Memory.injectBytes, List.length_map, Memory.bytesOfNat_length]),
        Memory.projectBytes_injectBytes]
    · exact Memory.natOfBytes_bytesOfNat_of_lt _ _ (Nat.lt_of_lt_of_eq fits (by decide))
  · cases stored

/-- A link that a pop reads is 6 concrete bytes, among them header bytes 4 and 5. -/
private theorem LinkLoad.bytes {encoding : LinkEncoding} {memory : Memory.State} {block : Block}
    {next : Option Block} (load : LinkLoad encoding memory block next) :
    (∃ a, memory.contents block 4 = .byte a) ∧ ∃ b, memory.contents block 5 = .byte b := by
  obtain ⟨cells, link, loaded, projected, -⟩ := load
  unfold Memory.State.loadBytes at loaded
  split at loaded
  · cases loaded
    have explicit :
        (Memory.getCells (memory.contents block) 0 (Int.toNat 8)).take 6 =
          [memory.contents block 0, memory.contents block 1, memory.contents block 2,
            memory.contents block 3, memory.contents block 4, memory.contents block 5] := rfl
    rw [explicit] at projected
    obtain ⟨_, _, -, p1, -⟩ := projectBytes_cons_eq_some projected
    obtain ⟨_, _, -, p2, -⟩ := projectBytes_cons_eq_some p1
    obtain ⟨_, _, -, p3, -⟩ := projectBytes_cons_eq_some p2
    obtain ⟨_, _, -, p4, -⟩ := projectBytes_cons_eq_some p3
    obtain ⟨a, _, e4, p5, -⟩ := projectBytes_cons_eq_some p4
    obtain ⟨b, _, e5, -, -⟩ := projectBytes_cons_eq_some p5
    exact ⟨⟨a, e4⟩, ⟨b, e5⟩⟩
  · cases loaded

/--
The invariant of the construction of a linked run (`real`) from a `Cascade` run (`model`), both
from `initial`, while the blocks `active` (the block being freed and the worklist) are not yet
freed: `LinkInvariant`, the conditions of `LinkReady` on `model`, no block twice in `active`,
readable counts of the active
blocks, active blocks in `objects`, and the frame: `real` keeps the frontier of `initial` and
every block outside `objects`.
-/
private structure LinkTrack (encoding : LinkEncoding) (objects : Block → Prop)
    (initial : Memory.State) (linked active : List Block) (model real : Memory.State) : Prop where
  invariant : LinkInvariant initial linked active model real
  ready : LinkReady encoding objects model
  nodup : active.Nodup
  readable : ∀ block ∈ active, model.validAccess .int32 block 0 .readable = true
  visits : ∀ block ∈ active, objects block
  frame : ∀ block, ¬ objects block → initial.AgreesAt real block
  frontier : real.nextBlock = initial.nextBlock

/-- A count that `model` reads at a block that is not active is the count `real` reads. -/
private theorem LinkInvariant.countAt_real {initial model real : Memory.State}
    {linked active : List Block} (invariant : LinkInvariant initial linked active model real)
    {block : Block} (inactive : block ∉ active) {rc : Int32}
    (count : DecRef.CountAt model block Offset.zero rc) :
    block ∉ linked ∧ DecRef.CountAt real block Offset.zero rc := by
  have notLinked : block ∉ linked := fun member =>
    (invariant.queued block member).elim inactive (fun freed =>
      HeaderFreed.not_countAt (memory := model)
        (fun offset low high => by rw [invariant.agree.currentPermission]; exact freed offset low high)
        count)
  refine ⟨notLinked, ?_⟩
  unfold DecRef.CountAt at count ⊢
  rw [← invariant.agree.load (fun _ _ ⟨member, _, _⟩ => notLinked member)]
  exact count

private theorem LinkTrack.store {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked active : List Block}
    (track : LinkTrack encoding objects initial linked active model real)
    {block : Block} {value : Value} (object : objects block)
    (stored : model.store .int32 block 0 value = some model') :
    ∃ real', real.store .int32 block 0 value = some real' ∧
      LinkTrack encoding objects initial linked active model' real' := by
  obtain ⟨real', stored', agree'⟩ := track.invariant.agree.symm.store stored
  refine ⟨real', stored', ⟨⟨agree'.symm, fun b member =>
      (track.invariant.queued b member).imp id (·.store stored'),
      kept_store track.invariant.kept stored⟩, track.ready.store stored, track.nodup,
    fun b member => ?_, track.visits, fun b outside => (track.frame b outside).trans
      (Memory.State.store_agreesAt_of_ne (fun same => outside (same ▸ object)) stored'), ?_⟩⟩
  · rw [Memory.State.validAccess_store stored]
    exact track.readable b member
  · rw [Memory.State.nextBlock_store stored']
    exact track.frontier

/-- A FieldDrop keeps every header field: it writes only counts. -/
private theorem FieldDrop.header {model model' : Memory.State} {todo todo' : List Block}
    {field : Value} (drop : FieldDrop model todo field model' todo') {block : Block}
    {position width : Int} {value : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value)) :
    Memory.dereference ProjectionHeaderClight.signedIntType model' block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value) := by
  cases drop with
  | scalar => exact read
  | shared _ _ stored => exact header_store stored valid signedness read
  | last => exact read
  | neverFreed => exact read
  | threaded _ _ _ _ stored => exact header_store stored valid signedness read

/-- A FieldDrop keeps every load from offset 4 on: it writes only counts. -/
private theorem FieldDrop.load_high {model model' : Memory.State} {todo todo' : List Block}
    {field : Value} (drop : FieldDrop model todo field model' todo') (block : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (high : 4 ≤ offset) :
    model'.load chunk block offset = model.load chunk block offset := by
  cases drop with
  | scalar => rfl
  | shared _ _ stored => exact load_store_high stored block chunk high
  | last => rfl
  | neverFreed => rfl
  | threaded _ _ _ _ stored => exact load_store_high stored block chunk high

/-- A FieldDrop keeps every permission. -/
private theorem FieldDrop.validAccess {model model' : Memory.State} {todo todo' : List Block}
    {field : Value} (drop : FieldDrop model todo field model' todo') (block : Block)
    (chunk : Clight.MemoryChunk) (offset : Int) (permission : Memory.Permission) :
    model'.validAccess chunk block offset permission =
      model.validAccess chunk block offset permission := by
  cases drop with
  | scalar => rfl
  | shared _ _ stored => exact Memory.State.validAccess_store stored chunk block offset permission
  | last => rfl
  | neverFreed => rfl
  | threaded _ _ _ _ stored =>
      exact Memory.State.validAccess_store stored chunk block offset permission

private theorem FieldDrop.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    {field : Value} (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (fresh : fieldFresh block todo field = true)
    (visit : ∀ {target : Block}, field = .pointer target Offset.zero →
      model.validAccess .int32 target 0 .readable = true → objects target)
    (drop : FieldDrop model todo field model' todo') :
    ∃ real' linked', LinkedFieldDrop encoding real todo field real' todo' ∧
      LinkTrack encoding objects initial linked' (block :: todo') model' real' ∧
      LinkChain encoding real' todo' := by
  have inactive : ∀ {target offset}, field = .pointer target offset →
      target ∉ block :: todo := by
    rintro target offset rfl member
    obtain ⟨different, notQueued⟩ := fieldFresh_pointer.mp fresh
    rcases List.mem_cons.mp member with same | queued
    · exact different same
    · exact notQueued queued
  have notQueued : ∀ {target offset}, field = .pointer target offset → target ∉ todo :=
    fun same member => inactive same (List.mem_cons_of_mem _ member)
  /- A push of `target`: the link store and the invariant after it. -/
  have push : ∀ {target : Block} {offset} {memory : Memory.State} {linked' : List Block},
      field = .pointer target offset →
      LinkTrack encoding objects initial linked' (block :: todo) model' memory →
      LinkChain encoding memory todo →
      model'.validAccess .int32 target 0 .readable = true →
      objects target →
      ∃ later, LinkStore encoding memory target todo.head? later ∧
        LinkTrack encoding objects initial (target :: linked') (block :: target :: todo) model'
          later ∧
        LinkChain encoding later (target :: todo) := by
    intro target offset memory linked' same track' chain' readable object
    have fits : encoding.headAddress todo.head? < 2 ^ 48 := by
      cases todo with
      | nil => exact Nat.two_pow_pos 48
      | cons head _ =>
          exact track'.ready.fits head
            (track'.visits head (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (track'.readable head (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have writable :
        memory.rangePermission .current target 0
          (0 + Int.ofNat (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress todo.head?)) ++
            [memory.contents target 6, memory.contents target 7]).length) .writable = true := by
      rw [show (0 : Int) + Int.ofNat (Memory.injectBytes (Memory.bytesOfNat 6
          (encoding.headAddress todo.head?)) ++
            [memory.contents target 6, memory.contents target 7]).length = 8 by
          simp only [Memory.injectBytes, List.length_append, List.length_map,
            Memory.bytesOfNat_length, List.length_cons, List.length_nil]
          rfl,
        rangePermission_congr (fun offset => by rw [track'.invariant.agree.currentPermission])]
      exact track'.ready.writable target object readable
    obtain ⟨later, stored⟩ : ∃ later, memory.storeBytes target 0
        (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress todo.head?)) ++
          [memory.contents target 6, memory.contents target 7]) = some later := by
      unfold Memory.State.storeBytes
      rw [ite_eq_left writable]
      exact ⟨_, rfl⟩
    have link : LinkStore encoding memory target todo.head? later := ⟨fits, stored⟩
    have absentBlock : target ≠ block := fun same' => inactive same (same' ▸ List.mem_cons_self ..)
    refine ⟨later, link, ⟨⟨track'.invariant.agree.link link, fun b member => ?_,
        track'.invariant.kept⟩, track'.ready, ?_, fun b member => ?_,
        fun b member => ?_, fun b outside => (track'.frame b outside).trans
          (Memory.State.storeBytes_agreesAt_of_ne (fun same => outside (same ▸ object)) stored),
        by rw [Memory.State.nextBlock_storeBytes stored]; exact track'.frontier⟩,
      link.load, chain'.link (notQueued same) link⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rcases track'.invariant.queued b member with active | freed
        · rcases List.mem_cons.mp active with rfl | queued
          · exact .inl (List.mem_cons_self ..)
          · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ queued))
        · exact .inr (freed.link link)
    · have nodup := track'.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at nodup ⊢
      exact ⟨⟨fun same' => absentBlock same'.symm, nodup.1⟩, notQueued same, nodup.2⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact track'.readable b (List.mem_cons_self ..)
      · rcases List.mem_cons.mp member with rfl | member
        · exact readable
        · exact track'.readable b (List.mem_cons_of_mem _ member)
    · rcases List.mem_cons.mp member with rfl | member
      · exact track'.visits b (List.mem_cons_self ..)
      · rcases List.mem_cons.mp member with rfl | member
        · exact object
        · exact track'.visits b (List.mem_cons_of_mem _ member)
  cases drop with
  | scalar odd => exact ⟨real, linked, .scalar odd, track, chain⟩
  | shared count above stored =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      obtain ⟨real', stored', track'⟩ := track.store (visit rfl (countAt_readable count)) stored
      exact ⟨real', linked, .shared count' (Int32.not_le.mp above) stored', track',
        chain.store (notQueued rfl) stored'⟩
  | last count =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      obtain ⟨later, link, track', chain'⟩ :=
        push rfl track chain (countAt_readable count) (visit rfl (countAt_readable count))
      exact ⟨later, _, .last count' link, track', chain'⟩
  | neverFreed count notAbove notOne frozen =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      exact ⟨real, linked, .neverFreed count' notAbove notOne frozen, track, chain⟩
  | @threaded target rc _ count notAbove notOne live stored =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      have object := visit rfl (countAt_readable count)
      obtain ⟨real', stored', track'⟩ := track.store object stored
      have chain' := chain.store (notQueued rfl) stored'
      by_cases lastCount : rc = -1
      · subst lastCount
        have zero : ((-1 : Int32) + 1).toUInt32 = 0 := by decide
        rw [zero] at stored'
        have readable : model'.validAccess .int32 target 0 .readable = true := by
          rw [Memory.State.validAccess_store stored]
          exact countAt_readable count
        obtain ⟨later, link, track'', chain''⟩ := push rfl track' chain' readable object
        rw [ite_eq_left rfl]
        exact ⟨later, _, .threadedLast count' stored' link, track'', chain''⟩
      · rw [ite_eq_right lastCount]
        have drop := LinkedFieldDrop.threaded (encoding := encoding) (todo := todo) count'
          notAbove notOne live lastCount stored'
        exact ⟨real', linked, drop, track', chain'⟩

private theorem FieldDrops.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial : Memory.State} {block : Block} :
    ∀ {index count : Nat} {model model' real : Memory.State} {linked todo todo' : List Block},
      LinkTrack encoding objects initial linked (block :: todo) model real →
      LinkChain encoding real todo →
      (∀ i target, index ≤ i → i < index + count →
        model.load .int64 block (Int.ofNat (8 + 8 * i)) = some (.pointer target Offset.zero) →
        model.validAccess .int32 target 0 .readable = true → objects target) →
      FieldDrops block index count model todo model' todo' →
      ∃ real' linked', LinkedFieldDrops encoding block index count real todo real' todo' ∧
        LinkTrack encoding objects initial linked' (block :: todo') model' real' ∧
        LinkChain encoding real' todo'
  | _, _, _, _, real, linked, _, _, track, chain, _, .done =>
      ⟨real, linked, .done, track, chain⟩
  | index, _, _, _, _, _, _, _, track, chain, visit, .next read fresh drop rest => by
      have read' := (track.invariant.agree.load (chunk := .int64) (block := block)
        (offset := Int.ofNat (8 + 8 * index)) (fun i below ⟨_, low, high⟩ => by
          simp only [Memory.chunkSize] at below
          simp only [Int.ofNat_eq_natCast] at high
          omega)).symm.trans read
      obtain ⟨middle, middleLinked, drop', middleTrack, middleChain⟩ :=
        FieldDrop.linked track chain fresh
          (fun {target} same targetReadable =>
            visit index target (Nat.le_refl _) (by omega) (same ▸ read) targetReadable)
          drop
      obtain ⟨later, laterLinked, rest', laterTrack, laterChain⟩ :=
        FieldDrops.linked middleTrack middleChain
          (fun i target low below field targetReadable =>
            visit i target (by omega) (by omega)
              ((drop.load_high block .int64
                (by simp only [Int.ofNat_eq_natCast]; omega)).symm.trans field)
              ((drop.validAccess target .int32 0 .readable).symm.trans targetReadable))
          rest
      exact ⟨later, laterLinked, .next read' fresh drop' rest', laterTrack, laterChain⟩

/-- Under `LinkInvariant`, a block whose `m_tag` `model` reads held bytes at bytes 4 and 5 in
`initial`. -/
private theorem LinkInvariant.initialBytes {initial model real : Memory.State}
    {linked active : List Block} {block : Block} {value : UInt32}
    (invariant : LinkInvariant initial linked active model real)
    (tagRead :
      Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int value)) :
    (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b := by
  obtain ⟨⟨a, e4⟩, ⟨b, e5⟩⟩ := tag_bytes tagRead
  exact ⟨⟨a, (invariant.kept block 4 (by decide) (by decide)).symm.trans e4⟩,
    ⟨b, (invariant.kept block 5 (by decide) (by decide)).symm.trans e5⟩⟩

/-- Under `LinkTrack` with active blocks `block :: todo` and the links of `todo` in `real`, the
release of `block` by CompCert's `free` in `model` (`Memory.State.mallocFree`) is one in `real`
with the same size word, of at least 8, after which the track holds with active blocks `todo` and
the links of `todo` hold in the new `real`. -/
private theorem LinkTrack.freeHead {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (freed : model.mallocFree block = some model') :
    ∃ (size : UInt64) (real' : Memory.State), real.load .int64 block (-8) = some (.long size) ∧
      8 ≤ size.toNat ∧ real.mallocFree block = some real' ∧
      LinkTrack encoding objects initial linked todo model' real' ∧
        LinkChain encoding real' todo := by
  obtain ⟨size, modelWord, modelFree⟩ := Memory.State.mallocFree_eq_some freed
  have header : 8 ≤ size.toNat :=
    track.ready.size block size (track.visits block (List.mem_cons_self ..))
      (track.readable block (List.mem_cons_self ..)) modelWord
  have sizeWord : real.load .int64 block (-8) = some (.long size) :=
    (track.invariant.agree.load (chunk := .int64) (block := block) (offset := -8)
      (fun i below ⟨_, low, _⟩ => by
        simp only [Memory.chunkSize] at below; omega)).symm.trans modelWord
  obtain ⟨finalReal, freed', finalAgree⟩ := track.invariant.agree.symm.free modelFree
  have absent : block ∉ todo := (List.nodup_cons.mp track.nodup).1
  have eightBytes : (8 : Int) ≤ Int.ofNat size.toNat := by
    simp only [Int.ofNat_eq_natCast]; omega
  refine ⟨size, finalReal, sizeWord, header,
    (Memory.State.mallocFree_eq_free sizeWord).trans freed',
    ⟨⟨finalAgree.symm, fun b member => ?_, kept_free track.invariant.kept modelFree⟩,
      track.ready.free (by decide) (by omega) modelFree,
      (List.nodup_cons.mp track.nodup).2, fun b member => ?_,
      fun b member => track.visits b (List.mem_cons_of_mem _ member),
      fun b outside => (track.frame b outside).trans
        (Memory.State.free_agreesAt_of_ne
          (fun same => outside (same ▸ track.visits block (List.mem_cons_self ..))) freed'),
      by rw [Memory.State.nextBlock_free freed']; exact track.frontier⟩,
    chain.free absent freed'⟩
  · rcases track.invariant.queued b member with active | headerFreed
    · rcases List.mem_cons.mp active with rfl | queued
      · exact .inr (HeaderFreed.of_free (by decide) eightBytes freed')
      · exact .inl queued
    · exact .inr (headerFreed.free freed')
  · have different : b ≠ block := fun same => absent (same ▸ member)
    rw [validAccess_congr (free_other modelFree different)]
    exact track.readable b (List.mem_cons_of_mem _ member)

/-- Under `LinkTrack` with `block` active, an `m_tag` read in `model` is the same read in `real`
when bytes 4 and 5 of `block` hold bytes in `real`. -/
private theorem LinkTrack.tagRead {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model real : Memory.State} {linked todo : List Block} {block : Block} {tag : UInt32}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (tagRead :
      Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag)) :
    Memory.dereference ProjectionHeaderClight.signedIntType real block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) :=
  headerField_of_high track.invariant.agree.currentPermission.symm
    (track.invariant.agree.contents block 6 (fun ⟨_, _, below⟩ => by omega)).symm
    (track.invariant.agree.contents block 7 (fun ⟨_, _, below⟩ => by omega)).symm
    byte4 byte5 (.inr rfl) tagRead

/-- Under `LinkTrack` with active blocks `block :: todo` and the links of `todo` in `real`, drops
of the fields of `block` from index `index` in `model`, whose targets that can be read are
objects, then the release of `block` by CompCert's `free`, are linked drops and a release in
`real` with a size word of at least 8, after which the track holds with active blocks `todo'` and
the links of `todo'` hold in the new `real`. -/
private theorem LinkTrack.dropsFree {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model dropped model' real : Memory.State} {linked todo todo' : List Block}
    {block : Block} {index count : Nat}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (closed : ∀ i target, index ≤ i → i < index + count →
      model.load .int64 block (Int.ofNat (8 + 8 * i)) = some (.pointer target Offset.zero) →
      model.validAccess .int32 target 0 .readable = true → objects target)
    (drops : FieldDrops block index count model todo dropped todo')
    (freed : dropped.mallocFree block = some model') :
    ∃ (size : UInt64) (droppedReal real' : Memory.State) (linked' : List Block),
      LinkedFieldDrops encoding block index count real todo droppedReal todo' ∧
      droppedReal.load .int64 block (-8) = some (.long size) ∧ 8 ≤ size.toNat ∧
      droppedReal.mallocFree block = some real' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  obtain ⟨droppedReal, droppedLinked, drops', droppedTrack, droppedChain⟩ :=
    FieldDrops.linked track chain closed drops
  obtain ⟨size, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    droppedTrack.freeHead droppedChain freed
  exact ⟨size, droppedReal, finalReal, droppedLinked, drops', sizeWord, header, freed',
    finalTrack, finalChain⟩
/-- The links of a worklist give the pop of its head, the links of its tail and bytes 4 and 5 of
its head. -/
private theorem LinkChain.pop {encoding : LinkEncoding} {memory : Memory.State} :
    ∀ {todo : List Block}, LinkChain encoding memory todo →
      LinkPop encoding memory todo ∧ LinkChain encoding memory todo.tail ∧
        ∀ head ∈ todo.head?,
          (∃ a, memory.contents head 4 = .byte a) ∧ ∃ b, memory.contents head 5 = .byte b
  | [], _ => ⟨trivial, trivial, fun _ member => by cases member⟩
  | _ :: _, chain => ⟨chain.1, chain.2, fun _ member => by cases member; exact chain.1.bytes⟩

private theorem ConstructorRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (release : ConstructorRelease model block todo model' todo') :
    ∃ real' linked', LinkedConstructorRelease encoding initial real block todo real' todo' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  cases release with
  | @intro tag objectFields dropped _ _ tagRead tagFit otherRead otherFit drops freed =>
  have high : ∀ offset, 6 ≤ offset → real.contents block offset = model.contents block offset :=
    fun offset above =>
      (track.invariant.agree.contents block offset (fun ⟨_, _, below⟩ => by omega)).symm
  have tagRead' := headerField_of_high track.invariant.agree.currentPermission.symm
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inr rfl) tagRead
  have otherRead' := headerField_of_high track.invariant.agree.currentPermission.symm
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inl rfl) otherRead
  obtain ⟨droppedReal, droppedLinked, drops', droppedTrack, droppedChain⟩ :=
    FieldDrops.linked track chain
      (fun i target _ below field targetReadable => track.ready.closed block objectFields i target
        (track.visits block (List.mem_cons_self ..)) (track.readable block (List.mem_cons_self ..))
        otherRead otherFit (by omega) field targetReadable)
      drops
  obtain ⟨_, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    droppedTrack.freeHead droppedChain freed
  exact ⟨finalReal, droppedLinked, .intro tagRead' tagFit otherRead' otherFit
      (track.invariant.initialBytes tagRead) drops' sizeWord header freed',
    finalTrack, finalChain⟩

/-- Under `LinkTrack` with active blocks `block :: todo`, the read of the tag of the special kind
`kind` and CompCert's `free` of `block` in `model` are a linked release in `real`, after which the
track holds with active blocks `todo` and the links of `todo` hold in the new `real`. -/
private theorem LinkedSpecialRelease.of_free {encoding : LinkEncoding} {objects : Block → Prop}
    {kind : SpecialTag} {initial model model' real : Memory.State} {linked todo : List Block}
    {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (tagRead : Memory.dereference ProjectionHeaderClight.signedIntType model block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode kind))))
    (freed : model.mallocFree block = some model') :
    ∃ real', LinkedSpecialRelease kind initial real block real' ∧
      LinkTrack encoding objects initial linked todo model' real' ∧
        LinkChain encoding real' todo := by
  obtain ⟨_, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    track.freeHead chain freed
  exact ⟨finalReal, .intro (track.tagRead byte4 byte5 tagRead)
    (track.invariant.initialBytes tagRead) sizeWord header freed', finalTrack, finalChain⟩

/-- Under `LinkTrack` with active blocks `block :: todo`, a `ClosureRelease` of the closure `block`
in `model` is a linked release in `real`, after which the track holds with active blocks `todo'`
and the links of `todo'` hold in the new `real`. -/
private theorem ClosureRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (release : ClosureRelease model block todo model' todo') :
    ∃ real' linked', LinkedClosureRelease encoding initial real block todo real' todo' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  cases release with
  | @intro fixed dropped _ _ tagRead fixedRead fixedFit drops freed =>
  have fixedRead' := (track.invariant.agree.load (chunk := .int16Unsigned) (block := block)
    (offset := 18) (fun i below ⟨_, low, high⟩ => by omega)).symm.trans fixedRead
  obtain ⟨_, _, finalReal, linked', drops', sizeWord, header, freed', finalTrack, finalChain⟩ :=
    track.dropsFree chain
      (fun i target low below field targetReadable => track.ready.closedFixed block fixed i target
        (track.visits block (List.mem_cons_self ..)) (track.readable block (List.mem_cons_self ..))
        tagRead fixedRead fixedFit low below field targetReadable)
      drops freed
  exact ⟨finalReal, linked', .intro (track.tagRead byte4 byte5 tagRead) fixedRead' fixedFit
      (track.invariant.initialBytes tagRead) drops' sizeWord header freed',
    finalTrack, finalChain⟩

private theorem Cascade.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial : Memory.State} :
    ∀ {model : Memory.State} {active : List Block} {model' : Memory.State},
      Cascade model active model' →
      ∀ {real : Memory.State} {linked : List Block},
        LinkTrack encoding objects initial linked active model real →
        LinkChain encoding real active.tail →
        (∀ head ∈ active.head?,
          (∃ a, real.contents head 4 = .byte a) ∧ ∃ b, real.contents head 5 = .byte b) →
        ∃ real' linked', LinkedCascade encoding initial real active real' ∧
          LinkTrack encoding objects initial linked' [] model' real'
  | _, _, _, .done, real, linked, track, _, _ => ⟨real, linked, .done, track⟩
  | _, _, _, @Cascade.next _ _ _ block _ laterTodo release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, middleLinked, release', middleTrack, middleChain⟩ :=
        ConstructorRelease.linked track chain byte4 byte5 release
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .next release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.mpz _ _ _ block _ (.intro tagRead freed) rest, _, _, track, chain,
      bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, release', middleTrack, middleChain⟩ :=
        LinkedSpecialRelease.of_free track chain byte4 byte5 tagRead freed
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .mpz release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.closure _ _ _ block _ _ release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, middleLinked, release', middleTrack, middleChain⟩ :=
        ClosureRelease.linked track chain byte4 byte5 release
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .closure release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.scalar _ _ _ block _ (.intro scalarKind tagRead freed) rest, _, _, track,
      chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, release', middleTrack, middleChain⟩ :=
        LinkedSpecialRelease.of_free track chain byte4 byte5 tagRead freed
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .scalar scalarKind release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.array _ _ _ block _ _ release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      -- the array release in `real`: `track.dropsFree` over the elements, which name objects
      cases release with
      | @intro size dropped _ _ tagRead sizeRead drops freed =>
      have sizeRead' := (track.invariant.agree.load (chunk := .int64) (block := block)
        (offset := 8) (fun i below ⟨_, low, high⟩ => by omega)).symm.trans sizeRead
      obtain ⟨_, _, middle, middleLinked, drops', sizeWord, header, freed', middleTrack,
          middleChain⟩ :=
        track.dropsFree chain
          (fun i target low below field targetReadable => track.ready.closedElements block size i
            target (track.visits block (List.mem_cons_self ..))
            (track.readable block (List.mem_cons_self ..)) tagRead sizeRead low below field
            targetReadable)
          drops freed
      have release' : LinkedArrayRelease encoding initial _ block _ middle _ :=
        .intro (track.tagRead byte4 byte5 tagRead) sizeRead'
          (track.invariant.initialBytes tagRead) drops' sizeWord header freed'
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .array release' pop rest', finalTrack⟩

/-- The count of the block that `lean_dec_ref_cold` starts on can be read. -/
theorem ColdRelease.count_readable {memory final : Memory.State} {block : Block}
    (run : ColdRelease memory block final) :
    memory.validAccess .int32 block 0 .readable = true := by
  cases run with
  | retained count => exact countAt_readable count
  | counted count => exact countAt_readable count
  | released count => exact countAt_readable count

/--
Every `ColdRelease` run on a block of `objects` from a memory that satisfies `LinkReady` over
`objects` is a run of the loop with its worklist links (`LinkedColdRelease`) from the same memory
whose final memory has the same permissions and frontier as the `ColdRelease` one, and the same
contents except in header bytes 0..5 of blocks `linked` whose 8 header bytes the linked run
leaves without permission; the linked run keeps the frontier of the memory and the contents and
permissions of every block outside `objects`. With `LinkedColdRelease.coldRelease` the two runs
correspond in both directions. Over the blocks whose count can be read
(`LinkReady.ofReadable`, with `ColdRelease.count_readable` for the block) this is the statement
over every block whose count can be read.
-/
theorem ColdRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {memory modelFinal : Memory.State} {block : Block} (ready : LinkReady encoding objects memory)
    (root : objects block) (run : ColdRelease memory block modelFinal) :
    ∃ final linked, LinkedColdRelease encoding memory block final ∧
      LinkAgree linked modelFinal final ∧ (∀ freedBlock ∈ linked, HeaderFreed final freedBlock) ∧
      final.nextBlock = memory.nextBlock ∧
      ∀ other, ¬ objects other → memory.AgreesAt final other := by
  cases run with
  | retained count cold =>
      exact ⟨memory, [], .retained count cold, LinkAgree.refl _ _,
        (fun _ member => nomatch member), rfl,
        fun other _ => Memory.State.AgreesAt.refl memory other⟩
  | counted count cold changed store =>
      exact ⟨modelFinal, [], .counted count cold changed store, LinkAgree.refl _ _,
        (fun _ member => nomatch member), Memory.State.nextBlock_store store,
        fun _ outside =>
          Memory.State.store_agreesAt_of_ne (fun same => outside (same ▸ root)) store⟩
  | @released rc _ count cold cascade =>
      have start : ∀ {real : Memory.State} {linked : List Block},
          LinkAgree linked memory real → (∀ b ∈ linked, b = block) →
          (∃ a, real.contents block 4 = .byte a) → (∃ b, real.contents block 5 = .byte b) →
          (∀ other, ¬ objects other → memory.AgreesAt real other) →
          real.nextBlock = memory.nextBlock →
          ∃ final linked', LinkedCascade encoding memory real [block] final ∧
            LinkAgree linked' modelFinal final ∧
            (∀ freedBlock ∈ linked', HeaderFreed final freedBlock) ∧
            final.nextBlock = memory.nextBlock ∧
            ∀ other, ¬ objects other → memory.AgreesAt final other := by
        intro real linked agree only byte4 byte5 frame frontier
        obtain ⟨final, linked', cascade', track⟩ := Cascade.linked cascade
          (real := real) (linked := linked)
          ⟨⟨agree, fun b member => .inl (by rw [only b member]; exact List.mem_cons_self ..),
              fun _ _ _ _ => rfl⟩,
            ready, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
            fun b member => by
              rw [List.mem_singleton.mp member]
              exact countAt_readable count,
            fun b member => by
              rw [List.mem_singleton.mp member]
              exact root,
            frame, frontier⟩
          trivial (fun head member => by
            cases member
            exact ⟨byte4, byte5⟩)
        exact ⟨final, linked', cascade', track.invariant.agree,
          fun b member => (track.invariant.queued b member).resolve_left (fun empty => nomatch empty),
          track.frontier, track.frame⟩
      have modelBytes : (∃ a, memory.contents block 4 = .byte a) ∧
          ∃ b, memory.contents block 5 = .byte b := by
        cases cascade with
        | next release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | mpz release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | closure release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | scalar release _ => cases release with | intro _ tagRead => exact tag_bytes tagRead
        | array release _ => cases release with | intro tagRead => exact tag_bytes tagRead
      rw [RcModel.decRefCold_eq] at cold
      by_cases one : rc = 1
      · subst one
        obtain ⟨final, linked, cascade', agree, freed, frontier, frame⟩ :=
          start (LinkAgree.refl [] memory) (fun _ member => nomatch member) modelBytes.1 modelBytes.2
            (fun other _ => Memory.State.AgreesAt.refl memory other) rfl
        exact ⟨final, linked, .released count cascade', agree, freed, frontier, frame⟩
      · have shared : rc = -1 := by
          simp only [bne_iff_ne, ne_eq, one, not_false_eq_true, ↓reduceIte] at cold
          split at cold
          · cases cold
          · split at cold
            · cases cold
            · rename_i notShared
              simpa using notShared
        subst shared
        have writable := ready.writable block root (countAt_readable count)
        obtain ⟨stored, storedEq⟩ : ∃ stored, memory.store .int32 block 0 (.int 0) = some stored := by
          unfold Memory.State.store
          have access : memory.validAccess .int32 block 0 .writable = true := by
            simp only [Memory.State.validAccess, Bool.and_eq_true]
            refine ⟨?_, by decide⟩
            simp only [Memory.State.rangePermission] at writable ⊢
            rw [show ((0 : Int) + Int.ofNat (Memory.chunkSize .int32) - 0).toNat = 4 from rfl]
            rw [show ((8 : Int) - 0).toNat = 4 + 4 from rfl] at writable
            simp only [Memory.allOffsets, Bool.and_eq_true] at writable ⊢
            exact ⟨writable.1, writable.2.1, writable.2.2.1, writable.2.2.2.1, trivial⟩
          rw [ite_eq_left access]
          exact ⟨_, rfl⟩
        have agree := (LinkAgree.refl [] memory).storeCount storedEq
        obtain ⟨final, linked, cascade', agree', freed, frontier, frame⟩ :=
          start agree (fun b member => List.mem_singleton.mp member)
            (by rw [store_high storedEq block 4 (by decide)]; exact modelBytes.1)
            (by rw [store_high storedEq block 5 (by decide)]; exact modelBytes.2)
            (fun _ outside =>
              Memory.State.store_agreesAt_of_ne (fun same => outside (same ▸ root)) storedEq)
            (Memory.State.nextBlock_store storedEq)
        exact ⟨final, linked, .releasedShared count storedEq cascade', agree', freed, frontier,
          frame⟩

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
