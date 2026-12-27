/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad
public import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# The deletion loop of `lean_dec_ref_cold` with its worklist links

`RefCountRuntimeLayer.ColdRelease` does not write the worklist links of the Lean 4.37 deletion
loop. This file states the loop of the machine code of `lean_dec_ref_cold` with its
links (`LinkedColdRelease`), for any injective assignment of nonzero addresses to blocks
(`LinkEncoding`):

* a push (`5e3-5ee`) stores the address of the worklist head, 0 for an empty worklist, in
  header bytes 0..5 of the pushed block and writes bytes 6 and 7 back, an 8-byte store that
  needs write permission (`LinkStore`);
* after each `lean_del_core` the pop (`61d`, masked at `620`) loads the link of the new head
  (`LinkPop`), so each block of the worklist argument of `LinkedCascade` after the head is the
  block the link of the block before it decodes to (`LinkLoad.unique`);
* a thread-shared root gets the count 0 (`lock incl`), the counts and header fields are read
  from the memory these stores leave, and `mi_free` releases the block as CompCert's `free`
  does (`Memory.State.mallocFree`): from byte -8 to the size word that `malloc` stored there;
* a big number (`m_tag` 250) goes to `lean_del_core_other` (`628-62e`), which releases its limbs
  outside the Clight memory, frees the block by `mi_free` and keeps the worklist
  (`LinkedSpecialRelease`, `LinkedMpzRelease`);
* a closure (`m_tag` 245) goes to `lean_del_core_other`, which runs `dec` on its fixed arguments
  with the same pushes and frees the block by `mi_free_size` (`LinkedClosureRelease`);
* an array (`m_tag` 246) goes to `lean_del_core_other`, which runs `dec` on its elements with the
  same pushes and frees the block by `mi_free_size`, with the size that it computes from the
  capacity word (`SizedBlock`, `LinkedArrayRelease`);
* a thunk (`m_tag` 251) or a reference (`m_tag` 253) goes to `lean_del_core_other`, which runs
  `dec` on its words that are not null with the same pushes and frees the block by `mi_free`
  (`LinkedCellRelease`);
* a string (`m_tag` 249) or a scalar array (`m_tag` 248) goes to `lean_del_core_other`, which
  frees the block by `mi_free_size`, with the size that it computes from the capacity word
  (`SizedBlock`), and keeps the worklist (`LinkedSpecialRelease`);
* a file or a lock (`m_tag` 254) goes to `lean_del_core_other`, which calls the finalizer of its
  class, frees the block by `mi_free` and keeps the worklist (`LinkedSpecialRelease`).

Every field drop carries the worklist condition `fieldFresh`.

`LinkedColdRelease.coldRelease`: every run of the linked loop is a `ColdRelease` run whose
final memory has the same permissions and frontier and the same contents except in header
bytes 0..5 of blocks whose 8 header bytes both runs leave without permission. So under the
worklist condition no link byte is read as a count or a header field: the field drops read
counts only of blocks that are neither queued nor freed, and `lean_del_core` reads only
`m_other` and `m_tag` (bytes 6 and 7), which a link store rewrites with their own value.

The converse, a run of the linked loop for every `ColdRelease` run, is `ColdRelease.linked`
(`Layers/RefCountLinkReady.lean`).
-/

@[expose] public section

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
`set_next(c, todo)` as `lean_dec_ref_cold.s:5e3-5ee` runs it on a pushed block, when the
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
The pop of `lean_dec_ref_cold.s:61d-620` at the worklist head `block`: the 8-byte load at
`block` (`61d`), masked to its low 48 bits (`620`), is the address of `next`, the worklist head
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
The pop before `lean_del_core` runs on the next worklist head (`lean_dec_ref_cold.s:615-623`):
nothing when the worklist is empty, and otherwise the link of its head, which is the address of
the head after it.
-/
def LinkPop (encoding : LinkEncoding) (memory : Memory.State) : List Block → Prop
  | [] => True
  | head :: rest => LinkLoad encoding memory head rest.head?

/--
`dec(c, todo)` of the loop (`lean_dec_ref_cold.s:5cd-603`): as `FieldDrop`, except that a push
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
`lean_del_core` on a constructor block in the loop (`lean_dec_ref_cold.s:5a0-615`): it reads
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
`lean_del_core` in the loop on a block of the special kind `kind` that names no object: a big number
(`m_tag` 250, `LeanMPZ`, `SpecialTag.encode .mpz`), a string (249, `LeanString`), a scalar array
(248, `LeanScalarArray`) or an external object of a plain class (254, `LeanExternal`). `lean_dec_ref_cold.s:5a0-5ab` reads the header word at byte 4 and sends
`m_tag` to `lean_del_core_other` (`628-62e`, with the worklist head in `rdx`). Its jump table entry
for 250 (`lean_del_core_other.s:a7a9-a7c0`) runs `mpz::~mpz` on the value at byte 8, which releases
the limbs outside the Clight memory, and calls `mi_free`; its entries for a string (`a73c-a744`) and
a scalar array (`a856-a866`) compute the size of the block from its capacity word (`sized`) and call
`mi_free_size` (`a8d3`). For an external object it calls `m_class->m_finalize` on `m_data`
(object.cpp:426-427), which closes the file or destroys the lock outside the Clight memory
(`PlainClass`), and frees the block. Each releases the block as CompCert's `free` does
(`Memory.State.mallocFree`): they read the size word `size` at byte -8 that `malloc` stored, at
least the 8 header bytes, and free the bytes from -8 to `size`. The entry returns the worklist head
unchanged (`a909`), so the loop pops the rest of the worklist (`633-639`). Bytes 4 and 5 of the
header word, which a link overwrites, held bytes in the memory `initial` where `lean_dec_ref_cold`
started.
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
      (sized : SizedBlock kind memory block)
      (sizeWord : memory.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : memory.mallocFree block = some finalMemory) :
      LinkedSpecialRelease kind initial memory block finalMemory

/-- `lean_del_core` on a big number in the loop (`LinkedSpecialRelease` at `m_tag` 250). -/
abbrev LinkedMpzRelease : Memory.State → Memory.State → Block → Memory.State → Prop :=
  LinkedSpecialRelease .mpz

/--
`lean_del_core` on a closure in the loop: `lean_dec_ref_cold.s:5a0-5ab` reads the header word at
byte 4 and sends `m_tag` 245 (`LeanClosure`, `SpecialTag.encode .closure`) to
`lean_del_core_other` (`628-62e`, with the worklist head in `rdx`), whose jump table entry for 245
(`lean_del_core_other.s:a749-a7a7`) reads `m_num_fixed`, the 16-bit field at byte 18, and runs
`dec` on the fixed arguments at bytes 24, 32, …, the 8-byte words with index 2 and on, in order,
with the same pushes as the loop, computes the size of the block from `m_num_fixed` and calls
`mi_free_size` (`a8c0-a8d3`), which releases the block as CompCert's `free` does
(`Memory.State.mallocFree`): it reads the size word `size` at byte -8 that `malloc` stored, at
least the 8 header bytes, and frees the bytes from -8 to `size`. It returns the new worklist head
(`a909`), so the loop pops it (`633-639`). Bytes 4 and 5 of the header word, which a link
overwrites, held bytes in the memory `initial` where `lean_dec_ref_cold` started.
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
`lean_del_core` on an array in the loop: `lean_dec_ref_cold.s:5a0-5ab` reads the header word at
byte 4 and sends `m_tag` 246 (`LeanArray`, `SpecialTag.encode .array`) to `lean_del_core_other`
(`628-62e`, with the worklist head in `rdx`), whose jump table entry for 246
(`lean_del_core_other.s:a7c5-a831`) reads `m_size`, the 64-bit word at byte 8, and runs `dec` on
the elements at bytes 24, 32, …, the 8-byte words with index 2 and on, in order, with the same
pushes as the loop, computes the size of the block from the capacity word (`a825-a831`, `sized`) and
calls `mi_free_size` (`a8d3`), which releases the block as CompCert's
`free` does (`Memory.State.mallocFree`): it reads the size word `size` at byte -8 that `malloc`
stored, at least the 8 header bytes, and frees the bytes from -8 to `size`. It returns the new
worklist head (`a909`), so the loop pops it (`633-639`). Bytes 4 and 5 of the header word, which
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
      (sized : SizedBlock .array dropped block)
      (sizeWord : dropped.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : dropped.mallocFree block = some finalMemory) :
      LinkedArrayRelease encoding initial memory block todo finalMemory laterTodo

/-- `dec` on the words `words` of the block that are not null, in order, under the worklist
condition, as `NullableDrops`. -/
inductive LinkedNullableDrops (encoding : LinkEncoding) (block : Block) :
    List Nat → Memory.State → List Block → Memory.State → List Block → Prop
  | done {memory : Memory.State} {todo : List Block} :
      LinkedNullableDrops encoding block [] memory todo memory todo
  | null {index : Nat} {words : List Nat} {memory later : Memory.State}
      {todo laterTodo : List Block}
      (read : memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.long 0))
      (rest : LinkedNullableDrops encoding block words memory todo later laterTodo) :
      LinkedNullableDrops encoding block (index :: words) memory todo later laterTodo
  | drop {index : Nat} {words : List Nat} {memory middle later : Memory.State}
      {todo middleTodo laterTodo : List Block}
      (first : LinkedFieldDrops encoding block index 1 memory todo middle middleTodo)
      (rest : LinkedNullableDrops encoding block words middle middleTodo later laterTodo) :
      LinkedNullableDrops encoding block (index :: words) memory todo later laterTodo

/--
`lean_del_core` on a thunk or a reference in the loop: `lean_dec_ref_cold.s:5a0-5ab` reads the
header word at byte 4 and sends `m_tag` 251 (`LeanThunk`) and 253 (`LeanRef`) to
`lean_del_core_other` (`628-62e`, with the worklist head in `rdx`), whose jump table entries for
them (`lean_del_core_other.s:a868-a8a5` and `a70c-a728`) run `dec` on the words `nullableWords`
that are not null, in order, with the same pushes as the loop, and call `mi_free` (`a904`), which
releases the block as CompCert's `free` does (`Memory.State.mallocFree`): it reads the size word
`size` at byte -8 that `malloc` stored, at least the 8 header bytes, and frees the bytes from -8 to
`size`. It returns the new worklist head (`a909`), so the loop pops it (`633-639`). Bytes 4 and 5
of the header word, which a link overwrites, held bytes in the memory `initial` where
`lean_dec_ref_cold` started.
-/
inductive LinkedCellRelease (encoding : LinkEncoding) (initial memory : Memory.State)
    (block : Block) (todo : List Block) : Memory.State → List Block → Prop
  | intro {kind : SpecialTag} {words : List Nat} {size : UInt64}
      {dropped finalMemory : Memory.State} {laterTodo : List Block}
      (cell : nullableWords kind = some words)
      (tagRead :
        Memory.dereference ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat (SpecialTag.encode kind))))
      (headerBytes :
        (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b)
      (drops : LinkedNullableDrops encoding block words memory todo dropped laterTodo)
      (sizeWord : dropped.load .int64 block (-8) = some (.long size))
      (header : 8 ≤ size.toNat)
      (freed : dropped.mallocFree block = some finalMemory) :
      LinkedCellRelease encoding initial memory block todo finalMemory laterTodo

/--
The loop of `lean_dec_ref_cold.s:5a0-639`: `lean_del_core` on the worklist head (a constructor,
`next`, a big number, `mpz`, a closure, `closure`, a string, scalar array, file or lock, `scalar`, an
array, `array`, or a thunk or a reference, `cell`) until the worklist is empty. The list argument is the
worklist: its head is the block in `rdi`, and each block after it is the one whose address the link
of the block before it holds. After each `lean_del_core` the pop (`LinkPop`) loads the link of the
new head from its header and masks it, and the block it gives is the next element of the list, so
each block is the one the stored link decodes to (`LinkLoad.unique`).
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
      {kind : SpecialTag} (scalarKind : kind = .string ∨ kind = .scalarArray ∨ kind = .external)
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
  | cell {memory middle finalMemory : Memory.State} {block : Block}
      {todo laterTodo : List Block}
      (release : LinkedCellRelease encoding initial memory block todo middle laterTodo)
      (pop : LinkPop encoding middle laterTodo)
      (rest : LinkedCascade encoding initial middle laterTodo finalMemory) :
      LinkedCascade encoding initial memory (block :: todo) finalMemory

/--
`lean_dec_ref_cold(o)` as `lean_dec_ref_cold.s:570-583` enters the loop: a count of 1 runs it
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

/-- Two contents functions that agree on `count` offsets from `offset` give the same cells. -/
theorem getCells_congr {f g : Int → Memory.MemValue} :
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

/-- A link that is stored after a count in the same header is the link stored alone: it writes the
bytes of the count again, and keeps the header bytes 6 and 7, which the count does not reach. -/
theorem LinkStore.after_count {encoding : LinkEncoding} {memory stored later : Memory.State}
    {block : Block} {next : Option Block} {value : Value}
    (count : memory.store .int32 block 0 value = some stored) :
    LinkStore encoding stored block next later ↔ LinkStore encoding memory block next later := by
  unfold Memory.State.store at count
  split at count
  · cases count
    have kept : ∀ offset : Int, 4 ≤ offset →
        Memory.setCells (Memory.encode .int32 value) 0 (memory.contents block) offset =
          memory.contents block offset := fun offset high =>
      Memory.setCells_of_ge _ _ (by
        rw [Memory.encode_length]
        simp only [Memory.chunkSize, Int.ofNat_eq_natCast]
        omega)
    have over : ∀ cells : List Memory.MemValue, cells.length = 8 →
        Memory.setCells cells 0
            (Memory.setCells (Memory.encode .int32 value) 0 (memory.contents block)) =
          Memory.setCells cells 0 (memory.contents block) := by
      intro cells length
      funext offset
      by_cases low : offset < 0
      · rw [Memory.setCells_of_lt _ _ low, Memory.setCells_of_lt _ _ low,
          Memory.setCells_of_lt _ _ low]
      · by_cases high : 8 ≤ offset
        · have after : (0 : Int) + Int.ofNat cells.length ≤ offset := by
            simp only [length, Int.ofNat_eq_natCast]
            omega
          rw [Memory.setCells_of_ge _ _ after, Memory.setCells_of_ge _ _ after,
            kept offset (by omega)]
        · obtain ⟨index, rfl⟩ : ∃ index : Nat, offset = (index : Int) := ⟨offset.toNat, by omega⟩
          have inside : index < cells.length := by omega
          have written := fun contents => Memory.setCells_inside cells contents 0 index inside
          simp only [Int.zero_add] at written
          rw [written, written]
    have write : ∀ cells : List Memory.MemValue, cells.length = 8 →
        Memory.State.storeBytes
            { memory with
              contents := Memory.updateBlock memory.contents block
                (Memory.setCells (Memory.encode .int32 value) 0 (memory.contents block)) }
            block 0 cells =
          memory.storeBytes block 0 cells := by
      intro cells length
      unfold Memory.State.storeBytes
      have contents : Memory.updateBlock
            (Memory.updateBlock memory.contents block
              (Memory.setCells (Memory.encode .int32 value) 0 (memory.contents block))) block
            (Memory.setCells cells 0
              (Memory.updateBlock memory.contents block
                (Memory.setCells (Memory.encode .int32 value) 0 (memory.contents block)) block)) =
          Memory.updateBlock memory.contents block
            (Memory.setCells cells 0 (memory.contents block)) := by
        funext query
        by_cases same : query = block
        · subst same
          simp only [Memory.updateBlock, ↓reduceIte]
          exact over cells length
        · simp only [Memory.updateBlock, same, ↓reduceIte]
      rw [contents]
      rfl
    have cells : ∀ address : Nat, ∀ sixth seventh : Memory.MemValue,
        (Memory.injectBytes (Memory.bytesOfNat 6 address) ++ [sixth, seventh]).length = 8 :=
      fun address sixth seventh => by
        simp only [Memory.injectBytes, List.length_append, List.length_map,
          Memory.bytesOfNat_length, List.length_cons, List.length_nil]
    unfold LinkStore
    rw [write _ (cells _ _ _)]
    simp only [Memory.updateBlock, ↓reduceIte, kept 6 (by decide), kept 7 (by decide)]
  · cases count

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

/-- A field of the header word at byte 4 reads as an integer exactly when the word loads as an
integer whose bits at the position of the field are that integer. -/
theorem header_iff {memory : Memory.State} {block : Block} {position width : Int}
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

/-- Cells that project to bytes start with a concrete byte, and the rest projects too. -/
theorem projectBytes_cons_eq_some {cell : Memory.MemValue}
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
theorem header_bytes {memory : Memory.State} {block : Block} {carrier : UInt32}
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
theorem tag_bytes {memory : Memory.State} {block : Block} {value : UInt32}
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
theorem headerField_of_high {model real : Memory.State} {block : Block}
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
theorem headerField_of_kept {initial model : Memory.State} {block : Block}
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

/-- `LinkAgree` is symmetric in the two memories. -/
theorem LinkAgree.symm {linked : List Block} {model real : Memory.State}
    (agree : LinkAgree linked model real) : LinkAgree linked real model :=
  ⟨agree.currentPermission.symm, agree.maximumPermission.symm, agree.nextBlock.symm,
    fun block offset notLink => (agree.contents block offset notLink).symm⟩

/-- Two memories that agree off the link bytes have the same `SizedBlock`: the capacity word and the
size word are not link bytes, and neither is the field `m_other`, which only a scalar array reads.
Its load reads the header word, so bytes 4 and 5 must hold bytes in the second memory (`bytes`). -/
theorem LinkAgree.sizedBlock {linked : List Block} {first second : Memory.State}
    {block : Block} {kind : SpecialTag} (agree : LinkAgree linked first second)
    (bytes : kind = .scalarArray →
      (∃ a, second.contents block 4 = .byte a) ∧ ∃ b, second.contents block 5 = .byte b)
    (sized : SizedBlock kind first block) : SizedBlock kind second block :=
  sized.of_eq
    (fun scalar _ read => headerField_of_high agree.currentPermission.symm
      (agree.contents block 6 (fun ⟨_, _, below⟩ => by omega)).symm
      (agree.contents block 7 (fun ⟨_, _, below⟩ => by omega)).symm
      (bytes scalar).1 (bytes scalar).2 (.inl rfl) read)
    (fun _ => (agree.load fun _ _ ⟨_, _, below⟩ => by omega).symm)
    (fun _ => (agree.load fun _ _ ⟨_, _, below⟩ => by omega).symm)
    (agree.load fun i below ⟨_, low, _⟩ => by
      simp only [Memory.chunkSize] at below; omega).symm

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

/-- A 4-byte store at offset 0 keeps the header bytes 4 to 7 of every block. -/
theorem kept_store {initial model model' : Memory.State} {block : Block} {value : Value}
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

/-- A free keeps the contents, so the header bytes 4 to 7, of every block. -/
theorem kept_free {initial model model' : Memory.State} {block : Block} {low high : Int}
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
  /- A push of `target` writes only link bytes. -/
  have push : ∀ {target : Block} {later : Memory.State},
      LinkStore encoding real target todo.head? later →
        LinkInvariant initial (target :: linked) (block :: target :: todo) model later := by
    intro target later stored
    refine ⟨invariant.agree.link stored, fun b member => ?_, invariant.kept⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rcases invariant.queued b member with active | freed
      · rcases List.mem_cons.mp active with rfl | queued
        · exact .inl (List.mem_cons_self ..)
        · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ queued))
      · exact .inr (freed.link stored)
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
      exact ⟨model, _ :: linked, .last count', push stored⟩
  | neverFreed count notAbove notOne frozen =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      exact ⟨model, linked, .neverFreed count' notAbove notOne frozen, invariant⟩
  | threaded count notAbove notOne live notLast stored =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      obtain ⟨model', stored', agree'⟩ := invariant.agree.store stored
      exact ⟨model', linked, .threaded count' notAbove notOne live notLast stored',
        ⟨agree', fun b member => (invariant.queued b member).imp id (·.store stored),
          kept_store invariant.kept stored'⟩⟩
  | threadedLast count stored linkStored =>
      obtain ⟨_, count'⟩ := invariant.countAt (inactive rfl) count
      exact ⟨model, _ :: linked, .threadedLast count',
        push ((LinkStore.after_count stored).mp linkStored)⟩

/-- Memories that differ only in link bytes have the same 8-byte words after a header. -/
theorem LinkAgree.loadWord {linked : List Block} {model real : Memory.State}
    (agree : LinkAgree linked model real) (block : Block) (index : Nat) :
    model.load .int64 block (Int.ofNat (8 + 8 * index)) =
      real.load .int64 block (Int.ofNat (8 + 8 * index)) :=
  agree.load (fun i below ⟨_, low, high⟩ => by
    simp only [Memory.chunkSize] at below
    simp only [Int.ofNat_eq_natCast] at high
    omega)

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
      have read' := (invariant.agree.loadWord block index).trans read
      obtain ⟨middle, middleLinked, drop', middleInvariant⟩ :=
        LinkedFieldDrop.simulate invariant fresh drop
      obtain ⟨later, laterLinked, rest', laterInvariant⟩ :=
        LinkedFieldDrops.simulate middleInvariant rest
      exact ⟨later, laterLinked, .next read' fresh drop' rest', laterInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, the linked drops of the words `words`
of `block` that are not null are simulated by `NullableDrops` in `model`, after which the invariant
holds with active blocks `block :: todo'`. -/
theorem LinkedNullableDrops.simulate {encoding : LinkEncoding} {initial : Memory.State}
    {block : Block} :
    ∀ {words : List Nat} {model real real' : Memory.State} {linked todo todo' : List Block},
      LinkInvariant initial linked (block :: todo) model real →
      LinkedNullableDrops encoding block words real todo real' todo' →
      ∃ model' linked', NullableDrops block words model todo model' todo' ∧
        LinkInvariant initial linked' (block :: todo') model' real'
  | _, model, _, _, linked, _, _, invariant, .done => ⟨model, linked, .done, invariant⟩
  | _, _, _, _, _, _, _, invariant, .null read rest =>
      let ⟨later, laterLinked, rest', laterInvariant⟩ := LinkedNullableDrops.simulate invariant rest
      ⟨later, laterLinked, .null ((invariant.agree.loadWord block _).trans read) rest',
        laterInvariant⟩
  | _, _, _, _, _, _, _, invariant, .drop first rest =>
      let ⟨_, _, first', middleInvariant⟩ := LinkedFieldDrops.simulate invariant first
      let ⟨later, laterLinked, rest', laterInvariant⟩ :=
        LinkedNullableDrops.simulate middleInvariant rest
      ⟨later, laterLinked, .drop first' rest', laterInvariant⟩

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

/-- Under `LinkInvariant`, `model` holds bytes at bytes 4 and 5 of a block that held bytes there in
`initial`. -/
private theorem LinkInvariant.modelBytes {initial model real : Memory.State}
    {linked active : List Block} {block : Block}
    (invariant : LinkInvariant initial linked active model real)
    (headerBytes :
      (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b) :
    (∃ a, model.contents block 4 = .byte a) ∧ ∃ b, model.contents block 5 = .byte b := by
  rwa [invariant.kept block 4 (by decide) (by decide),
    invariant.kept block 5 (by decide) (by decide)]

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
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) :=
  headerField_of_high invariant.agree.currentPermission
    (invariant.agree.contents block 6 (fun ⟨_, _, below⟩ => by omega))
    (invariant.agree.contents block 7 (fun ⟨_, _, below⟩ => by omega))
    (invariant.modelBytes headerBytes).1 (invariant.modelBytes headerBytes).2 (.inr rfl) tagRead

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
      (SizedBlock .array dropped block → SizedBlock .array droppedModel block) ∧
      droppedModel.mallocFree block = some model' ∧
        LinkInvariant initial linked' todo' model' real' := by
  obtain ⟨droppedModel, droppedLinked, drops', droppedInvariant⟩ :=
    LinkedFieldDrops.simulate invariant drops
  obtain ⟨finalModel, freed', finalInvariant⟩ := droppedInvariant.freeHead sizeWord header freed
  exact ⟨droppedModel, finalModel, droppedLinked, drops',
    droppedInvariant.agree.symm.sizedBlock nofun, freed', finalInvariant⟩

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
  obtain ⟨byte4, byte5⟩ := invariant.modelBytes headerBytes
  have high : ∀ offset, 6 ≤ offset → model.contents block offset = real.contents block offset :=
    fun offset above => invariant.agree.contents block offset (fun ⟨_, _, below⟩ => by omega)
  have tagRead' := headerField_of_high invariant.agree.currentPermission
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inr rfl) tagRead
  have otherRead' := headerField_of_high invariant.agree.currentPermission
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inl rfl) otherRead
  obtain ⟨_, finalModel, linked', drops', -, freed', finalInvariant⟩ :=
    invariant.dropsFree drops sizeWord header freed
  exact ⟨finalModel, linked', .intro tagRead' tagFit otherRead' otherFit drops' freed',
    finalInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the block `block`
of the special kind `kind` is simulated in `model` by the read of the same tag, the same size of the
block (`SizedBlock`) and CompCert's `free` of the block, after which the invariant holds with active
blocks `todo`. -/
theorem LinkedSpecialRelease.simulate {kind : SpecialTag} {initial model real real' : Memory.State}
    {linked todo : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedSpecialRelease kind initial real block real') :
    ∃ model', Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat (SpecialTag.encode kind))) ∧
      SizedBlock kind model block ∧ model.mallocFree block = some model' ∧
        LinkInvariant initial linked todo model' real' := by
  cases release with
  | intro tagRead headerBytes sized sizeWord header freed =>
  obtain ⟨finalModel, freed', finalInvariant⟩ := invariant.freeHead sizeWord header freed
  exact ⟨finalModel, invariant.tagRead headerBytes tagRead,
    invariant.agree.symm.sizedBlock (fun _ => invariant.modelBytes headerBytes) sized, freed',
    finalInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the big number
`block` is simulated by an `MpzRelease` in `model`, after which the invariant holds with active
blocks `todo`. -/
theorem LinkedMpzRelease.simulate {initial model real real' : Memory.State}
    {linked todo : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedMpzRelease initial real block real') :
    ∃ model', MpzRelease model block model' ∧ LinkInvariant initial linked todo model' real' :=
  let ⟨model', tagRead, _, freed, invariant'⟩ := LinkedSpecialRelease.simulate invariant release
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
  obtain ⟨_, finalModel, linked', drops', -, freed', finalInvariant⟩ :=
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
  | intro tagRead sizeRead headerBytes drops sized sizeWord header freed =>
  have sizeRead' := (invariant.agree.load (chunk := .int64) (block := block)
    (offset := 8) (fun i below ⟨_, low, high⟩ => by omega)).trans sizeRead
  obtain ⟨_, finalModel, linked', drops', sizedModel, freed', finalInvariant⟩ :=
    invariant.dropsFree drops sizeWord header freed
  exact ⟨finalModel, linked', .intro (invariant.tagRead headerBytes tagRead) sizeRead' drops'
    (sizedModel sized) freed', finalInvariant⟩

/-- Under `LinkInvariant` with active blocks `block :: todo`, a linked release of the thunk or
reference `block` is simulated by a `CellRelease` in `model`, after which the invariant holds with
active blocks `todo'`. -/
theorem LinkedCellRelease.simulate {encoding : LinkEncoding}
    {initial model real real' : Memory.State} {linked todo todo' : List Block} {block : Block}
    (invariant : LinkInvariant initial linked (block :: todo) model real)
    (release : LinkedCellRelease encoding initial real block todo real' todo') :
    ∃ model' linked', CellRelease model block todo model' todo' ∧
      LinkInvariant initial linked' todo' model' real' := by
  cases release with
  | intro cell tagRead headerBytes drops sizeWord header freed =>
  obtain ⟨_, linked', drops', droppedInvariant⟩ := LinkedNullableDrops.simulate invariant drops
  obtain ⟨finalModel, freed', finalInvariant⟩ := droppedInvariant.freeHead sizeWord header freed
  exact ⟨finalModel, linked', .intro cell (invariant.tagRead headerBytes tagRead) drops' freed',
    finalInvariant⟩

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
      obtain ⟨middle, tagRead, sized, freed, middleInvariant⟩ :=
        LinkedSpecialRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .scalar (.intro scalarKind tagRead sized freed) rest',
        finalInvariant⟩
  | _, _, _, .array release _ rest, _, _, invariant => by
      obtain ⟨middle, middleLinked, release', middleInvariant⟩ :=
        LinkedArrayRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .array release' rest', finalInvariant⟩
  | _, _, _, .cell release _ rest, _, _, invariant => by
      obtain ⟨middle, middleLinked, release', middleInvariant⟩ :=
        LinkedCellRelease.simulate invariant release
      obtain ⟨final, finalLinked, rest', finalInvariant⟩ :=
        LinkedCascade.simulate rest middleInvariant
      exact ⟨final, finalLinked, .cell release' rest', finalInvariant⟩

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

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
