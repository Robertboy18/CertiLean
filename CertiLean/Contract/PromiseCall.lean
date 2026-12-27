/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CanonicalAnswer
public import CertiLean.Contract.Share
public import CertiLean.Source.Claim.PromiseCall

/-!
# Resolving a promise, and its task, on LP64

The contracts of `lean_io_promise_resolve` and `lean_io_promise_result_opt` (Lean 4.37.0
object.cpp:1354-1372, with `resolve` at 1016 and `resolve_core` at 948).

The task manager keeps its data of a task outside the memory of the model: its queues, its locks, and what the
word `m_imp` of a task points to. So a contract says what a call does to the memory when the task manager is in some
state that fits. `Resolve` is the call that finds no waiting task made with `sync := true`. One that finds such a
task runs the closure of that task before it returns, and no contract here describes it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.PromiseCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Model (PromiseOp)

/-- The block `p` is a promise, and its word `m_result` points to the task at `t` (`lean_promise_object`,
lean.h:344-347). -/
structure PromiseBlock (m : Memory.State) (p t : Block) : Prop where
  header : SpecialHeader .promise m p
  result : m.load .int64 p 8 = some (.pointer t Offset.zero)

/-- The stores of `resolve_core` into the task at `t` (object.cpp:950-951): the value into `m_value`, and null
into `m_imp`. A thunk has its value and its closure at the same bytes, and the thread that evaluates it does the
same stores (`lean_thunk_get_core`, object.cpp:548-571). -/
def Stores (t : Block) (v : Value) (m out : Memory.State) : Prop :=
  ∃ stored, m.store .int64 t 8 v = some stored ∧ stored.store .int64 t 16 (.long 0) = some out

/-- **The call that gives the task its value.** `made` is the memory with the new object `some v`, at the next
block of `m`. The task has no value (object.cpp:1017-1027), and it still has its data of the task manager, which
`resolve_core` reads (object.cpp:951-952). The object and all that it reaches get thread-shared counts (`mark_mt`,
object.cpp:949), and it becomes the value. -/
def First (t : Block) (m made out : Memory.State) : Prop :=
  m.load .int64 t 8 = some (.long 0) ∧ (∃ data, m.load .int64 t 16 = some data ∧ data ≠ .long 0) ∧
    ∃ shared, MarkRun [.pointer m.nextBlock Offset.zero] made shared ∧
      Stores t (.pointer m.nextBlock Offset.zero) shared out

/-- **The call at a task that has its value**: it releases the new object `some v` (object.cpp:1017-1020). -/
def Later (t : Block) (m made out : Memory.State) : Prop :=
  (∃ w, m.load .int64 t 8 = some w ∧ w ≠ .long 0) ∧
    DecrementWord made (.pointer m.nextBlock Offset.zero) out

/-- Lean 4.37.0 object.cpp:1354-1366: `lean_io_promise_resolve` takes over the value and borrows the promise. It
allocates `some v` and returns `box(0)`. -/
def Resolve (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ v p t, args = [v, .pointer p Offset.zero] ∧ r = .long (taggedWord 0) ∧ PromiseBlock m p t ∧
    SpecialHeader .task m t ∧
      (First t m (answerRecord 1 [v] [] m) out ∨ Later t m (answerRecord 1 [v] [] m) out)

/-- Lean 4.37.0 object.cpp:1368-1372: `lean_io_promise_result_opt` borrows the promise and returns its task with
one more reference. -/
def Result (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p t, args = [.pointer p Offset.zero] ∧ r = .pointer t Offset.zero ∧ PromiseBlock m p t ∧
    IncrementWord m r out

/-- Both functions take objects and return one. -/
def entry (op : PromiseOp) : Entry where
  spec := ⟨op.symbol, match op with
    | .resolve => [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context]
    | .result => [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := match op with
    | .resolve => Resolve
    | .result => Result

namespace Stores

variable {t : Block} {v : Value} {m out : Memory.State}

/-- The stores have a memory when both words can be written. -/
theorem exists_of_writable (v : Value) (value : m.validAccess .int64 t 8 .writable = true)
    (data : m.validAccess .int64 t 16 .writable = true) : ∃ out, Stores t v m out := by
  obtain ⟨stored, first⟩ := m.store_exists_of_validAccess .int64 t 8 v value
  obtain ⟨out, second⟩ := stored.store_exists_of_validAccess .int64 t 16 (.long 0)
    (by rw [Memory.State.validAccess_store first]; exact data)
  exact ⟨out, stored, first, second⟩

/-- The words before the value keep their contents: the count, the header and the size word. -/
theorem load (stores : Stores t v m out) (chunk : Clight.MemoryChunk) {offset : Int}
    (before : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8) :
    out.load chunk t offset = m.load chunk t offset := by
  obtain ⟨_, first, second⟩ := stores
  exact (Memory.State.load_store_other_same_block second (.inr (by omega))).trans
    (Memory.State.load_store_other_same_block first (.inr before))

/-- The task has the value. -/
theorem value (stores : Stores t v m out) (word : IsWord v) : out.load .int64 t 8 = some v := by
  obtain ⟨_, first, second⟩ := stores
  rw [Memory.State.load_store_other_same_block second (.inr (by decide)),
    Memory.State.load_store_same first, word.decode]

/-- The second word is null. -/
theorem cleared (stores : Stores t v m out) : out.load .int64 t 16 = some (.long 0) := by
  obtain ⟨_, -, second⟩ := stores
  rw [Memory.State.load_store_same second, IsWord.decode (.inl ⟨_, rfl⟩)]

/-- The permissions of the block stay. -/
theorem access (stores : Stores t v m out) (chunk : Clight.MemoryChunk) (offset : Int) :
    out.validAccess chunk t offset .writable = m.validAccess chunk t offset .writable := by
  obtain ⟨_, first, second⟩ := stores
  exact (Memory.State.validAccess_store second _ _ _ _).trans
    (Memory.State.validAccess_store first _ _ _ _)

/-- The block of a task or a thunk keeps its header. -/
theorem header {kind : CertiLean.Runtime.SpecialTag} (stores : Stores t v m out) (held : SpecialHeader kind m t)
    (special : kind = .task ∨ kind = .thunk := by first | exact .inl rfl | exact .inr rfl) :
    SpecialHeader kind out t := by
  have tag : Memory.dereferenceLocation ProjectionHeaderClight.signedIntType out t
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType m t
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) := by
    simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk]
    rw [stores.load _ (by decide)]
  have size := stores.load .int64 (offset := -8) (by decide)
  have permission (high : Int) : out.rangePermission .current t (-8) high .freeable =
      m.rangePermission .current t (-8) high .freeable := by
    obtain ⟨_, first, second⟩ := stores
    exact (Memory.State.rangePermission_store second .current t (-8) high .freeable).trans
      (Memory.State.rangePermission_store first .current t (-8) high .freeable)
  rcases special with rfl | rfl <;> exact (SpecialHeader.iff_of_eq tag size permission).mpr held

end Stores

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.PromiseCall
