/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.StoreLoad
public import CertiLean.CompCert.V318.Semantics.DeterministicExternal
public import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# The reference-count calls are functional

The calls of `RefCountRuntimeLayer.Call` (`lean_inc`, `lean_inc_ref`, `lean_inc_n`,
`lean_inc_ref_n`, `lean_dec_ref_cold` and `lean_del_object`, the payloads of `Payload`, and
`lean_dec`, `lean_dec_ref` and `lean_dec_ref_known`) determine their trace, result and final memory from their arguments
and memory:

* `IncrementMemory.functional`: the memory effect of `lean_inc_ref_n` on a block is unique; when
  the increment leaves the count unchanged, the store of the count and the unchanged memory agree
  by `Memory.State.store_int32_of_load`;
* `FieldDrop.functional`, `FieldDrops.functional`, `ConstructorRelease.functional`,
  `ClosureRelease.functional`, `ArrayRelease.functional`, `MpzRelease.functional`,
  `ScalarRelease.functional`, `NullableDrops.functional`, `CellRelease.functional`,
  `Cascade.functional`: each step of the deletion loop of `lean_dec_ref_cold` is unique; the header
  field `m_other` and the closure field `m_num_fixed` are read modulo `2 ^ 32` and singled out by
  their bounds `otherFit` and `fixedFit`, the array size is the 64-bit word at byte 8, a null word
  of a thunk or a reference is not a word that `dec` takes, the free is the function
  `Memory.State.mallocFree`, and no block is two of a constructor, a closure, an array, a thunk or
  reference, a big number and a string, scalar array or external object
  (`ConstructorRelease.not_mpz`, `ConstructorRelease.not_closure`, `ClosureRelease.not_mpz`,
  `ConstructorRelease.not_scalar`, `ClosureRelease.not_scalar`, `MpzRelease.not_scalar`,
  `ArrayRelease.not_scalar`, `CellRelease.not_scalar`, and for the arrays, thunks and references the
  tag read of each step: the tags differ);
* `ColdRelease.functional`: the memory effect of `lean_dec_ref_cold` on a block is unique;
* `DecRefRuntimeLayer.Release.functional`: the memory effect of `lean_dec_ref` (and of `lean_dec`
  on an object) on a block is unique;
* `ConstructorFree.functional`: the memory effect of `lean_del_object` (`lean_free_object`) on a
  constructor is unique;
* `KnownDrops.functional`, `KnownEffect.functional`: the memory effect of `lean_dec_ref_known`
  (the field loop on an exclusive constructor, then its free, or `lean_dec_ref`) is unique;
* `Call.functional`: two `Call` transitions on the same external function, arguments and memory
  agree, and `Call.payload`: each is a call of an external function of `Payload`, of `lean_dec`,
  of `lean_dec_ref` or of `lean_dec_ref_known`;
* `externalsFunctional_extend`: in `clightModel program (extend base)`, the external calls of the
  payloads are functional (`ClightSemantics.ExternalsFunctional`) when `base` has no transition
  for them, for example `Runtime.Interface.empty`.

`lean_inc_ref_huge_n` (`lean.h:711`) is not an external of the generated program: `lean_inc_ref_n`
calls it for an amount above `LEAN_RC_INC_MAX` (`lean.h:719-722`), and the `heapIncN` rule covers
that case through `RcModel.incRefN`, which takes `RcModel.incRefHugeN` there. The other external
calls of the generated runtime (`lean_alloc_ctor`, `lean_ctor_set`, `lean_is_scalar`) are functional
by `GeneratedRuntime.externalsFunctional` (`Data/GeneratedRuntime.lean`).

Proof scope: these are facts of the runtime model, not claims about a source function; the last
is the `ExternalsFunctional` premise of total correctness (`totalCorrect_of_externalCallsClosed_values`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-- The external payloads of the reference-count calls: `lean_inc`, `lean_inc_ref`,
`lean_dec_ref_cold` and `lean_del_object` on an object, and `lean_inc_n` and `lean_inc_ref_n` on
an object and an amount (a definition of the runtime model, no compilation claim). `lean_dec` and
`lean_dec_ref` (`Call.taggedDec`, `Call.heapDec`) are not payloads: the premises that exclude the
payloads from a base interface (`externalsFunctional_extend`, `GeneratedRuntime.ExcludesOn`) do
not mention them. -/
def Payload (external : Clight.ExternalFunction) : Prop :=
  external = unaryExternal LP64ClightContext.context "lean_inc" ∨
    external = unaryExternal LP64ClightContext.context "lean_inc_ref" ∨
    external = countedExternal LP64ClightContext.context "lean_inc_n" ∨
    external = countedExternal LP64ClightContext.context "lean_inc_ref_n" ∨
    external = unaryExternal LP64ClightContext.context "lean_dec_ref_cold" ∨
    external = unaryExternal LP64ClightContext.context "lean_del_object"

/-- **The memory effect of an increment is unique.** Two `IncrementMemory` transitions of the
same block by the same amount reach the same memory (a runtime-model fact, no compilation claim). -/
theorem IncrementMemory.functional {memory : Memory.State} {block : Block} {n : USize}
    {finalMemory finalMemory' : Memory.State} (h : IncrementMemory memory block n finalMemory)
    (h' : IncrementMemory memory block n finalMemory') : finalMemory = finalMemory' := by
  obtain ⟨rc, count, effect⟩ := h
  obtain ⟨rc', count', effect'⟩ := h'
  cases DecRef.CountAt.unique count count'
  have hload : memory.load .int32 block 0 = some (.int rc.toUInt32) := count
  have back : ∀ {stored : Memory.State}, RcModel.incRefN rc n = rc →
      memory.store .int32 block 0 (.int (RcModel.incRefN rc n).toUInt32) = some stored →
        stored = memory := by
    intro stored hsame hstore
    rw [hsame] at hstore
    exact Memory.State.store_int32_of_load hload hstore
  rcases effect with hstore | ⟨hsame, rfl⟩ <;> rcases effect' with hstore' | ⟨hsame', rfl⟩
  · exact Option.some.inj (hstore.symm.trans hstore')
  · exact back hsame' hstore
  · exact (back hsame hstore').symm
  · rfl

/-- **`dec` on a field word is unique.** Two `FieldDrop` transitions from the same memory,
worklist and field word reach the same memory and worklist (a runtime-model fact, no claim
level). -/
theorem FieldDrop.functional {memory : Memory.State} {todo : List Block} {field : Value}
    {later later' : Memory.State} {laterTodo laterTodo' : List Block}
    (h : FieldDrop memory todo field later laterTodo)
    (h' : FieldDrop memory todo field later' laterTodo') :
    later = later' ∧ laterTodo = laterTodo' := by
  cases h with
  | scalar => cases h'; exact ⟨rfl, rfl⟩
  | shared count above store =>
    cases h' with
    | shared count' _ store' =>
      cases DecRef.CountAt.unique count count'
      exact ⟨Option.some.inj (store.symm.trans store'), rfl⟩
    | last count' => cases DecRef.CountAt.unique count count'; exact absurd above (by decide)
    | neverFreed count' notAbove =>
      cases DecRef.CountAt.unique count count'; exact absurd (Int32.not_le.mp above) notAbove
    | threaded count' notAbove =>
      cases DecRef.CountAt.unique count count'; exact absurd (Int32.not_le.mp above) notAbove
    | threadedLast count' =>
      cases DecRef.CountAt.unique count count'; exact absurd above (by decide)
  | last count =>
    cases h' with
    | shared count' above' =>
      cases DecRef.CountAt.unique count count'; exact absurd above' (by decide)
    | last => exact ⟨rfl, rfl⟩
    | neverFreed count' _ notOne =>
      cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | threaded count' _ notOne =>
      cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | threadedLast count' => exact absurd (DecRef.CountAt.unique count count') (by decide)
  | neverFreed count notAbove notOne frozen =>
    cases h' with
    | shared count' above' =>
      cases DecRef.CountAt.unique count count'; exact absurd (Int32.not_le.mp above') notAbove
    | last count' => cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | neverFreed => exact ⟨rfl, rfl⟩
    | threaded count' _ _ live =>
      cases DecRef.CountAt.unique count count'; exact absurd frozen (UInt32.not_le.mpr live)
    | threadedLast count' =>
      cases DecRef.CountAt.unique count count'; exact absurd frozen (by decide)
  | threaded count notAbove notOne live notLast store =>
    cases h' with
    | shared count' above' =>
      cases DecRef.CountAt.unique count count'; exact absurd (Int32.not_le.mp above') notAbove
    | last count' => cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | neverFreed count' _ _ frozen =>
      cases DecRef.CountAt.unique count count'; exact absurd frozen (UInt32.not_le.mpr live)
    | threaded count' _ _ _ _ store' =>
      cases DecRef.CountAt.unique count count'
      exact ⟨Option.some.inj (store.symm.trans store'), rfl⟩
    | threadedLast count' => cases DecRef.CountAt.unique count count'; exact absurd rfl notLast
  | threadedLast count =>
    cases h' with
    | shared count' above =>
      cases DecRef.CountAt.unique count count'; exact absurd above (by decide)
    | last count' => exact absurd (DecRef.CountAt.unique count count') (by decide)
    | neverFreed count' _ _ frozen =>
      cases DecRef.CountAt.unique count count'; exact absurd frozen (by decide)
    | threaded count' _ _ _ notLast =>
      cases DecRef.CountAt.unique count count'; exact absurd rfl notLast
    | threadedLast => exact ⟨rfl, rfl⟩

/-- **The field drops of a constructor are unique.** Two `FieldDrops` runs from the same memory
and worklist reach the same memory and worklist (a runtime-model fact, no compilation claim). -/
theorem FieldDrops.functional {block : Block} {index count : Nat}
    {memory later later' : Memory.State} {todo laterTodo laterTodo' : List Block}
    (h : FieldDrops block index count memory todo later laterTodo)
    (h' : FieldDrops block index count memory todo later' laterTodo') :
    later = later' ∧ laterTodo = laterTodo' := by
  induction h generalizing later' laterTodo' with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | next read _ drop _ ih =>
    cases h' with
    | next read' _ drop' rest' =>
      cases Option.some.inj (read.symm.trans read')
      obtain ⟨rfl, rfl⟩ := drop.functional drop'
      exact ih rest'

/-- `UInt32.ofNat` is injective below `UInt32.size`: two numbers below `UInt32.size` with the same
`UInt32.ofNat` are equal (the uniqueness of the header fields read through `UInt32.ofNat`). -/
theorem ofNat_inj_of_lt {a b : Nat} (ha : a < UInt32.size) (hb : b < UInt32.size)
    (h : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have := congrArg UInt32.toNat h
  rwa [UInt32.toNat_ofNat_of_lt' ha, UInt32.toNat_ofNat_of_lt' hb] at this

/-- **`lean_free_object` on a constructor is unique.** The free is the function
`Memory.State.mallocFree`, so two `ConstructorFree` transitions of the same block reach the same
memory (a runtime-model fact, no compilation claim). -/
theorem ConstructorFree.functional {memory : Memory.State} {block : Block}
    {finalMemory finalMemory' : Memory.State} (h : ConstructorFree memory block finalMemory)
    (h' : ConstructorFree memory block finalMemory') : finalMemory = finalMemory' := by
  cases h with
  | intro _ _ freed =>
  cases h' with
  | intro _ _ freed' =>
  exact Option.some.inj (freed.symm.trans freed')

/-- **`lean_del_core` on a constructor is unique.** The field count read from the header is unique
by `otherFit`, the field drops by `FieldDrops.functional` and the free is the function
`Memory.State.mallocFree` (a runtime-model fact, no compilation claim). -/
theorem ConstructorRelease.functional {memory : Memory.State} {block : Block}
    {todo : List Block} {finalMemory finalMemory' : Memory.State}
    {laterTodo laterTodo' : List Block}
    (h : ConstructorRelease memory block todo finalMemory laterTodo)
    (h' : ConstructorRelease memory block todo finalMemory' laterTodo') :
    finalMemory = finalMemory' ∧ laterTodo = laterTodo' := by
  cases h with
  | intro _ _ otherRead otherFit drops freed =>
  cases h' with
  | intro _ _ otherRead' otherFit' drops' freed' =>
  unfold Memory.dereference at otherRead otherRead'
  cases ofNat_inj_of_lt otherFit otherFit'
    (Value.int.inj (Option.some.inj (otherRead.symm.trans otherRead')))
  obtain ⟨rfl, rfl⟩ := drops.functional drops'
  exact ⟨Option.some.inj (freed.symm.trans freed'), rfl⟩

/-- **`lean_del_core` on a big number is unique.** The free is the function
`Memory.State.mallocFree` (a runtime-model fact, no compilation claim). -/
theorem MpzRelease.functional {memory : Memory.State} {block : Block}
    {finalMemory finalMemory' : Memory.State} (h : MpzRelease memory block finalMemory)
    (h' : MpzRelease memory block finalMemory') : finalMemory = finalMemory' := by
  cases h with
  | intro _ freed =>
  cases h' with
  | intro _ freed' =>
  exact Option.some.inj (freed.symm.trans freed')

/-- A block is not both a constructor and a big number: the tag read is at most 243 for one and
250 for the other. -/
theorem ConstructorRelease.not_mpz {memory : Memory.State} {block : Block} {todo : List Block}
    {finalMemory finalMemory' : Memory.State} {laterTodo : List Block}
    (h : ConstructorRelease memory block todo finalMemory laterTodo)
    (h' : MpzRelease memory block finalMemory') : False := by
  cases h with
  | intro tagRead tagFit _ _ _ _ =>
  cases h' with
  | intro tagRead' _ =>
  unfold Memory.dereference at tagRead tagRead'
  have fit : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
  have same := ofNat_inj_of_lt (Nat.lt_of_le_of_lt tagFit (by rw [fit]; decide)) (by decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  simp only [SpecialTag.encode] at same
  omega

/-- **`lean_del_core` on a closure is unique.** The number of fixed arguments read at byte 18 is
unique by `fixedFit`, the drops of the fixed arguments by `FieldDrops.functional` and the free is
the function `Memory.State.mallocFree` (a runtime-model fact, no compilation claim). -/
theorem ClosureRelease.functional {memory : Memory.State} {block : Block}
    {todo : List Block} {finalMemory finalMemory' : Memory.State}
    {laterTodo laterTodo' : List Block}
    (h : ClosureRelease memory block todo finalMemory laterTodo)
    (h' : ClosureRelease memory block todo finalMemory' laterTodo') :
    finalMemory = finalMemory' ∧ laterTodo = laterTodo' := by
  cases h with
  | intro _ fixedRead fixedFit drops freed =>
  cases h' with
  | intro _ fixedRead' fixedFit' drops' freed' =>
  cases ofNat_inj_of_lt fixedFit fixedFit'
    (Value.int.inj (Option.some.inj (fixedRead.symm.trans fixedRead')))
  obtain ⟨rfl, rfl⟩ := drops.functional drops'
  exact ⟨Option.some.inj (freed.symm.trans freed'), rfl⟩

/-- A block is not both a constructor and a closure: the tag read is at most 243 for one and
245 for the other. -/
theorem ConstructorRelease.not_closure {memory : Memory.State} {block : Block}
    {todo : List Block} {finalMemory finalMemory' : Memory.State}
    {laterTodo laterTodo' : List Block}
    (h : ConstructorRelease memory block todo finalMemory laterTodo)
    (h' : ClosureRelease memory block todo finalMemory' laterTodo') : False := by
  cases h with
  | intro tagRead tagFit _ _ _ _ =>
  cases h' with
  | intro tagRead' _ _ _ _ =>
  unfold Memory.dereference at tagRead tagRead'
  have fit : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
  have same := ofNat_inj_of_lt (Nat.lt_of_le_of_lt tagFit (by rw [fit]; decide)) (by decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  simp only [SpecialTag.encode] at same
  omega

/-- A block is not both a closure and a big number: the tag read is 245 for one and 250 for the
other. -/
theorem ClosureRelease.not_mpz {memory : Memory.State} {block : Block} {todo : List Block}
    {finalMemory finalMemory' : Memory.State} {laterTodo : List Block}
    (h : ClosureRelease memory block todo finalMemory laterTodo)
    (h' : MpzRelease memory block finalMemory') : False := by
  cases h with
  | intro tagRead _ _ _ _ =>
  cases h' with
  | intro tagRead' _ =>
  unfold Memory.dereference at tagRead tagRead'
  have same := ofNat_inj_of_lt (by decide) (by decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  simp only [SpecialTag.encode] at same
  omega

/-- **`lean_del_core` on an array is unique.** The size read at byte 8 is unique, the drops of
the elements by `FieldDrops.functional` and the free is the function `Memory.State.mallocFree` (a
runtime-model fact, no compilation claim). -/
theorem ArrayRelease.functional {memory : Memory.State} {block : Block}
    {todo : List Block} {finalMemory finalMemory' : Memory.State}
    {laterTodo laterTodo' : List Block}
    (h : ArrayRelease memory block todo finalMemory laterTodo)
    (h' : ArrayRelease memory block todo finalMemory' laterTodo') :
    finalMemory = finalMemory' ∧ laterTodo = laterTodo' := by
  cases h with
  | intro _ sizeRead drops _ freed =>
  cases h' with
  | intro _ sizeRead' drops' _ freed' =>
  cases Option.some.inj (sizeRead.symm.trans sizeRead')
  obtain ⟨rfl, rfl⟩ := drops.functional drops'
  exact ⟨Option.some.inj (freed.symm.trans freed'), rfl⟩

/-- **The drops of the words that are not null are unique.** Two `NullableDrops` runs from the
same memory, worklist and block over the same words reach the same memory and worklist: `dec` has no
step on a null word (a runtime-model fact, no compilation claim). -/
theorem NullableDrops.functional {block : Block} {words : List Nat}
    {memory later later' : Memory.State} {todo laterTodo laterTodo' : List Block}
    (h : NullableDrops block words memory todo later laterTodo)
    (h' : NullableDrops block words memory todo later' laterTodo') :
    later = later' ∧ laterTodo = laterTodo' := by
  induction h generalizing later' laterTodo' with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | null read _ ih =>
    cases h' with
    | null _ rest' => exact ih rest'
    | drop first' _ => exact (first'.not_null read).elim
  | drop first _ ih =>
    cases h' with
    | null read' _ => exact (first.not_null read').elim
    | drop first' rest' =>
      obtain ⟨rfl, rfl⟩ := first.functional first'
      exact ih rest'

/-- **`lean_del_core` on an object of `ScalarRelease` is unique.** The free is the function
`Memory.State.mallocFree` (a runtime-model fact, no compilation claim). -/
theorem ScalarRelease.functional {memory : Memory.State} {block : Block}
    {finalMemory finalMemory' : Memory.State} (h : ScalarRelease memory block finalMemory)
    (h' : ScalarRelease memory block finalMemory') : finalMemory = finalMemory' := by
  cases h with
  | intro _ _ _ freed =>
  cases h' with
  | intro _ _ _ freed' =>
  exact Option.some.inj (freed.symm.trans freed')

/-- The tag that `lean_del_core` reads on a string, a scalar array or an external object: 249, 248
or 254. -/
theorem ScalarRelease.tag {memory : Memory.State} {block : Block} {finalMemory : Memory.State}
    (h : ScalarRelease memory block finalMemory) :
    ∃ tag, (tag = 248 ∨ tag = 249 ∨ tag = 254) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) := by
  cases h with
  | intro scalarKind tagRead _ _ =>
  rcases scalarKind with rfl | rfl | rfl
  · exact ⟨_, .inr (.inl rfl), tagRead⟩
  · exact ⟨_, .inl rfl, tagRead⟩
  · exact ⟨_, .inr (.inr rfl), tagRead⟩

/-- A block is not both a constructor and an object of `ScalarRelease`: the tag read is at most
243 for one and 248, 249 or 254 for the other. -/
theorem ConstructorRelease.not_scalar {memory : Memory.State} {block : Block} {todo : List Block}
    {finalMemory finalMemory' : Memory.State} {laterTodo : List Block}
    (h : ConstructorRelease memory block todo finalMemory laterTodo)
    (h' : ScalarRelease memory block finalMemory') : False := by
  cases h with
  | intro tagRead tagFit _ _ _ _ =>
  obtain ⟨tag, scalarKind, tagRead'⟩ := h'.tag
  unfold Memory.dereference at tagRead tagRead'
  have fit : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
  have same := ofNat_inj_of_lt (Nat.lt_of_le_of_lt tagFit (by rw [fit]; decide))
    (by rcases scalarKind with rfl | rfl | rfl <;> decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  omega

/-- A block is not both a closure and an object of `ScalarRelease`: the tag read is 245 for one
and 248, 249 or 254 for the other. -/
theorem ClosureRelease.not_scalar {memory : Memory.State} {block : Block} {todo : List Block}
    {finalMemory finalMemory' : Memory.State} {laterTodo : List Block}
    (h : ClosureRelease memory block todo finalMemory laterTodo)
    (h' : ScalarRelease memory block finalMemory') : False := by
  cases h with
  | intro tagRead _ _ _ _ =>
  obtain ⟨tag, scalarKind, tagRead'⟩ := h'.tag
  unfold Memory.dereference at tagRead tagRead'
  have same := ofNat_inj_of_lt (by decide) (by rcases scalarKind with rfl | rfl | rfl <;> decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  simp only [SpecialTag.encode] at same
  omega

/-- A block is not both a big number and an object of `ScalarRelease`: the tag read is 250 for
one and 248, 249 or 254 for the other. -/
theorem MpzRelease.not_scalar {memory : Memory.State} {block : Block}
    {finalMemory finalMemory' : Memory.State}
    (h : MpzRelease memory block finalMemory)
    (h' : ScalarRelease memory block finalMemory') : False := by
  cases h with
  | intro tagRead _ =>
  obtain ⟨tag, scalarKind, tagRead'⟩ := h'.tag
  unfold Memory.dereference at tagRead tagRead'
  have same := ofNat_inj_of_lt (by decide) (by rcases scalarKind with rfl | rfl | rfl <;> decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  simp only [SpecialTag.encode] at same
  omega

/-- A block is not both an array and an object of `ScalarRelease`: the tag read is 246 for one
and 248, 249 or 254 for the other. -/
theorem ArrayRelease.not_scalar {memory : Memory.State} {block : Block} {todo : List Block}
    {finalMemory finalMemory' : Memory.State} {laterTodo : List Block}
    (h : ArrayRelease memory block todo finalMemory laterTodo)
    (h' : ScalarRelease memory block finalMemory') : False := by
  cases h with
  | intro tagRead _ _ _ _ =>
  obtain ⟨tag, scalarKind, tagRead'⟩ := h'.tag
  unfold Memory.dereference at tagRead tagRead'
  have same := ofNat_inj_of_lt (by decide) (by rcases scalarKind with rfl | rfl | rfl <;> decide)
    (Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead')))
  simp only [SpecialTag.encode] at same
  omega

/-- The `m_tag` read of a block is unique below `UInt32.size`. -/
private theorem tag_unique {memory : Memory.State} {block : Block} {a b : Nat}
    (read : Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat a)))
    (read' : Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat b)))
    (ha : a < UInt32.size) (hb : b < UInt32.size) : a = b := by
  unfold Memory.dereference at read read'
  exact ofNat_inj_of_lt ha hb (Value.int.inj (Option.some.inj (read.symm.trans read')))

/-- The `m_tag` of a released constructor is at most 243. -/
private theorem ConstructorRelease.tag {memory : Memory.State} {block : Block}
    {todo laterTodo : List Block} {finalMemory : Memory.State}
    (h : ConstructorRelease memory block todo finalMemory laterTodo) :
    ∃ tag, Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) ∧
      tag ≤ 243 := by
  cases h with
  | intro tagRead tagFit _ _ _ _ => exact ⟨_, tagRead, tagFit⟩

/-- The `m_tag` of a released array is 246. -/
private theorem ArrayRelease.tag {memory : Memory.State} {block : Block}
    {todo laterTodo : List Block} {finalMemory : Memory.State}
    (h : ArrayRelease memory block todo finalMemory laterTodo) :
    ∃ tag, Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) ∧
      tag = 246 := by
  cases h with
  | intro tagRead _ _ _ _ => exact ⟨_, tagRead, rfl⟩

/-- A released thunk or reference has the `m_tag` of its kind, 251 with the words 1 and 0 or 253
with the word 0. -/
private theorem CellRelease.kinds {kind : SpecialTag} {words : List Nat}
    (cell : nullableWords kind = some words) :
    (SpecialTag.encode kind = 251 ∧ words = [1, 0]) ∨
      (SpecialTag.encode kind = 253 ∧ words = [0]) := by
  cases kind <;> cases cell
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- The `m_tag` of a released thunk or reference is 251 or 253. -/
private theorem CellRelease.tag {memory : Memory.State} {block : Block}
    {todo laterTodo : List Block} {finalMemory : Memory.State}
    (h : CellRelease memory block todo finalMemory laterTodo) :
    ∃ tag, Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) ∧
      (tag = 251 ∨ tag = 253) := by
  cases h with
  | intro cell tagRead _ _ => exact ⟨_, tagRead, (CellRelease.kinds cell).imp And.left And.left⟩

/-- A block is not both a thunk or reference and an object of `ScalarRelease`: the tag read is
251 or 253 for one and 248, 249 or 254 for the other. -/
theorem CellRelease.not_scalar {memory : Memory.State} {block : Block} {todo : List Block}
    {finalMemory finalMemory' : Memory.State} {laterTodo : List Block}
    (h : CellRelease memory block todo finalMemory laterTodo)
    (h' : ScalarRelease memory block finalMemory') : False := by
  obtain ⟨tag, read, tagClass⟩ := h.tag
  obtain ⟨tag', tagClass', read'⟩ := h'.tag
  have same := tag_unique read read'
    (by rw [show UInt32.size = 4294967296 from rfl]; omega)
    (by rw [show UInt32.size = 4294967296 from rfl]; omega)
  omega

/-- **`lean_del_core` on a thunk or a reference is unique.** The tag read fixes the kind and so the
words, their drops are unique by `NullableDrops.functional` and the free is the function
`Memory.State.mallocFree` (a runtime-model fact, no compilation claim). -/
theorem CellRelease.functional {memory : Memory.State} {block : Block}
    {todo : List Block} {finalMemory finalMemory' : Memory.State}
    {laterTodo laterTodo' : List Block}
    (h : CellRelease memory block todo finalMemory laterTodo)
    (h' : CellRelease memory block todo finalMemory' laterTodo') :
    finalMemory = finalMemory' ∧ laterTodo = laterTodo' := by
  cases h with
  | @intro kind words _ _ _ cell tagRead drops freed =>
  cases h' with
  | @intro kind' words' _ _ _ cell' tagRead' drops' freed' =>
  have small : ∀ kind : SpecialTag, SpecialTag.encode kind < UInt32.size := by
    rintro (_ | _) <;> decide
  have same := tag_unique tagRead tagRead' (small _) (small _)
  obtain rfl : words = words' := by
    rcases CellRelease.kinds cell with ⟨tag, rfl⟩ | ⟨tag, rfl⟩ <;>
      rcases CellRelease.kinds cell' with ⟨tag', rfl⟩ | ⟨tag', rfl⟩ <;>
      first | rfl | exact absurd (tag.symm.trans (same.trans tag')) (by decide)
  obtain ⟨rfl, rfl⟩ := drops.functional drops'
  exact ⟨Option.some.inj (freed.symm.trans freed'), rfl⟩

/-- The `m_tag` of a released closure is 245. -/
private theorem ClosureRelease.tag {memory : Memory.State} {block : Block}
    {todo laterTodo : List Block} {finalMemory : Memory.State}
    (h : ClosureRelease memory block todo finalMemory laterTodo) :
    ∃ tag, Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) ∧
      tag = 245 := by
  cases h with
  | intro tagRead _ _ _ _ => exact ⟨_, tagRead, rfl⟩

/-- The `m_tag` of a released big number is 250. -/
private theorem MpzRelease.tag {memory : Memory.State} {block : Block}
    {finalMemory : Memory.State} (h : MpzRelease memory block finalMemory) :
    ∃ tag, Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) ∧
      tag = 250 := by
  cases h with
  | intro tagRead _ => exact ⟨_, tagRead, rfl⟩

/-- Closes a goal from two steps of the deletion loop on one block whose tag classes differ. -/
local macro "distinct_tags" first:term:max second:term:max : tactic =>
  `(tactic| (obtain ⟨tag, read, tagClass⟩ := ($first).tag
             obtain ⟨tag', read', tagClass'⟩ := ($second).tag
             have same := tag_unique read read'
               (by rw [show UInt32.size = 4294967296 from rfl]; omega)
               (by rw [show UInt32.size = 4294967296 from rfl]; omega)
             exfalso
             omega))

/-- **The deletion loop is unique.** Two `Cascade` runs from the same memory and worklist reach
the same memory (a runtime-model fact, no compilation claim). -/
theorem Cascade.functional {memory finalMemory finalMemory' : Memory.State} {todo : List Block}
    (h : Cascade memory todo finalMemory) (h' : Cascade memory todo finalMemory') :
    finalMemory = finalMemory' := by
  induction h generalizing finalMemory' with
  | done => cases h'; rfl
  | next release _ ih =>
    cases h' with
    | next release' rest' =>
      obtain ⟨rfl, rfl⟩ := release.functional release'
      exact ih rest'
    | mpz release' _ => exact (release.not_mpz release').elim
    | closure release' _ => exact (release.not_closure release').elim
    | scalar release' _ => exact (release.not_scalar release').elim
    | array release' _ => distinct_tags release release'
    | cell release' _ => distinct_tags release release'
  | mpz release _ ih =>
    cases h' with
    | next release' _ => exact (release'.not_mpz release).elim
    | mpz release' rest' =>
      cases release.functional release'
      exact ih rest'
    | closure release' _ => exact (release'.not_mpz release).elim
    | scalar release' _ => exact (release.not_scalar release').elim
    | array release' _ => distinct_tags release release'
    | cell release' _ => distinct_tags release release'
  | closure release _ ih =>
    cases h' with
    | next release' _ => exact (release'.not_closure release).elim
    | mpz release' _ => exact (release.not_mpz release').elim
    | closure release' rest' =>
      obtain ⟨rfl, rfl⟩ := release.functional release'
      exact ih rest'
    | scalar release' _ => exact (release.not_scalar release').elim
    | array release' _ => distinct_tags release release'
    | cell release' _ => distinct_tags release release'
  | scalar release _ ih =>
    cases h' with
    | next release' _ => exact (release'.not_scalar release).elim
    | mpz release' _ => exact (release'.not_scalar release).elim
    | closure release' _ => exact (release'.not_scalar release).elim
    | scalar release' rest' =>
      cases release.functional release'
      exact ih rest'
    | array release' _ => exact (release'.not_scalar release).elim
    | cell release' _ => exact (release'.not_scalar release).elim
  | array release _ ih =>
    cases h' with
    | next release' _ => distinct_tags release release'
    | mpz release' _ => distinct_tags release release'
    | closure release' _ => distinct_tags release release'
    | scalar release' _ => exact (release.not_scalar release').elim
    | array release' rest' =>
      obtain ⟨rfl, rfl⟩ := release.functional release'
      exact ih rest'
    | cell release' _ => distinct_tags release release'
  | cell release _ ih =>
    cases h' with
    | next release' _ => distinct_tags release release'
    | mpz release' _ => distinct_tags release release'
    | closure release' _ => distinct_tags release release'
    | scalar release' _ => exact (release.not_scalar release').elim
    | array release' _ => distinct_tags release release'
    | cell release' rest' =>
      obtain ⟨rfl, rfl⟩ := release.functional release'
      exact ih rest'

/-- **The memory effect of `lean_dec_ref_cold` is unique.** Two `ColdRelease` transitions of the
same block from the same memory reach the same memory (a runtime-model fact, no compilation claim). -/
theorem ColdRelease.functional {memory finalMemory finalMemory' : Memory.State} {block : Block}
    (h : ColdRelease memory block finalMemory) (h' : ColdRelease memory block finalMemory') :
    finalMemory = finalMemory' := by
  cases h with
  | retained count cold =>
    cases h' with
    | retained => rfl
    | counted count' cold' changed =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
      exact absurd rfl changed
    | released count' cold' =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
  | counted count cold changed store =>
    cases h' with
    | retained count' cold' =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
      exact absurd rfl changed
    | counted count' cold' _ store' =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
      exact Option.some.inj (store.symm.trans store')
    | released count' cold' =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
  | released count cold cascade =>
    cases h' with
    | retained count' cold' =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
    | counted count' cold' =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at cold'
      cases cold'
    | released _ _ cascade' => exact cascade.functional cascade'

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-- **The memory effect of `lean_dec_ref` is unique.** Two `Release` transitions of the same block
from the same memory reach the same memory: the count read at byte 0 selects the case (a
runtime-model fact, no compilation claim). -/
theorem Release.functional {memory finalMemory finalMemory' : Memory.State} {block : Block}
    (h : Release memory block finalMemory) (h' : Release memory block finalMemory') :
    finalMemory = finalMemory' := by
  cases h with
  | decrement count above store =>
    cases h' with
    | decrement count' _ store' =>
      cases DecRef.CountAt.unique count count'
      exact Option.some.inj (store.symm.trans store')
    | cold count' notAbove _ _ =>
      cases DecRef.CountAt.unique count count'
      exact absurd (Int32.not_le.mp above) notAbove
    | persistent count' =>
      cases DecRef.CountAt.unique count count'
      exact absurd above (by decide)
  | cold count notAbove nonzero release =>
    cases h' with
    | decrement count' above _ =>
      cases DecRef.CountAt.unique count count'
      exact absurd (Int32.not_le.mp above) notAbove
    | cold _ _ _ release' => exact release.functional release'
    | persistent count' =>
      cases DecRef.CountAt.unique count count'
      exact absurd rfl nonzero
  | persistent count =>
    cases h' with
    | decrement count' above _ =>
      cases DecRef.CountAt.unique count count'
      exact absurd above (by decide)
    | cold count' _ nonzero _ =>
      cases DecRef.CountAt.unique count count'
      exact absurd rfl nonzero
    | persistent _ => rfl

end CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/-- **The field loop of `lean_dec_ref_known` is unique.** -/
theorem KnownDrops.functional {block : Block} {index count : Nat}
    {memory finalMemory finalMemory' : Memory.State}
    (h : KnownDrops block index count memory finalMemory)
    (h' : KnownDrops block index count memory finalMemory') : finalMemory = finalMemory' := by
  induction h generalizing finalMemory' with
  | done => cases h'; rfl
  | scalar read _ _ ih =>
    cases h' with
    | scalar _ _ rest' => exact ih rest'
    | heap read' _ _ => cases read.symm.trans read'
  | heap read release _ ih =>
    cases h' with
    | scalar read' _ _ => cases read.symm.trans read'
    | heap read' release' rest' =>
      cases Value.pointer.inj (Option.some.inj (read.symm.trans read')) |>.1
      cases release.functional release'
      exact ih rest'

/-- The memory effect of `lean_dec_ref_known(o, n)` on the object at `block`, the two branches of
`lean.h:876-886` of Lean 4.37: `lean_dec_ref` when the count is not 1, else the field loop
(`KnownDrops`) and `lean_free_object` (`ConstructorFree`). -/
def KnownEffect (memory : Memory.State) (block : Block) (objects : UInt32)
    (finalMemory : Memory.State) : Prop :=
  (∃ rc : Int32, DecRef.CountAt memory block Offset.zero rc ∧ rc ≠ 1 ∧
      DecRefRuntimeLayer.Release memory block finalMemory) ∨
    ∃ dropped, DecRef.CountAt memory block Offset.zero 1 ∧
      KnownDrops block 0 objects.toNat memory dropped ∧ ConstructorFree dropped block finalMemory

/-- **The memory effect of `lean_dec_ref_known` is unique.** -/
theorem KnownEffect.functional {memory finalMemory finalMemory' : Memory.State} {block : Block}
    {objects : UInt32} (h : KnownEffect memory block objects finalMemory)
    (h' : KnownEffect memory block objects finalMemory') : finalMemory = finalMemory' := by
  rcases h with ⟨rc, count, notOne, release⟩ | ⟨dropped, count, drops, free⟩ <;>
    rcases h' with ⟨rc', count', notOne', release'⟩ | ⟨dropped', count', drops', free'⟩
  · exact release.functional release'
  · cases DecRef.CountAt.unique count count'
    exact absurd rfl notOne
  · cases DecRef.CountAt.unique count count'
    exact absurd rfl notOne'
  · cases drops.functional drops'
    exact free.functional free'

/-- The effect of a reference-count call: the result is `undefined`, the trace is empty, and the
memory is unchanged for a tagged scalar argument (an odd word), changed by `IncrementMemory` for
an object at offset 0 by 1 for `lean_inc` and `lean_inc_ref` and by the amount for `lean_inc_n`
and `lean_inc_ref_n`, changed by `ColdRelease` for an object at offset 0 for
`lean_dec_ref_cold`, changed by `ConstructorFree` for an object at offset 0 for
`lean_del_object`, changed by `DecRefRuntimeLayer.Release` for an object at offset 0 for
`lean_dec` and `lean_dec_ref`, and changed by `KnownEffect` for an object at offset 0 and a
32-bit count of object fields for `lean_dec_ref_known`. -/
private theorem Call.effect {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : base.Trace} {result : Value} {finalMemory : Memory.State}
    (h : Call base external arguments memory trace result finalMemory) :
    trace = base.emptyTrace ∧ result = .undefined ∧
      ((∃ word : UInt64, arguments = [.long word] ∧ finalMemory = memory) ∨
        (∃ word amount : UInt64, arguments = [.long word, .long amount] ∧
          finalMemory = memory) ∨
        (∃ block, arguments = [.pointer block Offset.zero] ∧
          (external = unaryExternal LP64ClightContext.context "lean_inc" ∨
            external = unaryExternal LP64ClightContext.context "lean_inc_ref") ∧
          IncrementMemory memory block 1 finalMemory) ∨
        (∃ block, ∃ amount : UInt64, arguments = [.pointer block Offset.zero, .long amount] ∧
          IncrementMemory memory block amount.toUSize finalMemory) ∨
        (∃ block, arguments = [.pointer block Offset.zero] ∧
          external = unaryExternal LP64ClightContext.context "lean_dec_ref_cold" ∧
          ColdRelease memory block finalMemory) ∨
        (∃ block, arguments = [.pointer block Offset.zero] ∧
          external = unaryExternal LP64ClightContext.context "lean_del_object" ∧
          ConstructorFree memory block finalMemory) ∨
        (∃ block, arguments = [.pointer block Offset.zero] ∧
          (external = unaryExternal LP64ClightContext.context "lean_dec" ∨
            external = unaryExternal LP64ClightContext.context "lean_dec_ref") ∧
          DecRefRuntimeLayer.Release memory block finalMemory) ∨
        (∃ block, ∃ objects : UInt32, arguments = [.pointer block Offset.zero, .int objects] ∧
          external = knownExternal LP64ClightContext.context ∧
          KnownEffect memory block objects finalMemory)) := by
  cases h with
  | taggedInc => exact ⟨rfl, rfl, .inl ⟨_, rfl, rfl⟩⟩
  | taggedIncN => exact ⟨rfl, rfl, .inr (.inl ⟨_, _, rfl, rfl⟩)⟩
  | heapInc external_eq increment =>
    exact ⟨rfl, rfl, .inr (.inr (.inl ⟨_, rfl, external_eq, increment⟩))⟩
  | heapIncN _ increment => exact ⟨rfl, rfl, .inr (.inr (.inr (.inl ⟨_, _, rfl, increment⟩)))⟩
  | decRefCold release =>
    exact ⟨rfl, rfl, .inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl, release⟩))))⟩
  | taggedDel => exact ⟨rfl, rfl, .inl ⟨_, rfl, rfl⟩⟩
  | heapDel free =>
    exact ⟨rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl, free⟩)))))⟩
  | taggedDec => exact ⟨rfl, rfl, .inl ⟨_, rfl, rfl⟩⟩
  | heapDec external_eq release =>
    exact ⟨rfl, rfl,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, external_eq, release⟩))))))⟩
  | heapDecKnownShared count notOne release =>
    exact ⟨rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨_, _, rfl, rfl, .inl ⟨_, count, notOne, release⟩⟩))))))⟩
  | heapDecKnownExclusive count drops free =>
    exact ⟨rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨_, _, rfl, rfl, .inr ⟨_, count, drops, free⟩⟩))))))⟩

/-- **The reference-count calls are functional.** Two `Call` transitions on the same external
function, arguments and memory have the same trace, result and final memory (a runtime-model
fact, no compilation claim). -/
theorem Call.functional {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace trace' : base.Trace} {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (h : Call base external arguments memory trace result finalMemory)
    (h' : Call base external arguments memory trace' result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨rfl, rfl, effect⟩ := Call.effect h
  obtain ⟨rfl, rfl, effect'⟩ := Call.effect h'
  refine ⟨rfl, rfl, ?_⟩
  rcases effect with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, hexternal, hm⟩ |
      ⟨_, _, rfl, hm⟩ | ⟨_, rfl, hexternal, hm⟩ | ⟨_, rfl, hexternal, hm⟩ |
      ⟨_, rfl, hexternal, hm⟩ | ⟨_, _, rfl, -, hm⟩ <;>
    rcases effect' with ⟨_, ha, hm'⟩ | ⟨_, _, ha, hm'⟩ | ⟨_, ha, hexternal', hm'⟩ |
      ⟨_, _, ha, hm'⟩ | ⟨_, ha, hexternal', hm'⟩ | ⟨_, ha, hexternal', hm'⟩ |
      ⟨_, ha, hexternal', hm'⟩ | ⟨_, _, ha, -, hm'⟩ <;>
    cases ha
  all_goals first
    | exact hm'.symm
    | exact hm.functional hm'
    | (exfalso
       rcases hexternal with rfl | rfl <;>
         simp [unaryExternal, ToClight.externalFunction_eq] at hexternal')
    | (exfalso
       rcases hexternal' with rfl | rfl <;>
         simp [unaryExternal, ToClight.externalFunction_eq] at hexternal)

/-- Every reference-count call is a call of one of the external functions of `Payload`, of
`lean_dec`, of `lean_dec_ref` or of `lean_dec_ref_known` (a runtime-model fact, no claim
level). -/
theorem Call.payload {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : base.Trace} {result : Value} {finalMemory : Memory.State}
    (h : Call base external arguments memory trace result finalMemory) :
    Payload external ∨ external = unaryExternal LP64ClightContext.context "lean_dec" ∨
      external = unaryExternal LP64ClightContext.context "lean_dec_ref" ∨
      external = knownExternal LP64ClightContext.context := by
  unfold Payload
  cases h with
  | taggedInc => exact .inl (.inl rfl)
  | taggedIncN => exact .inl (.inr (.inr (.inl rfl)))
  | heapInc external_eq =>
    rcases external_eq with rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
  | heapIncN external_eq =>
    rcases external_eq with rfl | rfl
    · exact .inl (.inr (.inr (.inl rfl)))
    · exact .inl (.inr (.inr (.inr (.inl rfl))))
  | decRefCold => exact .inl (.inr (.inr (.inr (.inr (.inl rfl)))))
  | taggedDel => exact .inl (.inr (.inr (.inr (.inr (.inr rfl)))))
  | heapDel => exact .inl (.inr (.inr (.inr (.inr (.inr rfl)))))
  | taggedDec => exact .inr (.inl rfl)
  | heapDec external_eq =>
    rcases external_eq with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  | heapDecKnownShared => exact .inr (.inr (.inr rfl))
  | heapDecKnownExclusive => exact .inr (.inr (.inr rfl))

/-- **The reference-count calls of `extend base` are functional.** In
`clightModel program (extend base)`, the external calls of the payloads are functional when
`base` has no transition for them: the `ExternalsFunctional` premise of total correctness. -/
theorem externalsFunctional_extend {program : CheckedProgram} {base : Runtime.Interface}
    (hbase : ∀ {external arguments memory trace result finalMemory}, Payload external →
      ¬ base.externalCall external arguments memory trace result finalMemory) :
    ClightSemantics.ExternalsFunctional (clightModel program (extend base)) Payload := by
  intro external arguments memory trace trace' result result' finalMemory finalMemory'
    hpayload h h'
  rcases h with h | h
  · exact absurd h (hbase hpayload)
  rcases h' with h' | h'
  · exact absurd h' (hbase hpayload)
  exact Call.functional (base := base) h h'

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
