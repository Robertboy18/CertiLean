/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Layers.RefCount
import LeanCodegen.CompCert.V318.Concrete.Memory.StoreLoad
import LeanCodegen.CompCert.V318.Semantics.DeterministicExternal

/-!
# The reference-count calls are functional

The calls of `RefCountRuntimeLayer.Call` (`lean_inc`, `lean_inc_ref`, `lean_inc_n`,
`lean_inc_ref_n`, `lean_dec_ref_cold` and `lean_del_object`, the payloads of `Payload`, and
`lean_dec` and `lean_dec_ref`) determine their trace, result and final memory from their arguments
and memory:

* `IncrementMemory.functional`: the memory effect of `lean_inc_ref_n` on a block is unique; when
  the increment leaves the count unchanged, the store of the count and the unchanged memory agree
  by `Memory.State.store_int32_of_load`;
* `FieldDrop.functional`, `FieldDrops.functional`, `ConstructorRelease.functional`,
  `Cascade.functional`: each step of the deletion loop of `lean_dec_ref_cold` is unique; the
  header field `m_other` is read modulo `2 ^ 32` and singled out by its bound `otherFit`, and the
  free is the function `Memory.State.mallocFree`;
* `ColdRelease.functional`: the memory effect of `lean_dec_ref_cold` on a block is unique;
* `DecRefRuntimeLayer.Release.functional`: the memory effect of `lean_dec_ref` (and of `lean_dec`
  on an object) on a block is unique;
* `ConstructorFree.functional`: the memory effect of `lean_del_object` (`lean_free_object`) on a
  constructor is unique;
* `Call.functional`: two `Call` transitions on the same external function, arguments and memory
  agree, and `Call.payload`: each is a call of an external function of `Payload`, of `lean_dec`
  or of `lean_dec_ref`;
* `externalsFunctional_extend`: in `clightModel program (extend base)`, the external calls of the
  payloads are functional (`ClightSemantics.ExternalsFunctional`) when `base` has no transition
  for them, for example `Runtime.Interface.empty`.

`lean_inc_ref_huge_n` (`lean.h:691`) is not an external of the generated program: `lean_inc_ref_n`
calls it for an amount above `LEAN_RC_INC_MAX` (`lean.h:699-702`), and the `heapIncN` rule covers
that case through `RcModel.incRefN`, which takes `RcModel.incRefHugeN` there. The other external
calls of the generated runtime (`lean_alloc_ctor`, `lean_ctor_set`, `lean_is_scalar`) are functional
by `GeneratedRuntime.externalsFunctional` (`Data/GeneratedRuntime.lean`).

Claim level: these are facts of the runtime model, not claims about a source function; the last
is the `ExternalsFunctional` premise of level (3) (`totalCorrect_of_externalCallsClosed_values`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.Runtime

/-- The external payloads of the reference-count calls: `lean_inc`, `lean_inc_ref`,
`lean_dec_ref_cold` and `lean_del_object` on an object, and `lean_inc_n` and `lean_inc_ref_n` on
an object and an amount (a definition of the runtime model, no claim level). `lean_dec` and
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
same block by the same amount reach the same memory (a runtime-model fact, no claim level). -/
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
  | last count =>
    cases h' with
    | shared count' above' =>
      cases DecRef.CountAt.unique count count'; exact absurd above' (by decide)
    | last => exact ⟨rfl, rfl⟩
    | neverFreed count' _ notOne =>
      cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | threaded count' _ notOne =>
      cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
  | neverFreed count notAbove notOne frozen =>
    cases h' with
    | shared count' above' =>
      cases DecRef.CountAt.unique count count'; exact absurd (Int32.not_le.mp above') notAbove
    | last count' => cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | neverFreed => exact ⟨rfl, rfl⟩
    | threaded count' _ _ live =>
      cases DecRef.CountAt.unique count count'; exact absurd frozen (UInt32.not_le.mpr live)
  | threaded count notAbove notOne live store =>
    cases h' with
    | shared count' above' =>
      cases DecRef.CountAt.unique count count'; exact absurd (Int32.not_le.mp above') notAbove
    | last count' => cases DecRef.CountAt.unique count count'; exact absurd rfl notOne
    | neverFreed count' _ _ frozen =>
      cases DecRef.CountAt.unique count count'; exact absurd frozen (UInt32.not_le.mpr live)
    | threaded count' _ _ _ store' =>
      cases DecRef.CountAt.unique count count'
      exact ⟨Option.some.inj (store.symm.trans store'), rfl⟩

/-- **The field drops of a constructor are unique.** Two `FieldDrops` runs from the same memory
and worklist reach the same memory and worklist (a runtime-model fact, no claim level). -/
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
memory (a runtime-model fact, no claim level). -/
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
`Memory.State.mallocFree` (a runtime-model fact, no claim level). -/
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

/-- **The deletion loop is unique.** Two `Cascade` runs from the same memory and worklist reach
the same memory (a runtime-model fact, no claim level). -/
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

/-- **The memory effect of `lean_dec_ref_cold` is unique.** Two `ColdRelease` transitions of the
same block from the same memory reach the same memory (a runtime-model fact, no claim level). -/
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

end LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.Runtime

/-- **The memory effect of `lean_dec_ref` is unique.** Two `Release` transitions of the same block
from the same memory reach the same memory: the count read at byte 0 selects the case (a
runtime-model fact, no claim level). -/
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

end LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.Runtime

/-- The effect of a reference-count call: the result is `undefined`, the trace is empty, and the
memory is unchanged for a tagged scalar argument (an odd word), changed by `IncrementMemory` for
an object at offset 0 by 1 for `lean_inc` and `lean_inc_ref` and by the amount for `lean_inc_n`
and `lean_inc_ref_n`, changed by `ColdRelease` for an object at offset 0 for
`lean_dec_ref_cold`, changed by `ConstructorFree` for an object at offset 0 for
`lean_del_object`, and changed by `DecRefRuntimeLayer.Release` for an object at offset 0 for
`lean_dec` and `lean_dec_ref`. -/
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
          DecRefRuntimeLayer.Release memory block finalMemory)) := by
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
    exact ⟨rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, external_eq, release⟩)))))⟩

/-- **The reference-count calls are functional.** Two `Call` transitions on the same external
function, arguments and memory have the same trace, result and final memory (a runtime-model
fact, no claim level). -/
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
      ⟨_, rfl, hexternal, hm⟩ <;>
    rcases effect' with ⟨_, ha, hm'⟩ | ⟨_, _, ha, hm'⟩ | ⟨_, ha, hexternal', hm'⟩ |
      ⟨_, _, ha, hm'⟩ | ⟨_, ha, hexternal', hm'⟩ | ⟨_, ha, hexternal', hm'⟩ |
      ⟨_, ha, hexternal', hm'⟩ <;>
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
`lean_dec` or of `lean_dec_ref` (a runtime-model fact, no claim level). -/
theorem Call.payload {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : base.Trace} {result : Value} {finalMemory : Memory.State}
    (h : Call base external arguments memory trace result finalMemory) :
    Payload external ∨ external = unaryExternal LP64ClightContext.context "lean_dec" ∨
      external = unaryExternal LP64ClightContext.context "lean_dec_ref" := by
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
  | heapDec external_eq => exact .inr external_eq

/-- **The reference-count calls of `extend base` are functional.** In
`clightModel program (extend base)`, the external calls of the payloads are functional when
`base` has no transition for them: the `ExternalsFunctional` premise of level (3). -/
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

end LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
