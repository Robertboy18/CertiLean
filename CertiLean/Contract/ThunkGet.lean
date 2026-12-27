/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Get

/-!
# The contract of `lean_thunk_get_own` on a forced thunk

`Thunk.get` is `lean_thunk_get_own` (lean.h:1604-1608), a static inline function of `lean.h`
whose body the LP64 header does not hold, so a program that calls it through its prototype calls
an external. It runs `lean_thunk_get` (lean.h:1597-1601), which returns the field `m_value` of the
thunk object (`lean_thunk_object`, lean.h:264-268, at offset 8) when that word is not null and
otherwise forces the thunk (`lean_thunk_get_core`), and then `lean_inc` on the result: the caller
owns the result. This module states the calls on a forced thunk as a contract, in the style of
`Contract.Entry`: on a pointer to a block whose `m_value` word is a tagged scalar word or a
pointer to offset 0 of a block, the call returns that word with one more reference
(`IncrementWord`). A call on a thunk that is not forced (a null `m_value`) is outside the
contract.

* `ThunkGetForced`: the calls that the contract admits.
* `thunkGetEntry`: the registry entry of `lean_object * lean_thunk_get_own(lean_object *)`.
* `thunkGetModel`, `thunkGet_model`: a model implementation that reads the word at offset 8 and
  increments the count of a pointer there, and its non-vacuity: on every block whose word at
  offset 8 is a tagged scalar word or a pointer to a block with a readable and writable `m_rc`
  field, the model returns a result that the rule admits.
* The contract row of `thunkGetEntry` for `Thunk.get` (`@[contract_row]`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The calls of `lean_object * lean_thunk_get_own(b_lean_obj_arg t)` (lean.h:1604) that the
contract admits: `t` points to offset 0 of a block whose word at offset 8 (`m_value` of
`lean_thunk_object`) is the result, and the final memory is that of `lean_inc` on it
(`IncrementWord`, which admits a tagged scalar word or a pointer to offset 0 of a block, so never
the null word of a thunk that is not forced): the caller owns the result. -/
def ThunkGetForced (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block, arguments = [.pointer block Offset.zero] ∧ memory.load .int64 block 8 = some result ∧
    IncrementWord memory result finalMemory

/-- The registry entry of `lean_object * lean_thunk_get_own(lean_object *)`, with the rule
`ThunkGetForced` at every ghost. -/
def thunkGetEntry : Entry where
  spec :=
    ⟨"lean_thunk_get_own",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ThunkGetForced

/-- A model implementation of `lean_thunk_get_own` on a forced thunk: on a pointer to a block it
reads the word at offset 8; on a pointer there it stores the count `incRefN rc 1` of the `m_rc`
field `rc` of its block (`lean_inc_ref`), on any other word it leaves the memory unchanged, and
it returns the word. -/
def thunkGetModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block _] =>
      match memory.load .int64 block 8 with
      | some (.pointer element offset) =>
          (RefCountRuntimeLayer.countAt? memory element).bind fun rc =>
            (memory.store .int32 element 0
                (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32)).map
              fun finalMemory => (.pointer element offset, finalMemory)
      | some result => some (result, memory)
      | none => none
  | _ => none

/-- **NON-VACUITY of `ThunkGetForced`.** On every block whose word at offset 8 is a tagged scalar
word or a pointer to offset 0 of a block with a readable and writable `m_rc` field, the model
implementation `thunkGetModel` returns a result and a final memory, and the rule admits them. -/
theorem thunkGet_model {memory : Memory.State} {block : Block} {value : Value}
    (loaded : memory.load .int64 block 8 = some value)
    (object : (∃ w : UInt64, value = .long w ∧ w % 2 = 1) ∨
      ∃ element rc, value = .pointer element Offset.zero ∧
        DecRef.CountAt memory element Offset.zero rc ∧
        memory.validAccess .int32 element 0 .writable = true) :
    ∃ result finalMemory,
      thunkGetModel memory [.pointer block Offset.zero] = some (result, finalMemory) ∧
        ThunkGetForced [.pointer block Offset.zero] memory result finalMemory := by
  rcases object with ⟨w, rfl, odd⟩ | ⟨element, rc, rfl, count, writable⟩
  · exact ⟨.long w, memory, by simp only [thunkGetModel, loaded], block, rfl, loaded,
      Or.inl ⟨w, rfl, odd, rfl⟩⟩
  · obtain ⟨finalMemory, stored⟩ := DecRef.store_some
      (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32) writable
    have counted : RefCountRuntimeLayer.countAt? memory element = some rc := by
      unfold RefCountRuntimeLayer.countAt?
      unfold DecRef.CountAt at count
      rw [count]
      simp
    refine ⟨.pointer element Offset.zero, finalMemory, ?_, block, rfl, loaded,
      Or.inr ⟨element, rfl, rc, count, Or.inl stored⟩⟩
    simp only [thunkGetModel, loaded, counted, stored, Option.bind_some, Option.map_some]

/-! The contract row of `lean_thunk_get_own`: the entry `thunkGetEntry`, met by `thunkGetModel`
(`thunkGet_model`), for `Thunk.get`. -/
attribute [contract_row "lean_thunk_get_own" thunkGet_model Thunk.get] thunkGetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
