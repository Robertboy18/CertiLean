/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.Eq

/-!
# The contract of `lean_string_dec_eq`

`String.decEq` is the extern `lean_string_dec_eq`, a static inline function of `lean.h`
(lean.h:1567) that returns `lean_string_eq(s1, s2)`: `s1 == s2 || (lean_string_size(s1) ==
lean_string_size(s2) && lean_string_eq_cold(s1, s2))`. Neither runtime header of a certify program
defines it, so the C call is an `EF_external` call, and this module states what the call does as
a contract, in the style of `Contract.Entry`. `Tactic.Header.StringEq.callReturnsFrom_decEq` runs
the `lean.h` body on every two string objects and returns the same `uint8_t`.

* `StringDecEq`: on two string objects (`Source.Claim.stringObjectRep`), it returns the C `uint8_t`
  of the equality of their strings and leaves the memory unchanged.
* `stringDecEqEntry`: the entry `uint8_t lean_string_dec_eq(lean_object *, lean_object *)` with
  that rule (the rule reads no MPZ object, so it ignores the ghost).
* `stringDecEqModel`, `stringDecEq_model`: an implementation that meets the rule, which compares
  the size words `m_size` of the two objects and, when they are equal, the data bytes
  (`stringEqColdModel`), on every two string objects; `externalCall_stringDecEq` is the external
  call of the contract at every runtime extended by the entry; the attribute `contract_row`
  records the entry as the row of `String.decEq`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/--
The calls of `uint8_t lean_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2)` that the contract
admits: two arguments that are string objects (`stringObjectRep`) of `text` and `text'`. The result
is the C `uint8_t` 1 when the two strings are equal and 0 otherwise, and the memory is unchanged.
-/
def StringDecEq (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (x y : Value) (text text' : String), arguments = [x, y] ∧ stringObjectRep.holds memory text x ∧
    stringObjectRep.holds memory text' y ∧ result = .int (if text = text' then 1 else 0) ∧
    finalMemory = memory

/-- The registry entry of `uint8_t lean_string_dec_eq(lean_object *, lean_object *)`, with the
rule `StringDecEq` at every ghost. -/
def stringDecEqEntry : Entry where
  spec :=
    ⟨"lean_string_dec_eq",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.uint8Type⟩
  rule _ := StringDecEq

/-- A model implementation of `lean_string_dec_eq`. On two pointers it reads the size words
`m_size` at offset 8 of the two blocks; different sizes give 0, and equal sizes give the
comparison of the data bytes (`stringEqColdModel`), as `lean.h` computes it. -/
def stringDecEqModel (memory : Memory.State) : List Value → Option Value
  | [.pointer block offset, .pointer block' offset'] =>
      match memory.load .int64 block 8, memory.load .int64 block' 8 with
      | some (.long size), some (.long size') =>
          if size = size' then
            stringEqColdModel memory [.pointer block offset, .pointer block' offset']
          else some (.int 0)
      | _, _ => none
  | _ => none

/-- **NON-VACUITY of `StringDecEq`.** On every two string objects, the model implementation
`stringDecEqModel` returns a result, and the rule admits that result with the memory
unchanged. -/
theorem stringDecEq_model {memory : Memory.State} {x y : Value} {text text' : String}
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y) :
    ∃ result, stringDecEqModel memory [x, y] = some result ∧
      StringDecEq [x, y] memory result memory := by
  refine ⟨.int (if text = text' then 1 else 0), ?_, x, y, text, text', rfl, holds, holds', rfl,
    rfl⟩
  by_cases sizes : text.utf8ByteSize = text'.utf8ByteSize
  · obtain ⟨result, model, call⟩ := stringEqCold_model holds holds' sizes
    rw [StringEqCold.result_eq call holds holds'] at model
    obtain ⟨block, rfl, -, -, size, -⟩ := holds
    obtain ⟨block', rfl, -, -, size', -⟩ := holds'
    simp only [stringDecEqModel, size, size', sizes, ite_true]
    exact model
  · have different : text ≠ text' := fun same => sizes (same ▸ rfl)
    obtain ⟨block, rfl, fits, -, size, -⟩ := holds
    obtain ⟨block', rfl, fits', -, size', -⟩ := holds'
    have words : UInt64.ofNat (text.utf8ByteSize + 1) ≠ UInt64.ofNat (text'.utf8ByteSize + 1) := by
      intro same
      have := congrArg UInt64.toNat same
      unfold stringDataOffset at fits fits'
      rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at this
      omega
    simp only [stringDecEqModel, size, size', words, ite_false, different]

/-- **The contract as an external call.** At the runtime that extends `base` by the calls of
`stringDecEqEntry` at `ghost` (`ContractLayer.Call`), the external `lean_string_dec_eq` on every
two string objects returns the result of `stringDecEqModel`, with the empty trace and the memory
unchanged. -/
theorem externalCall_stringDecEq (base : Runtime.Interface) (ghost : MpzGhost)
    {memory : Memory.State} {x y : Value} {text text' : String}
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y) :
    ∃ result, stringDecEqModel memory [x, y] = some result ∧
      (externalUnion base (ContractLayer.Call [stringDecEqEntry] ghost base)).externalCall
        stringDecEqEntry.external [x, y] memory base.emptyTrace result memory :=
  let ⟨result, model, rule⟩ := stringDecEq_model holds holds'
  ⟨result, model, Or.inr (.entry (List.mem_singleton_self _) rfl rfl rule)⟩

/-! The contract row of `lean_string_dec_eq`: the entry `stringDecEqEntry`, met by
`stringDecEqModel` (`stringDecEq_model`), for `String.decEq`. -/
attribute [contract_row "lean_string_dec_eq" stringDecEq_model String.decEq] stringDecEqEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
