/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Contract
import CertiLean.Simulation.Contract.Row
import CertiLean.Simulation.Claim.Fresh

/-!
# The contract of `lean_string_eq_cold`

`lean_string_eq` (lean.h:1561-1563) answers `s1 == s2 || (lean_string_size(s1) ==
lean_string_size(s2) && lean_string_eq_cold(s1, s2))`; `String.decEq` is `lean_string_dec_eq`
(lean.h:1567), which returns it. `lean_string_eq_cold` is compiled C++ of the runtime, outside
`lean.h`, so this module states what it does as a contract, in the style of `Contract.Entry`:

* `StringEqCold`: on the domain `lean_string_eq` calls it on, two string objects
  (`Source.Claim.stringObjectRep`) of the same UTF-8 size, it returns the C `bool` of the equality
  of their UTF-8 bytes and leaves the memory unchanged.
* `stringEqColdEntry`: the entry `bool lean_string_eq_cold(lean_object *, lean_object *)` with
  that rule (the rule reads no MPZ object, so it ignores the ghost).
* `StringEqCold.det`, `StringEqCold.memory_eq`, `StringEqCold.result_bool`: the rule is
  deterministic, has no memory effect and returns a C `bool`; with the empty trace of
  `ContractLayer.Call`, these are the external-call properties the other contracts of the layer
  meet.
* `StringEqCold.result_eq`: the returned `bool` is the equality of the two strings.
* `stringEqColdModel`, `stringEqCold_model`: an implementation that meets the rule, the
  `memcmp` of the data bytes of the two objects, on every two string objects of the same size;
  `externalCall_stringEqCold` is the external call of the contract at every runtime extended by
  the entry, and `includesOf_stringEqCold` says that such a runtime includes the contract
  (`ContractLayer.IncludesOf`), the premise of the execution theorems of `lean_string_eq` in
  `Tactic.Header.StringEq`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/--
The calls of `bool lean_string_eq_cold(b_lean_obj_arg s1, b_lean_obj_arg s2)` that the contract
admits, on the domain `lean_string_eq` (lean.h:1561-1563) calls it on: two arguments that are
string objects (`stringObjectRep`) of the same UTF-8 size. The result is the C `bool` of the
equality of the UTF-8 bytes of the two strings, and the memory is unchanged.
-/
def StringEqCold (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (x y : Value) (text text' : String), arguments = [x, y] ∧ stringObjectRep.holds memory text x ∧
    stringObjectRep.holds memory text' y ∧ text.utf8ByteSize = text'.utf8ByteSize ∧
    result = .int (if text.toUTF8.data = text'.toUTF8.data then 1 else 0) ∧
    finalMemory = memory

/-- The registry entry of `bool lean_string_eq_cold(lean_object *, lean_object *)`, with the
rule `StringEqCold` at every ghost. -/
def stringEqColdEntry : Entry where
  spec :=
    ⟨"lean_string_eq_cold",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.boolType⟩
  rule _ := StringEqCold

namespace StringEqCold

variable {arguments : List Value} {memory finalMemory finalMemory' : Memory.State}
  {result result' : Value}

/-- The rule is deterministic: the arguments and the memory fix the result and the final
memory (a string object determines its string, `stringObjectRep.functional`). -/
theorem det (call : StringEqCold arguments memory result finalMemory)
    (call' : StringEqCold arguments memory result' finalMemory') :
    result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨x, y, text, text', rfl, holds, holds', -, rfl, final⟩ := call
  obtain ⟨x', y', other, other', same, otherHolds, otherHolds', -, rfl, final'⟩ := call'
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
  obtain rfl := stringObjectRep.functional memory text other x holds otherHolds
  obtain rfl := stringObjectRep.functional memory text' other' y holds' otherHolds'
  exact ⟨rfl, final.trans final'.symm⟩

/-- The rule has no memory effect. -/
theorem memory_eq (call : StringEqCold arguments memory result finalMemory) :
    finalMemory = memory := by
  obtain ⟨-, -, -, -, -, -, -, -, -, same⟩ := call
  exact same

/-- The rule returns a C `bool`: the 32-bit integer 0 or 1. -/
theorem result_bool (call : StringEqCold arguments memory result finalMemory) :
    result = .int 0 ∨ result = .int 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, rfl, -⟩ := call
  split <;> simp

/-- The returned `bool` is the equality of the two strings: two strings are equal exactly when
their UTF-8 bytes are. -/
theorem result_eq {x y : Value} {text text' : String}
    (call : StringEqCold [x, y] memory result finalMemory)
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y) :
    result = .int (if text = text' then 1 else 0) := by
  obtain ⟨x', y', other, other', same, otherHolds, otherHolds', -, rfl, -⟩ := call
  obtain ⟨rfl, rfl⟩ : x' = x ∧ y' = y := by simpa [eq_comm] using same
  obtain rfl := stringObjectRep.functional memory other text x' otherHolds holds
  obtain rfl := stringObjectRep.functional memory other' text' y' otherHolds' holds'
  have bytes : other.toUTF8.data = other'.toUTF8.data ↔ other = other' :=
    ⟨fun equal => String.toByteArray_inj.mp (ByteArray.ext equal), fun equal => equal ▸ rfl⟩
  exact congrArg Value.int (ite_congr (propext bytes) (fun _ => rfl) (fun _ => rfl))

end StringEqCold

/--
A model implementation of `lean_string_eq_cold`: the `memcmp` of the data of two string objects.
On two pointers it reads the size word `m_size` at offset 8 of the first block and compares the
`m_size - 1` bytes from offset `stringDataOffset` of the two blocks (the terminator that follows
them is 0 in both objects); the result is the C `bool` of their equality.
-/
def stringEqColdModel (memory : Memory.State) : List Value → Option Value
  | [.pointer block _, .pointer block' _] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          match memory.loadBytes block (stringDataOffset : Int) ((size.toNat - 1 : Nat) : Int),
            memory.loadBytes block' (stringDataOffset : Int) ((size.toNat - 1 : Nat) : Int) with
          | some bytes, some bytes' => some (.int (if bytes = bytes' then 1 else 0))
          | _, _ => none
      | _ => none
  | _ => none

/-- **NON-VACUITY of `StringEqCold`.** On every two string objects of the same UTF-8 size, the
model implementation `stringEqColdModel` returns a result, and the rule admits that result with
the memory unchanged. -/
theorem stringEqCold_model {memory : Memory.State} {x y : Value} {text text' : String}
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y)
    (size_eq : text.utf8ByteSize = text'.utf8ByteSize) :
    ∃ result, stringEqColdModel memory [x, y] = some result ∧
      StringEqCold [x, y] memory result memory := by
  refine ⟨.int (if text.toUTF8.data = text'.toUTF8.data then 1 else 0), ?_, x, y, text, text',
    rfl, holds, holds', size_eq, rfl, rfl⟩
  obtain ⟨block, rfl, fits, -, size, -, -, data, -⟩ := holds
  obtain ⟨block', rfl, -, -, -, -, -, data', -⟩ := holds'
  have count : (UInt64.ofNat (text.utf8ByteSize + 1)).toNat - 1 = text.utf8ByteSize := by
    unfold stringDataOffset at fits
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    omega
  have bytes : Memory.injectBytes text.toUTF8.data.toList =
      Memory.injectBytes text'.toUTF8.data.toList ↔ text.toUTF8.data = text'.toUTF8.data := by
    rw [Memory.injectBytes, Memory.injectBytes,
      List.map_inj_right (fun _ _ equal => Memory.MemValue.byte.inj equal), Array.toList_inj]
  rw [← size_eq] at data'
  simp only [stringEqColdModel, size, count, data, data']
  exact congrArg (some ∘ Value.int) (ite_congr (propext bytes) (fun _ => rfl) (fun _ => rfl))

/-- **The contract as an external call.** At the runtime that extends `base` by the calls of
`stringEqColdEntry` at `ghost` (`ContractLayer.Call`), the external `lean_string_eq_cold` on every
two string objects of the same UTF-8 size returns the result of `stringEqColdModel`, with the
empty trace and the memory unchanged. -/
theorem externalCall_stringEqCold (base : Runtime.Interface) (ghost : MpzGhost)
    {memory : Memory.State} {x y : Value} {text text' : String}
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y)
    (size_eq : text.utf8ByteSize = text'.utf8ByteSize) :
    ∃ result, stringEqColdModel memory [x, y] = some result ∧
      (externalUnion base (ContractLayer.Call [stringEqColdEntry] ghost base)).externalCall
        stringEqColdEntry.external [x, y] memory base.emptyTrace result memory :=
  let ⟨result, model, rule⟩ := stringEqCold_model holds holds' size_eq
  ⟨result, model, Or.inr (.entry (List.mem_singleton_self _) rfl rfl rule)⟩

/-- **The extended runtime includes the contract.** The runtime that extends `base` by the calls
of `stringEqColdEntry` at `ghost` (`ContractLayer.Call`) includes the contract of
`lean_string_eq_cold` at `ghost`, for every base runtime and every ghost. -/
theorem includesOf_stringEqCold (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [stringEqColdEntry]
      (externalUnion base (ContractLayer.Call [stringEqColdEntry] ghost base)) ghost := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact Or.inr (.entry member external_eq trace_eq rule)

/-! The contract row of `lean_string_eq_cold`: the entry `stringEqColdEntry`, met by
`stringEqColdModel` (`stringEqCold_model`), for no Lean function: the body of `lean_string_eq`
calls it. -/
attribute [contract_row "lean_string_eq_cold" stringEqCold_model] stringEqColdEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
