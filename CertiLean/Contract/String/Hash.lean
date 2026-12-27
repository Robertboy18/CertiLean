/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.NameHash
public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Simulation.Contract

/-!
# The contract of `lean_string_hash`

`String.hash` is the extern `lean_string_hash`, a runtime function (lean.h:1569 declares it,
`LEAN_EXPORT`) that returns `hash_str(lean_string_size(s) - 1, lean_string_cstr(s), 11)`: the
MurmurHash64A of the UTF-8 bytes of the string with seed 11. `String.hash` is `opaque` in Lean, so
the kernel cannot unfold it and no theorem can prove what it computes (a statement of it can only
be assumed); the contract states the C function by the kernel-evaluable
model `ToClight.stringHash` of `Program.Ground.NameHash`, the model that the ground values of
`Name` literals store for their string components. Neither runtime header of a certify program
defines `lean_string_hash`, so the C call is an `EF_external` call, and this module states what
the call does as a contract, in the style of `Contract.Entry`:

* `StringHash`: on a string object (`Source.Claim.stringObjectRep`) of a string `text`, the call returns
  the C `uint64_t` `ToClight.stringHash text` and leaves the memory unchanged. The C function reads
  the size and the bytes only, so the object may have any `m_cs_sz`.
* `stringHashEntry`: the entry `uint64_t lean_string_hash(lean_object *)` with that rule (the rule
  reads no MPZ object, so it ignores the ghost).
* `stringHashModel`, `stringHash_model`: an implementation that meets the rule on every string
  object, which reads the size word `m_size` at offset 8 and the data bytes from offset 32 and
  computes `ToClight.stringHashBytes` of them with seed 11 (`stringHashModel_eq`: it returns
  `ToClight.stringHash text` on every string object of `text`).
* `externalCall_stringHash`: the external call of the contract at every runtime extended by the
  entry. The attribute `contract_row` records the entry as the row of `String.hash`.

The contract is a statement about the runtime, as every contract is: that `hash_str` is
`stringHashBytes` is C++ text, which the kernel does not read. `CertiLeanTest.Program.NameHash`
compares `stringHash` with `String.hash` in the interpreter, which calls the runtime's compiled
`lean_string_hash`, on strings of every byte length from 0 to 17 (every tail length of the 8-byte
blocks), with bytes above `0x7f` in every tail length and characters of 2, 3 and 4 bytes.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/--
The calls of `uint64_t lean_string_hash(b_lean_obj_arg s)` that the contract admits: the argument
is a string object of `text` (`stringObjectRep`). The result is the C `uint64_t`
`ToClight.stringHash text`, and the memory is unchanged.
-/
def StringHash (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (x : Value) (text : String), arguments = [x] ∧ stringObjectRep.holds memory text x ∧
    result = .long (ToClight.stringHash text) ∧ finalMemory = memory

/-- The registry entry of `uint64_t lean_string_hash(lean_object *)`, with the rule `StringHash`
at every ghost. -/
def stringHashEntry : Entry where
  spec :=
    ⟨"lean_string_hash", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.uint64Type⟩
  rule _ := StringHash

/-- A model implementation of `lean_string_hash`. On a pointer it reads the size word `m_size` at
offset 8 of the block and the `m_size - 1` data bytes from offset 32, and returns
`ToClight.stringHashBytes` of the bytes with seed 11, as the runtime computes it. -/
def stringHashModel (memory : Memory.State) : List Value → Option Value
  | [.pointer block _] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          match memory.loadBytes block (stringDataOffset : Int) ((size.toNat - 1 : Nat) : Int) with
          | some cells =>
              (Memory.projectBytes cells).map fun bytes =>
                .long (ToClight.stringHashBytes ⟨bytes.toArray⟩ 11)
          | none => none
      | _ => none
  | _ => none

/-- On every string object of `text`, the model implementation `stringHashModel` returns the C
`uint64_t` `ToClight.stringHash text`. -/
theorem stringHashModel_eq {memory : Memory.State} {x : Value} {text : String}
    (holds : stringObjectRep.holds memory text x) :
    stringHashModel memory [x] = some (.long (ToClight.stringHash text)) := by
  obtain ⟨block, rfl, bounded, -, size, -, -, data, -⟩ := holds
  have count : (UInt64.ofNat (text.utf8ByteSize + 1)).toNat - 1 = text.utf8ByteSize := by
    unfold stringDataOffset at bounded
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    omega
  simp only [stringHashModel, size, count, data, Memory.projectBytes_injectBytes, Option.map_some,
    Array.toArray_toList]
  rfl

/-- **The model implementation meets `StringHash`.** On every string object, `stringHashModel`
returns a result, and the rule admits that result with the memory unchanged. The object is assumed
(`holds`). -/
theorem stringHash_model {memory : Memory.State} {x : Value} {text : String}
    (holds : stringObjectRep.holds memory text x) :
    ∃ result, stringHashModel memory [x] = some result ∧
      StringHash [x] memory result memory :=
  ⟨_, stringHashModel_eq holds, x, text, rfl, holds, rfl, rfl⟩

/-- **The contract as an external call.** At the runtime that extends `base` by the calls of
`stringHashEntry` at `ghost` (`ContractLayer.Call`), the external `lean_string_hash` on every
string object returns the result of `stringHashModel`, with the empty trace and the memory
unchanged. -/
theorem externalCall_stringHash (base : Runtime.Interface) (ghost : MpzGhost)
    {memory : Memory.State} {x : Value} {text : String}
    (holds : stringObjectRep.holds memory text x) :
    ∃ result, stringHashModel memory [x] = some result ∧
      (externalUnion base (ContractLayer.Call [stringHashEntry] ghost base)).externalCall
        stringHashEntry.external [x] memory base.emptyTrace result memory :=
  let ⟨result, model, rule⟩ := stringHash_model holds
  ⟨result, model, Or.inr (.entry (List.mem_singleton_self _) rfl rfl rule)⟩

/-! The contract row of `lean_string_hash`: the entry `stringHashEntry`, met by `stringHashModel`
(`stringHash_model`), for `String.hash`. -/
attribute [contract_row "lean_string_hash" stringHash_model String.hash] stringHashEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
