/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Simulation.Contract

/-!
# The contracts of `lean_string_utf8_byte_size` and `lean_string_length`

`String.utf8ByteSize` and `String.length` are the externs `lean_string_utf8_byte_size` and
`lean_string_length`, static inline functions of `lean.h` (lean.h:1559 and lean.h:1523) that
return `lean_box(lean_string_size(s) - 1)` and `lean_box(lean_string_len(s))`. Neither runtime
header of a certify program defines them, so each C call is an `EF_external` call, and this module
states what the calls do as one family of contracts, in the style of `Contract.Entry`:

* `StringMeasure measure`: on a string object (`Source.Claim.stringObjectRep`) of a string `text`
  with `measure text` below `2 ^ 63`, the call returns the scalar object `lean_box(measure text)`
  and leaves the memory unchanged.
* `stringMeasureEntry name measure`: the entry `lean_object *name(lean_object *)` with that rule
  (the rule reads no MPZ object, so it ignores the ghost); its instances `stringUtf8ByteSizeEntry`
  (`String.utf8ByteSize`) and `stringLengthEntry` (`String.length`).
* `stringWordModel offset drop`: an implementation that reads the 64-bit word at `offset` of the
  object and returns the scalar object of the word minus `drop`. `stringWord_model` shows that it
  meets the rule of `measure` whenever every string object holds `measure text + drop` at
  `offset` (`StringWord`): the instances `stringSizeWord` (the size word `m_size` at 8, minus 1,
  as `lean_string_size(s) - 1`) and `stringLengthWord` (the length word `m_length` at 24).
* `externalCall_stringWord`: the external call of the contract at every runtime extended by the
  entry. The attribute `contract_row` records the entries as the rows of `String.utf8ByteSize`
  and `String.length`, which the tables of the call routes (`contract_rows%`) read.

## Not covered

A string whose measure is `2 ^ 63` or more, which has no scalar object, is outside the contract:
the rule admits no call on it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/--
The calls of a string measure `lean_obj_res f(b_lean_obj_arg s)` that the contract admits: the
argument is a string object of `text` (`stringObjectRep`) with `measure text` below `2 ^ 63`. The
result is the scalar object `lean_box(measure text)`, and the memory is unchanged.
-/
def StringMeasure (measure : String → Nat) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ (x : Value) (text : String), arguments = [x] ∧ stringObjectRep.holds memory text x ∧
    measure text < Source.Model.bound ∧ result = .long (taggedWord (measure text)) ∧
    finalMemory = memory

/-- The registry entry of `lean_object *name(lean_object *)`, with the rule `StringMeasure measure`
at every ghost. -/
def stringMeasureEntry (name : String) (measure : String → Nat) : Entry where
  spec :=
    ⟨name, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := StringMeasure measure

/-- The registry entry of `lean_object *lean_string_utf8_byte_size(lean_object *)`. -/
def stringUtf8ByteSizeEntry : Entry :=
  stringMeasureEntry "lean_string_utf8_byte_size" String.utf8ByteSize

/-- The registry entry of `lean_object *lean_string_length(lean_object *)`. -/
def stringLengthEntry : Entry :=
  stringMeasureEntry "lean_string_length" String.length

/-- A model implementation of a string measure. On a pointer it reads the 64-bit word at `offset`
of the block and returns the scalar object of the word minus `drop`. -/
def stringWordModel (offset : Int) (drop : Nat) (memory : Memory.State) :
    List Value → Option Value
  | [.pointer block _] =>
      match memory.load .int64 block offset with
      | some (.long word) => some (.long (taggedWord (word.toNat - drop)))
      | _ => none
  | _ => none

/-- Every string object of `text` holds a 64-bit word at `offset` whose value minus `drop` is
`measure text`. -/
def StringWord (measure : String → Nat) (offset : Int) (drop : Nat) : Prop :=
  ∀ {memory : Memory.State} {text : String} {block : Block},
    stringObjectRep.holds memory text (.pointer block Offset.zero) →
      ∃ word : UInt64, memory.load .int64 block offset = some (.long word) ∧
        word.toNat - drop = measure text

/-- The size word: `m_size` at offset 8 is the UTF-8 size plus 1. -/
theorem stringSizeWord : StringWord String.utf8ByteSize 8 1 := by
  rintro memory text block ⟨block', same, bounded, -, size, -⟩
  simp only [Value.pointer.injEq, and_true] at same
  subst block'
  refine ⟨_, size, ?_⟩
  unfold stringDataOffset at bounded
  rw [UInt64.toNat_ofNat_of_lt' (by omega)]
  omega

/-- The length word: `m_length` at offset 24 is the length. -/
theorem stringLengthWord : StringWord String.length 24 0 := by
  rintro memory text block ⟨block', same, bounded, -, -, -, length, -⟩
  simp only [Value.pointer.injEq, and_true] at same
  subst block'
  refine ⟨_, length, ?_⟩
  have := CertiLean.Runtime.String.length_le_utf8ByteSize text
  unfold stringDataOffset at bounded
  rw [UInt64.toNat_ofNat_of_lt' (by omega)]
  omega

/-- **NON-VACUITY of `StringMeasure`.** When every string object holds `measure text + drop` at
`offset` (`StringWord`), on every string object with `measure text` below `2 ^ 63` the model
implementation `stringWordModel offset drop` returns a result, and the rule admits that result
with the memory unchanged (instances: `stringSizeWord`, `stringLengthWord`). -/
theorem stringWord_model {measure : String → Nat} {offset : Int} {drop : Nat}
    (word : StringWord measure offset drop) {memory : Memory.State} {x : Value} {text : String}
    (holds : stringObjectRep.holds memory text x) (small : measure text < Source.Model.bound) :
    ∃ result, stringWordModel offset drop memory [x] = some result ∧
      StringMeasure measure [x] memory result memory := by
  refine ⟨.long (taggedWord (measure text)), ?_, x, text, rfl, holds, small, rfl, rfl⟩
  obtain ⟨block, rfl, -⟩ := id holds
  obtain ⟨value, load, value_eq⟩ := word holds
  simp only [stringWordModel, load, value_eq]

/-- **The contract as an external call.** At the runtime that extends `base` by the calls of
`stringMeasureEntry name measure` at `ghost` (`ContractLayer.Call`), when every string object holds
`measure text + drop` at `offset`, the external `name` on every string object with `measure text`
below `2 ^ 63` returns the result of `stringWordModel offset drop`, with the empty trace and the
memory unchanged. -/
theorem externalCall_stringWord (base : Runtime.Interface) (ghost : MpzGhost) (name : String)
    {measure : String → Nat} {offset : Int} {drop : Nat} (word : StringWord measure offset drop)
    {memory : Memory.State} {x : Value} {text : String}
    (holds : stringObjectRep.holds memory text x) (small : measure text < Source.Model.bound) :
    ∃ result, stringWordModel offset drop memory [x] = some result ∧
      (externalUnion base
          (ContractLayer.Call [stringMeasureEntry name measure] ghost base)).externalCall
        (stringMeasureEntry name measure).external [x] memory base.emptyTrace result memory :=
  let ⟨result, model, rule⟩ := stringWord_model word holds small
  ⟨result, model, Or.inr (.entry (List.mem_singleton_self _) rfl rfl rule)⟩

/-! The contract rows of `lean_string_utf8_byte_size` and `lean_string_length`: the entries
`stringUtf8ByteSizeEntry` and `stringLengthEntry`, met by `stringWordModel` (`stringWord_model`),
for `String.utf8ByteSize` and `String.length` with `String.Internal.length` (one C function). -/
attribute [contract_row "lean_string_utf8_byte_size" stringWord_model String.utf8ByteSize]
  stringUtf8ByteSizeEntry

attribute [contract_row "lean_string_length" stringWord_model String.length
  String.Internal.length] stringLengthEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
