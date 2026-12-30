/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.String.ByteSize
import CertiLean.Contract.Certify.StringCall
import CertiLean.EndToEnd.Certify.ArrayCallLet
import CertiLean.Contract.String.Get
import CertiLean.Tactic.Axioms

section

/-!
# NON-VACUITY of the contracts of `lean_string_utf8_byte_size` and `lean_string_length`

From every memory, the model allocation of `"L∃∀N"` from a literal is a string object on which
the models `Contract.stringWordModel 8 1` (the size word) and `Contract.stringWordModel 24 0` (the
length word) return results, which the rules `Contract.StringMeasure String.utf8ByteSize` and
`Contract.StringMeasure String.length` admit with the memory unchanged
(`Contract.stringWord_model` at `Contract.stringSizeWord` and `Contract.stringLengthWord`).
-/

namespace CertiLeanTest.Header.StringByteSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim

/-- The models of `lean_string_utf8_byte_size` and `lean_string_length` answer on the fresh string
object of `"L∃∀N"`, at every memory it is allocated from, and the rules admit their answers with the
memory unchanged. -/
example (memory : Memory.State) :
    ∃ (stringMemory : Memory.State) (x size length : Value),
      stringRep.holds stringMemory "L∃∀N" x ∧
      Contract.stringWordModel 8 1 stringMemory [x] = some size ∧
      Contract.StringMeasure String.utf8ByteSize [x] stringMemory size stringMemory ∧
      Contract.stringWordModel 24 0 stringMemory [x] = some length ∧
      Contract.StringMeasure String.length [x] stringMemory length stringMemory := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory "L∃∀N"
  obtain ⟨-, stringMemory, -, -, fresh⟩ :=
    stringAllocationMemory_fresh argumentMemory (by decide)
  obtain ⟨holds, -⟩ := fresh
  obtain ⟨size, sizeModel, sizeRule⟩ :=
    Contract.stringWord_model Contract.stringSizeWord (stringRep_object holds) (by decide)
  obtain ⟨length, lengthModel, lengthRule⟩ :=
    Contract.stringWord_model Contract.stringLengthWord (stringRep_object holds) (by decide)
  exact ⟨stringMemory, _, size, length, holds, sizeModel, sizeRule, lengthModel, lengthRule⟩

end CertiLeanTest.Header.StringByteSize

end

section

/-!
# The external call step of `String.utf8ByteSize` at an extended runtime

The premise `strings` of `Tactic.Certify.StringCall.measureExternal_callRunAt` holds at the
tie `StringTie` itself, and its premise `includes` holds at every
runtime that extends a base runtime by the calls of the contract of `lean_string_utf8_byte_size`
(`ContractLayer.includesOf_union`), so the theorem applies there to every source step of
`String.utf8ByteSize` (`byteSize_measureStep`). The step holds on the string object of `"ab"`
allocated in the empty state, with the tagged 2, and the tie `StringTie` holds at the empty state
in every world and memory.
-/

namespace CertiLeanTest.Header.StringCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Certify.StringCall

/-- `measureExternal_callRunAt` at the runtime that extends `base` by the calls of
`Contract.stringUtf8ByteSizeEntry`, for every source step of `String.utf8ByteSize`. -/
example {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    (base : Runtime.Interface) (ghost : MpzGhost)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step :
      CertiLean.Source.Model.ArrayOp.Step .utf8ByteSize arguments state finalState result) :
    ExternalCallRunAt StringTie program
      (externalUnion base (ContractLayer.Call [Contract.stringUtf8ByteSizeEntry] ghost base))
      projectionIds Contract.stringUtf8ByteSizeEntry.external [] (fun _ => True) arguments state
      finalState result :=
  measureExternal_callRunAt id (ContractLayer.includesOf_union _ base ghost)
    (byteSize_measureStep step) trivial

/-- The step of `String.utf8ByteSize` on the string object of `"ab"` (`m_size = 3`: the two
bytes and the terminator) at address 0 of the state that allocates it: the tagged 2, the state
kept. -/
example : CertiLean.Source.Model.ArrayOp.Step .utf8ByteSize [.heap 0]
    (CertiLean.Runtime.State.empty.allocate (CertiLean.Runtime.HeapObject.initialString "ab")).1
    (CertiLean.Runtime.State.empty.allocate (CertiLean.Runtime.HeapObject.initialString "ab")).1
    (.tagged 2) :=
  ⟨0, _, 3, 3, 2, CertiLean.Runtime.stringRuntimeBytes "ab", rfl,
    CertiLean.Runtime.State.allocate_lookup _ _, rfl, by decide, rfl, rfl⟩

/-- The tie holds at the empty state, which has no object, in every world and every memory. -/
example (allocation : BlockAllocation) (memory : Memory.State) :
    StringTie allocation CertiLean.Runtime.State.empty memory := by
  intro address object size capacity length bytes found
  cases found

/-- The premise `notString` of `StringTie.allocate` and `StringTie.replaceObject` holds at the
array object of `lean_mk_empty_array_with_capacity`, of every capacity and list of elements. -/
example (capacity : Nat) (elements : List CertiLean.Runtime.Value) :
    ∀ size capacity' length bytes,
      (CertiLean.Source.Model.arrayObject capacity elements).payload ≠
        .string size capacity' length bytes := by
  intro size capacity' length bytes same
  cases same

/-- The tie of the array route, the array tie beside the string and thunk ties under a true
premise, keeps
the laws of `TieKeeps` at every identifiers, and it holds at the empty state in every world and
every memory. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (allocation : BlockAllocation)
    (memory : Memory.State) :
    TieKeeps projectionIds (CertiLean.Tactic.Certify.ArrayCall.RouteTie True) ∧
      CertiLean.Tactic.Certify.ArrayCall.RouteTie True allocation
        CertiLean.Runtime.State.empty memory :=
  ⟨CertiLean.Tactic.Certify.ArrayCall.RouteTie.keeps True projectionIds, by
    unfold CertiLean.Tactic.Certify.ArrayCall.RouteTie
    refine ⟨?_, ?_⟩
    · intro address object size capacity elements found
      cases found
    · intro _
      refine ⟨fun address object size capacity length bytes found => ?_,
        fun address object value closure found => ?_⟩ <;> cases found⟩

end CertiLeanTest.Header.StringCall

end

section

/-!
# NON-VACUITY of the contract of `lean_string_utf8_get`

* `utf8Get_fresh`: from every memory, the model allocation of `"L∃∀N"` from a literal is a
  string object on which the external `lean_string_utf8_get` of the runtime that extends every
  base runtime by the contract returns the code points of `'∃'` at byte 1, of `'∀'` at byte 4 and
  of the default character `'A'` at the end, byte 8, with the memory unchanged; the results come
  from the model implementation of the family (`Contract.stringRead_model`) through
  `Contract.StringRead.result_eq`.
* `utf8Get_inside`: at byte 2, inside the encoding of `'∃'`, the contract admits no call: a
  position the contract leaves out.
-/

namespace CertiLeanTest.Header.StringGet

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim

/-- The runtime that extends `base` by the contract of `lean_string_utf8_get` at `ghost`. -/
abbrev getRuntime (base : Runtime.Interface) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion base (ContractLayer.Call [Contract.stringUtf8GetEntry] ghost base)

/-- The external call of `lean_string_utf8_get` of `getRuntime base ghost` on `x` and
`lean_box(n)` returns the `uint32_t` `code` with the empty trace and the memory unchanged. -/
abbrev Gets (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State) (x : Value)
    (n : Nat) (code : UInt32) : Prop :=
  (getRuntime base ghost).externalCall Contract.stringUtf8GetEntry.external
    [x, .long (taggedWord n)] memory base.emptyTrace (.int code) memory

/-- **The contract answers on a fresh string object.** From every memory, the model allocation
of `"L∃∀N"` holds a string object on which `lean_string_utf8_get` returns `'∃'` (8707) at
byte 1, `'∀'` (8704) at byte 4 and `'A'` (65) at the end, at every base runtime and ghost. -/
theorem utf8Get_fresh (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State) :
    ∃ (stringMemory : Memory.State) (x : Value), stringRep.holds stringMemory "L∃∀N" x ∧
      Gets base ghost stringMemory x 1 8707 ∧ Gets base ghost stringMemory x 4 8704 ∧
      Gets base ghost stringMemory x 8 65 := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory "L∃∀N"
  obtain ⟨-, stringMemory, -, -, fresh⟩ :=
    stringAllocationMemory_fresh argumentMemory (by decide)
  obtain ⟨holds, -⟩ := fresh
  have gets (n : Nat) (fits : n < CertiLean.Source.Model.bound)
      (position : (⟨n⟩ : String.Pos.Raw).IsValid "L∃∀N" ∨ "L∃∀N".utf8ByteSize ≤ n) :
      Gets base ghost stringMemory (.pointer literal.nextBlock Offset.zero) n
        (String.Pos.Raw.get "L∃∀N" ⟨n⟩).val := by
    have reads := Contract.stringUtf8GetRead_of_position position
    obtain ⟨result, -, rule⟩ := Contract.stringRead_model _ (stringRep_object holds) fits reads
    obtain rfl := Option.some.inj ((Contract.StringRead.result_eq rule
      (stringRep_object holds) fits).symm.trans reads)
    exact Or.inr (.entry (List.mem_singleton_self _) rfl rfl rule)
  have first := gets 1 (by decide) (.inl (by decide))
  have second := gets 4 (by decide) (.inl (by decide))
  have last := gets 8 (by decide) (.inr (by decide))
  rw [show (String.Pos.Raw.get "L∃∀N" ⟨1⟩).val = 8707 by decide] at first
  rw [show (String.Pos.Raw.get "L∃∀N" ⟨4⟩).val = 8704 by decide] at second
  rw [show (String.Pos.Raw.get "L∃∀N" ⟨8⟩).val = 65 by decide] at last
  exact ⟨stringMemory, _, holds, first, second, last⟩

/-- **A position inside a character is outside the contract.** On a string object of
`"L∃∀N"`, the rule of `lean_string_utf8_get` admits no call at byte 2, the second byte of
`'∃'`. -/
theorem utf8Get_inside {memory finalMemory : Memory.State} {x result : Value}
    (holds : stringRep.holds memory "L∃∀N" x) :
    ¬ Contract.StringRead Contract.stringUtf8GetRead [x, .long (taggedWord 2)] memory result
      finalMemory := by
  intro call
  have reads := Contract.StringRead.result_eq call (stringRep_object holds) (by decide)
  have outside : ¬ ((⟨2⟩ : String.Pos.Raw).IsValid "L∃∀N" ∨ "L∃∀N".utf8ByteSize ≤ 2) := by
    decide
  rw [Contract.stringUtf8GetRead, ite_eq_right outside] at reads
  cases reads

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms utf8Get_fresh utf8Get_inside Contract.stringRead_model Contract.StringRead.result_eq
  Contract.stringUtf8GetRead_of_position

end CertiLeanTest.Header.StringGet

end
