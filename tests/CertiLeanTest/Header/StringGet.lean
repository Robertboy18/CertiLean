/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.StringGet
import CertiLean.Tactic.Axioms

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
  rw [Contract.stringUtf8GetRead, if_neg outside] at reads
  cases reads

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms utf8Get_fresh utf8Get_inside Contract.stringRead_model Contract.StringRead.result_eq
  Contract.stringUtf8GetRead_of_position

end CertiLeanTest.Header.StringGet
