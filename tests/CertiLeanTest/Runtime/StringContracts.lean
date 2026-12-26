/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.String.Append
import CertiLean.Contract.String.Hash
import CertiLean.Contract.String.Set

/-! # String contracts for append, hashing and character replacement -/

/-!
## The contract row of `lean_string_append`

* The contract row of `String.append` gives `Contract.stringAppendEntry` alone.
* `appended_rep`: every call that the rule of `lean_string_append` admits returns a string object
  of the two strings in order, from `Contract.StringAppendInPlace.result_rep`.
-/

namespace CertiLeanTest.Runtime.StringAppend

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim (stringRep)

example : contract_rows% [String.append] = [Contract.stringAppendEntry] := rfl

/-- **An admitted append represents the joined string.** If `s1` represents `left` and `s2`
represents `right`, the result of every call that `Contract.StringAppendInPlace` admits represents
`left ++ right` in the final memory. -/
theorem appended_rep {memory finalMemory : Memory.State} {x y result : Value} {left right : String}
    (call : Contract.StringAppendInPlace [x, y] memory result finalMemory)
    (holdsLeft : stringRep.holds memory left x) (holdsRight : stringRep.holds memory right y) :
    stringRep.holds finalMemory (left ++ right) result := by
  obtain ⟨_, _, left', right', arguments, -, holdsLeft', holdsRight', -, holds, -⟩ :=
    call.result_rep
  simp only [List.cons.injEq, and_true] at arguments
  obtain ⟨rfl, rfl⟩ := arguments
  obtain rfl := stringRep.functional _ _ _ _ holdsLeft holdsLeft'
  obtain rfl := stringRep.functional _ _ _ _ holdsRight holdsRight'
  exact holds

end CertiLeanTest.Runtime.StringAppend

/-!
## An admitted call of `lean_string_hash`

From every memory, the model allocation of `"héllo ∀"` from a literal is a string object on which
the model `Contract.stringHashModel` returns the C `uint64_t` `13126460605370913763`, the value of
`ToClight.stringHash "héllo ∀"` (and of `String.hash "héllo ∀"` in the interpreter,
`CertiLeanTest.Program.NameHash`), which the rule `Contract.StringHash` admits with the memory
unchanged, and the external call of the contract (`Contract.externalCall_stringHash`) returns it
at every runtime extended by the entry. The row of `String.hash` is the entry.
-/

namespace CertiLeanTest.Runtime.StringHash

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim

/-- The model of `lean_string_hash` answers `13126460605370913763` on the fresh string object of
`"héllo ∀"`, at every memory it is allocated from; the rule admits the answer, and so does the
external call at every runtime extended by the entry. -/
example (memory : Memory.State) (base : Runtime.Interface) (ghost : MpzGhost) :
    ∃ (stringMemory : Memory.State) (x : Value),
      stringRep.holds stringMemory "héllo ∀" x ∧
      Contract.stringHashModel stringMemory [x] = some (.long 13126460605370913763) ∧
      Contract.StringHash [x] stringMemory (.long 13126460605370913763) stringMemory ∧
      (externalUnion base (ContractLayer.Call [Contract.stringHashEntry] ghost base)).externalCall
        Contract.stringHashEntry.external [x] stringMemory base.emptyTrace
        (.long 13126460605370913763) stringMemory := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory "héllo ∀"
  obtain ⟨-, stringMemory, -, -, fresh⟩ :=
    stringAllocationMemory_fresh argumentMemory (by decide)
  obtain ⟨holds, -⟩ := fresh
  have value : CertiLean.EmitC.ToClight.stringHash "héllo ∀" = 13126460605370913763 := by
    decide +kernel
  have model := Contract.stringHashModel_eq (stringRep_object holds)
  obtain ⟨result, model', call⟩ := Contract.externalCall_stringHash base ghost (stringRep_object holds)
  rw [model, Option.some.injEq] at model'
  subst model'
  rw [value] at model call
  exact ⟨stringMemory, _, holds, model, ⟨_, _, rfl, stringRep_object holds, by rw [value], rfl⟩, call⟩

/-- The contract row of `String.hash` is `Contract.stringHashEntry`. -/
example : contract_rows% [String.hash] = [Contract.stringHashEntry] := rfl

end CertiLeanTest.Runtime.StringHash

/-!
## The contract row of `lean_string_utf8_set`

The contract row of `String.Pos.Raw.set` gives `Contract.stringUtf8SetEntry` alone.
-/

namespace CertiLeanTest.Runtime.StringSet

open CertiLean.CompCert.V318.Concrete.Runtime

example : contract_rows% [String.Pos.Raw.set] = [Contract.stringUtf8SetEntry] := rfl

end CertiLeanTest.Runtime.StringSet
