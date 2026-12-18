/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.StringAppend

/-!
# The contract row of `lean_string_append`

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
