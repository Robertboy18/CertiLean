/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Calls

/-!
# The contract module route at the reads of the `Array` table, over header rows

The contract module route at the reads of the `Array` table
(`Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked`) takes
modules whose bodies call functions of the header rows of `lean.h` (such as `lean_usize_dec_eq`
and `lean_usize_add`) and modules without count steps: the theorem holds over every list of links
that names no operation of the table (`Closing.Input.notLinked_of_all`, decided by the kernel) and
at every value of `drops`. Before, the route took only modules with count steps and without
header rows, and a loop over an array whose bodies compare its elements stopped at the open
residual of the body validator (`G (residual)`, hole `let _x.14 := Array.size ◾ xs.12`).

* `anyBig` tests whether some element is greater than three: the wrapper compares the size with
  zero and converts it to a `USize`, and the loop of `Array.any` reads each element
  (`Array.ugetBorrowed`), compares it (`Nat.decLt`), steps the index (`lean_usize_add`) and calls
  itself in tail position.

* `countFrom` and `countU` are definitions alone that compare an index with the size
  (`Array.size`, `lean_array_get_size`; `Array.usize`, `lean_array_size`) and call themselves in
  tail position. The route takes them at `tails = true`. Before, the guard of the self tail
  calls (`ContractModule.tailModule`) took no module of one definition whose body calls the
  `Array` table, and both stopped at `G (residual)` with the error of the self tail module route.

They are examples; the theorem holds for every module the route takes.
-/

namespace CertiLeanTest.Certify.ContractArrayLinked

open CertiLeanTest.Certify.Calls (verdictOf)

/-- Whether some element of `xs` is greater than three. -/
def anyBig (xs : Array Nat) : Bool := xs.any (· > 3)

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayLinked.anyBig.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``anyBig

/-- Counts from `i` up to the size of `xs`, with a self call in tail position. -/
def countFrom (xs : Array Nat) (i acc : Nat) : Nat :=
  if i < xs.size then countFrom xs (i + 1) (acc + 1) else acc
termination_by xs.size - i

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayLinked.countFrom.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``countFrom

/-- Counts a `USize` index up to the unboxed size of `xs`, with fuel and a self call in tail
position. -/
def countU (xs : Array Nat) (i : USize) : Nat → Nat → Nat
  | 0, acc => acc
  | f + 1, acc => if i < xs.usize then countU xs (i + 1) f (acc + 1) else acc

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayLinked.countU.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``countU

end CertiLeanTest.Certify.ContractArrayLinked
