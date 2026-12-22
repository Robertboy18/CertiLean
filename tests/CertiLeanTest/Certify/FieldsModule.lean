/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Modules that pass projected fields of their parameters to calls of the module

A body with drops that projects a field of a constructor parameter into a local and passes that
local to a call of a member of its module fails `countedBigLetsModule`: the projected local is
neither a fresh `let` nor a big number by its value. The contract module route takes such a
module when every body passes `ContractLine.checkCountedWith true [] []` and the module passes
`deepSetsModule` at the lists of locals and depths that `deepSetsOf` computes and at
`bigResultNames` (`ContractModule.candidate`). Its claim is
`EndToEnd.HeaderDeepSetsModuleCallRefines` at the inline-closure header (the bodies project),
from `Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked`, and
`EndToEnd.HeaderDeepSetsNatArithModuleCallRefines` when a body calls the Nat arithmetic of
`lean.h`, from `Closing.Input.CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked`.
Their callers enter, at the parameters of a depth in the list of the entry, with big numbers at
depth 0 and with constructor objects whose heap fields have the depth one less at the other
depths (`deepSetsArguments`).

`secondZeroLeast` passes the second field of its borrowed pair to `pickOwned`, the result to
`isZeroNat`, and releases that result; `firstSuccZero` adds one to the result of `pickOwned`
before the call of `isZeroNat` (the Nat arithmetic). `secondZeroFirst` passes its pair to the
member `firstZero`, which projects it, beside the projected field: the lists put the pair at
depth 1 only, not at depth 0. They are examples of the route, which takes
every module that passes these checks. `pickBorrowedFirst` drops nothing: the counted contract
module route takes it (`HeaderCountedContractModuleCallRefines`).

`innerFirstZero` projects a field of a projected field: the lists put the local of the inner
pair at depth 1 and the parameter at depth 2.
(`TaggedPair` has two fields: a structure with one field is that field at run time.)
-/

namespace CertiLean.Tactic.FieldsModuleTests

open CertiLean.EndToEnd

/-- Two naturals. -/
structure NatPair where
  /-- The first natural. -/
  first : Nat
  /-- The second natural. -/
  second : Nat

/-- The smaller of two naturals in a function of its own. -/
@[noinline] def pickOwned (m n : Nat) : Nat := if m ≤ n then m else n

/-- Whether a natural is zero, in a function of its own. -/
@[noinline] def isZeroNat (n : Nat) : Bool := n == 0

/-- Whether the smaller of the second field of a borrowed pair and `m` is zero and `n` is zero. -/
def secondZeroLeast (p : @& NatPair) (m n : Nat) : Bool :=
  isZeroNat (pickOwned p.second m) && n == 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean secondZeroLeast

/-- The claim of `secondZeroLeast` at its module `[secondZeroLeast, pickOwned, isZeroNat]` and
lists of locals and depths (those of `deepSetsOf`, which the claim states), from a big number at
`m` and a pair with big numbers in its fields at `p`. -/
example : ∃ sets, HeaderDeepSetsModuleCallRefines secondZeroLeast.certified.program
    (List.map Closing.Input.declaration
      [secondZeroLeast.certified.input,
        secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
        secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input])
    sets secondZeroLeast.certified.function secondZeroLeast.certified.declaration
    secondZeroLeast.certified.code :=
  ⟨_, secondZeroLeast.certified.refines⟩

/-- `refines_reached` of `secondZeroLeast`: the run from every memory reached from the initial
memory of the program by emitted closure placements, from the arguments of its parameters that are
not void, with no premise on the arguments or the memory (`CountedReachedRuns.of_released`). -/
example : ∃ runtime projectionIds,
    CountedReachedRuns secondZeroLeast.certified.program runtime projectionIds
      ((releasedPrimitives false).closeCalls
        (List.map Closing.Input.declaration
          [secondZeroLeast.certified.input,
            secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
            secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input]))
      (CompCert.V318.Concrete.Runtime.nonvoidEntries
        secondZeroLeast.certified.declaration.params.toList)
      secondZeroLeast.certified.function secondZeroLeast.certified.declaration
      secondZeroLeast.certified.code (fun _ _ => True) :=
  ⟨_, _, secondZeroLeast.certified.refines_reached⟩

/-- The claim `refines` of `secondZeroLeast`, under the deep sets of its arguments and at every heap,
read at the reached memories (`CountedReachedRuns.of_fields`). -/
example : ∃ runtime projectionIds deep,
    CountedReachedRuns secondZeroLeast.certified.program runtime projectionIds
      (Source.Model.prims.closeCalls
        (List.map Closing.Input.declaration
          [secondZeroLeast.certified.input,
            secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
            secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input]))
      (CompCert.V318.Concrete.Runtime.nonvoidEntries
        secondZeroLeast.certified.declaration.params.toList)
      secondZeroLeast.certified.function secondZeroLeast.certified.declaration
      secondZeroLeast.certified.code
      (CompCert.V318.Concrete.Runtime.deepSetsArguments
        (List.map Closing.Input.declaration
          [secondZeroLeast.certified.input,
            secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
            secondZeroLeast.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input])
        deep secondZeroLeast.certified.declaration.name) := by
    have refines := secondZeroLeast.certified.refines
    unfold HeaderDeepSetsModuleCallRefines at refines
    exact ⟨_, _, _, .of_fields refines⟩

/-- The smaller of the first field of a borrowed pair and `n`, by a call of `pickOwned` on the
projected field. -/
def pickBorrowedFirst (p : @& NatPair) (n : Nat) : Nat := pickOwned p.first n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickBorrowedFirst

/-- The claim of `pickBorrowedFirst` at its module: its body drops nothing, so it is the claim of
the counted contract module route. -/
example : HeaderCountedContractModuleCallRefines pickBorrowedFirst.certified.program
    (List.map Closing.Input.declaration
      [pickBorrowedFirst.certified.input,
        pickBorrowedFirst.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input])
    pickBorrowedFirst.certified.function pickBorrowedFirst.certified.declaration
    pickBorrowedFirst.certified.code :=
  pickBorrowedFirst.certified.refines

/-- Whether the first field of a borrowed pair is zero, in a function of its own. -/
@[noinline] def firstZero (p : @& NatPair) : Bool := p.first == 0

/-- Whether the smaller of the second field of a borrowed pair and `m` is zero and the first field
is zero: the body passes the pair itself to `firstZero` beside its projected field. -/
def secondZeroFirst (p : @& NatPair) (m : Nat) : Bool :=
  isZeroNat (pickOwned p.second m) && firstZero p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean secondZeroFirst

/-- The claim of `secondZeroFirst` at its module `[secondZeroFirst, pickOwned, isZeroNat,
firstZero]`, from a big number at `m` and a pair with big numbers in its fields at `p`. -/
example : ∃ sets, HeaderDeepSetsModuleCallRefines secondZeroFirst.certified.program
    (List.map Closing.Input.declaration
      [secondZeroFirst.certified.input,
        secondZeroFirst.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
        secondZeroFirst.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input,
        secondZeroFirst.certified.callee.CertiLean.Tactic.FieldsModuleTests.firstZero.input])
    sets secondZeroFirst.certified.function secondZeroFirst.certified.declaration
    secondZeroFirst.certified.code :=
  ⟨_, secondZeroFirst.certified.refines⟩

/-- Whether the successor of the smaller of the first field of a borrowed pair and `m` is zero:
the Nat arithmetic beside a projected field. -/
def firstSuccZero (p : @& NatPair) (m : Nat) : Bool := isZeroNat (pickOwned p.first m + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstSuccZero

/-- The claim of `firstSuccZero` at its module `[firstSuccZero, pickOwned, isZeroNat]`: the claim
with the Nat arithmetic of `lean.h`, from a big number at `m` and a pair with big numbers in its
fields at `p`. -/
example : ∃ sets, HeaderDeepSetsNatArithModuleCallRefines firstSuccZero.certified.program
    (List.map Closing.Input.declaration
      [firstSuccZero.certified.input,
        firstSuccZero.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
        firstSuccZero.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input])
    sets firstSuccZero.certified.function firstSuccZero.certified.declaration
    firstSuccZero.certified.code :=
  ⟨_, firstSuccZero.certified.refines⟩

/-- A pair and a natural. -/
structure TaggedPair where
  /-- The pair. -/
  inner : NatPair
  /-- The natural. -/
  tag : Nat

/-- Whether the smaller of the first field of the pair in a borrowed `TaggedPair` and `m` is zero:
the body projects a field of a projected field. -/
def innerFirstZero (q : @& TaggedPair) (m : Nat) : Bool := isZeroNat (pickOwned q.inner.first m)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean innerFirstZero

/-- The claim of `innerFirstZero` at its module `[innerFirstZero, pickOwned, isZeroNat]`, from a
big number at `m` and, at `q`, an object whose first field is a pair with big numbers in its
fields. -/
example : ∃ sets, HeaderDeepSetsModuleCallRefines innerFirstZero.certified.program
    (List.map Closing.Input.declaration
      [innerFirstZero.certified.input,
        innerFirstZero.certified.callee.CertiLean.Tactic.FieldsModuleTests.pickOwned.input,
        innerFirstZero.certified.callee.CertiLean.Tactic.FieldsModuleTests.isZeroNat.input])
    sets innerFirstZero.certified.function innerFirstZero.certified.declaration
    innerFirstZero.certified.code :=
  ⟨_, innerFirstZero.certified.refines⟩

end CertiLean.Tactic.FieldsModuleTests
