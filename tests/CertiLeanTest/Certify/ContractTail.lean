/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Self calls in tail position after comparisons of the contract registry

`allLt5` has an object `cases` on its list parameter, compares the head with `5` by `Nat.decLt`, a
comparison of the contract registry (`CallResultType.contractNames`) whose C function reads memory
(`MpzTied`), and calls itself on the tail in tail position, in an arm of the `cases` on the result.
The search of the shaped route without call targets leaves its hole at the comparison, so neither
the shaped route nor the self tail module route takes it. The contract route at the
inline-closure header takes it with the comparisons as call targets
(`Tactic.Certify.ContractShaped`): `f.certified.refines` is
`EndToEnd.HeaderContractShapedCallRefines`, from
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked`, which holds for every
program; `allLt5` is one example.

`eqList` compares two lists element by element: it has a `cases` on its second parameter too, with
the constructors of the first, so the route gives the second parameter and its tail the tree shape
as well, and the same claim holds.

`boundOk` has no self call: its `cases` is on an `Option`, and its arm compares the field with the
second parameter by `Nat.decLe`. The other routes leave it, and the contract route takes it with
the same claim. `boundNext` adds `1` to the parameter first, by `Nat.add`, which is no comparison of
the contract registry: the contract route rejects it, and the counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, certifies it.

`lt5Units` and `eqUnits` make the same comparisons on borrowed lists, and one of their self calls
is not in tail position. The route searches them with the declaration's own name as the first call
target, so that call is a `call` of the declaration's own function, over the function map of the
module of the input alone (`Closing.Input.contractModuleFunctions`): `f.certified.refines` is
`EndToEnd.HeaderContractShapedCallRefines`, from
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member`, which holds for every
program.

`lt5Prefix` and `eqPrefix` have no self call in tail position: their only self call is not in tail
position, and the same search with no hole gives the same claim. `lt5Length` adds `1` to the
result of its self call by `Nat.add`, which is no comparison of the contract registry: the contract
route rejects it, and the counted route certifies it.

`countLt5` and `countEq` make the same comparisons and the same calls, but add `1` to the result of
the call by `UInt32.add`, which is no comparison of the contract registry, so the contract route
rejects both. The counted route certifies both functions.
-/

namespace CertiLeanTest.Certify.ContractTail

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- Whether every element of a list of `Nat` is below `5`: its self call in tail position is in an
arm of a `cases` on the comparison `x < 5`, a call of `Nat.decLt`. -/
def allLt5 : List Nat → Bool
  | [] => true
  | x :: xs => bif x < 5 then allLt5 xs else false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allLt5

example := (allLt5.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (allLt5.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

/-- Whether two lists of `Nat` are equal, element by element: the `cases` on the second list is in
an arm of the `cases` on the first. -/
def eqList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => bif x == y then eqList xs ys else false
  | _, _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eqList

example := (eqList.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (eqList.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

open CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap in
/-- The old type table supplies all the recursive field conditions. -/
example : type_of% @eqList.certified.typed_reached_assumed :=
  CountedReachedRuns.mono eqList.certified.refines_fields fun _ _ represent =>
    EntrySwitch.TreeFields.original (ParametersOfTypes.shaped eqList.certified.types_covers
      (ArgumentsRepresent.ofTypes_iff.mpr represent))

/-- Whether a value is at most an optional bound: no self call, a `cases` on an `Option` and a call
of `Nat.decLe` in its arm. -/
def boundOk : Option Nat → Nat → Bool
  | none, _ => true
  | some y, x => x ≤ y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boundOk

example :=
  (boundOk.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (boundOk.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

/-- No tag check is needed on the Nat argument. -/
example : type_of% @boundOk.certified.typed_reached_assumed :=
  CertiLean.EndToEnd.CountedReachedRuns.mono boundOk.certified.refines_header (fun _ _ _ => trivial)

/-- Whether the successor of a value is at most an optional bound: the arm adds `1` by `Nat.add`
before the comparison. -/
def boundNext : Option Nat → Nat → Bool
  | none, _ => true
  | some y, x => x + 1 ≤ y

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractTail.boundNext (witness cases [value (leaf), value (value (hole))], without node checks): let _x.6 := Nat.add x.2 _uniq.5; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member CertiLeanTest.Certify.ContractTail.boundNext has holes under the contract profile with node checks: cases on x.1 : tobj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run -/
#guard_msgs (drop warning, all) in
certilean_before_passes boundNext

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boundNext

example :=
  (boundNext.certified.refines : CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- One unit per element of a borrowed list of `Nat` below `5`: after the same comparison, one self
call is not in tail position. -/
def lt5Units (xs : @& List Nat) : List Unit :=
  match xs with
  | [] => []
  | x :: xs => bif x < 5 then () :: lt5Units xs else lt5Units xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lt5Units

example :=
  (lt5Units.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (lt5Units.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

/-- One unit per position where two borrowed lists of `Nat` have equal elements: one self call is
not in tail position. -/
def eqUnits (xs ys : @& List Nat) : List Unit :=
  match xs, ys with
  | x :: xs, y :: ys => bif x == y then () :: eqUnits xs ys else eqUnits xs ys
  | _, _ => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eqUnits

example :=
  (eqUnits.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (eqUnits.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

/-- One unit per element of the longest prefix of a borrowed list of `Nat` below `5`: the self call
is not in tail position, and there is no self call in tail position. -/
def lt5Prefix (xs : @& List Nat) : List Unit :=
  match xs with
  | [] => []
  | x :: xs => bif x < 5 then () :: lt5Prefix xs else []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lt5Prefix

example :=
  (lt5Prefix.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (lt5Prefix.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

/-- One unit per position of the longest common prefix of two borrowed lists of `Nat`: the self
call is not in tail position, and there is no self call in tail position. -/
def eqPrefix (xs ys : @& List Nat) : List Unit :=
  match xs, ys with
  | x :: xs, y :: ys => bif x == y then () :: eqPrefix xs ys else []
  | _, _ => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eqPrefix

example :=
  (eqPrefix.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

example :=
  (eqPrefix.certified.typed : CertiLean.EndToEnd.HeaderContractTypedCallRefines _ _ _ _ _ _)

/-- The length of the longest prefix of a borrowed list of `Nat` below `5`: the arm adds `1` to the
result of the self call by `Nat.add`. -/
def lt5Length (xs : @& List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => bif x < 5 then lt5Length xs + 1 else 0

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractTail.lt5Length (witness cases [value (leaf), value (value (value (hole)))], without node checks): let _x.6 := Nat.decLt _uniq.3 _uniq.5; the hole calls `Nat.decLt`, a comparison of the contract registry (`CallResultType.contractNames`): the lowered unit defines `lean_nat_dec_lt` (`ToClight.natCompareBodies`), but it has a call run only under the memory-reading invariant (`MpzTied`, `ClightCallRunAt`), and the contract route of the validator takes only bodies that pass `ContractLine.check` (lets of erased values, projections, literals other than strings and `Nat` literals at or above `2 ^ 63`, full applications of names that no declaration of the module has, constructors and the boxes of `UInt8`, `UInt16` and `UInt32`; persistent increments, byte cases lowered to an `if` or a `switch`, `return`s and `unreachable`s) or, in a body without a header comparison, cell read, `Nat` to `Int` call or `Int` arithmetic node, `ContractLine.checkCounted` (the same with increments of any count and scalar setters), which this body does not; the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation -/
#guard_msgs (drop warning, all) in
certilean_before_passes lt5Length

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lt5Length

example :=
  (lt5Length.certified.refines : CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- The number of elements of a list of `Nat` below `5`: after the same comparison, a self call is
not in tail position, and the arm adds `1` to its result. -/
def countLt5 : List Nat → UInt32
  | [] => 0
  | x :: xs => bif x < 5 then countLt5 xs + 1 else countLt5 xs

/-- error: certilean: G (residual): callee: the self tail module route does not take the module of CertiLeanTest.Certify.ContractTail.countLt5, which has a self call in tail position: a body under a hole of the witness cases [value (leaf), value (value (value (hole)))] is not a self call in tail position that the emitter writes in place with the parameters assigned in order (`selfTailCheck`) or through temporaries (`selfTailBufferedCheck`) -/
#guard_msgs (drop warning, all) in
certilean_before_passes countLt5

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countLt5

example :=
  (countLt5.certified.refines : CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := Contract.registry))

/-- The number of positions where two lists of `Nat` have equal elements: a self call is not in
tail position. -/
def countEq : List Nat → List Nat → UInt32
  | x :: xs, y :: ys => bif x == y then countEq xs ys + 1 else countEq xs ys
  | _, _ => 0

/-- error: certilean: G (residual): callee: the self tail module route does not take the module of CertiLeanTest.Certify.ContractTail.countEq, which has a self call in tail position: a body under a hole of the witness cases [cases [value (value (value (value (hole)))), value (leaf)], value (leaf)] is not a self call in tail position that the emitter writes in place with the parameters assigned in order (`selfTailCheck`) or through temporaries (`selfTailBufferedCheck`) -/
#guard_msgs (drop warning, all) in
certilean_before_passes countEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countEq
example := (countEq.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := Contract.registry))

/-- Read `curr` into `prev` before overwriting `curr` with the next element.
The emitter makes these assignments in order without a temporary. -/
def penultimate (prev curr : Nat) : List Nat → Nat
  | [] => prev
  | x :: xs => penultimate curr x xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean penultimate

end CertiLeanTest.Certify.ContractTail
