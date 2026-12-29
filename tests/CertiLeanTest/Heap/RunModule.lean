/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on a final `lean_dec` before a call of the module

`dropPair` takes an owned `Option (UInt32 × UInt32)` and two naturals and returns `pairOf a b`,
a function of its module. The `export` attribute turns off borrow inference, so Lean emits
`lean_dec(o)` before the call: `dec o 1 true false`, a nonpersistent decrement, which the counted
route does not take. The covered route (`Tactic.Certify.CoveredRoute`) takes the module: the body
of `pairOf` builds its pair with a constructor node (`CoveredRunReady.reference`), and the body of
`dropPair` releases its owned parameter and calls `pairOf` through the call table of the members.
The run-check route (`Tactic.Certify.RunCheck`) takes the calls of a module only where the covered
route does not take it (`RunCheck.memberCalls`), so it does not run here. `refines` is
`CoveredEntryRefines` at the projection identifiers of the inline-closure header, with a counted
signature of cost 0. The construction holds for every module whose bodies pass
`CoveredRoute.candidate`; `dropPair` is one example.

`dropTwice` calls `twice`, whose body increments its parameter and stores it twice: a net
increment, so the signature of `dropTwice` costs 1. `dropTwiceTwice` calls `twiceTwice`, which
calls `twice` and increments the result: the route costs the member callees first, so the
signature of `dropTwiceTwice` costs 2.

`dropPairNone` pairs the result of `pairOf a b` with `none`, a value that lowers to `lean_box(0)`.
The covered route takes it, so `refines` is `CoveredEntryRefines` at cost 0.

`dropReverse` calls `List.reverse`, a function of another module, which neither route takes, so it
stays rejected.

`pickPairNone` begins with `cases` on its optional parameter and builds, in each arm, the pair of
a `pairOf` call and `none`. The covered route takes the `cases` (`CoveredCasesEntryRefines`, from
headroom 0). The object-cases run check (`BodyProfile.checkRunCases`) comes after every other
route, so it does not run here. `headPair` is another body that the covered route takes: its arm
for a nonempty list projects the head of the list, increments it and releases the list before the
call of `pairOf` (`CoveredCasesEntryRefines`, from headroom 1).

`sumPair` begins with `cases` on a borrowed `Sum`, and its arms increment `a` and call `pairOf` or
build the pair: the covered route takes it as well (`CoveredCasesEntryRefines`, from headroom 1).

The object-cases run check is asked for a body that begins with `cases` and that no route before
it certifies, with or without a decrement. `refines` is then `TaggedArgumentsCountedRefines`, the
claim of `ArgumentsCountedRefines` from an entry frame that is `ConstructorsTagged` and from
arguments that are constructor values (`ObjectTagDiscriminant`). The construction holds for every
body of object `cases` whose arms pass the run check. `sumSwap` is one example: it begins with
`cases` on two borrowed `Sum`s and returns `(a, b)` or `(b, a)`, and no route but the object-cases
run check is a candidate for it, so no other route's flag selects the inline-closure header, whose
`Closing.Input.inlineClosure` the run check needs. The decision selects that header itself on the
pass of the run check with `cases`, and `refines` is `TaggedArgumentsCountedRefines` from headroom
0. Before that header choice it was rejected with a witness hole at its `cases`.
-/

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Heap.RunModule

/-- Builds a pair of naturals. -/
@[noinline] def pairOf (a b : Nat) : Nat × Nat := (a, b)

/-- Drops an owned optional pair and builds a pair with `pairOf`. -/
@[export certilean_test_drop_pair]
def dropPair (_o : Option (UInt32 × UInt32)) (a b : Nat) : Nat × Nat := pairOf a b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairOf
#assert_axioms pairOf.certified.refines
#assert_axioms pairOf.certified.total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropPair

/-- The impure body of `dropPair` starts with `dec o 1 true false none`, the `lean_dec` of its
owned parameter, before the call of `pairOf`. -/
example : ∃ objectId rest, dropPair.certified.code = .dec objectId 1 true false none rest :=
  ⟨_, _, rfl⟩

/-- `refines` of `dropPair` is the covered claim `CoveredEntryRefines` at cost 0. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature dropPair.certified.input.programCertificate
        (dropPair.certified.input.headerProgram dropPair.certified.inline_closure)
        (dropPair.certified.input.headerRuntime dropPair.certified.inline_closure)),
    signature.cost = 0 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        dropPair.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := dropPair.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- Builds a pair of one natural twice. -/
@[noinline] def twice (a : Nat) : Nat × Nat := (a, a)

/-- Drops an owned optional pair and builds a pair with `twice`. -/
@[export certilean_test_drop_twice]
def dropTwice (_o : Option (UInt32 × UInt32)) (a : Nat) : Nat × Nat := twice a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twice
#assert_axioms twice.certified.refines twice.certified.total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropTwice

/-- `refines` of `dropTwice` is the covered claim `CoveredEntryRefines` at cost 1: `twice`
increments its parameter. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature dropTwice.certified.input.programCertificate
        (dropTwice.certified.input.headerProgram dropTwice.certified.inline_closure)
        (dropTwice.certified.input.headerRuntime dropTwice.certified.inline_closure)),
    signature.cost = 1 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        dropTwice.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := dropTwice.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- Builds a pair of the pair `twice a` twice. -/
@[noinline] def twiceTwice (a : Nat) : (Nat × Nat) × (Nat × Nat) := (twice a, twice a)

/-- Drops an owned optional pair and calls `twiceTwice`. -/
@[export certilean_test_drop_twice_twice]
def dropTwiceTwice (_o : Option (UInt32 × UInt32)) (a : Nat) : (Nat × Nat) × (Nat × Nat) :=
  twiceTwice a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twiceTwice

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropTwiceTwice

/-- `refines` of `dropTwiceTwice` is the covered claim `CoveredEntryRefines` at cost 2:
`twice` increments its parameter and `twiceTwice` the result of `twice`. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature dropTwiceTwice.certified.input.programCertificate
        (dropTwiceTwice.certified.input.headerProgram dropTwiceTwice.certified.inline_closure)
        (dropTwiceTwice.certified.input.headerRuntime dropTwiceTwice.certified.inline_closure)),
    signature.cost = 2 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        dropTwiceTwice.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := dropTwiceTwice.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- Drops an owned optional pair and pairs `pairOf a b` with `none`. -/
@[export certilean_test_drop_pair_none]
def dropPairNone (_o : Option (UInt32 × UInt32)) (a b : Nat) : (Nat × Nat) × Option Nat :=
  (pairOf a b, none)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropPairNone

/-- `refines` of `dropPairNone` is the covered claim `CoveredEntryRefines` at cost 0. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature dropPairNone.certified.input.programCertificate
        (dropPairNone.certified.input.headerProgram dropPairNone.certified.inline_closure)
        (dropPairNone.certified.input.headerRuntime dropPairNone.certified.inline_closure)),
    signature.cost = 0 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        dropPairNone.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := dropPairNone.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- Drops an owned optional pair and reverses a list. -/
@[export certilean_test_drop_reverse]
def dropReverse (_o : Option (UInt32 × UInt32)) (l : List Nat) : List Nat := l.reverse

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.RunModule.dropReverse (witness rc (hole), without node checks): let _x.3 := List.reverse._redArg l.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean dropReverse

/-- Pairs `pairOf a b` with `none`, in the order that an optional value picks. -/
def pickPairNone (o : Option Nat) (a b : Nat) : (Nat × Nat) × Option Nat :=
  match o with
  | some _ => (pairOf a b, none)
  | none => (pairOf b a, none)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickPairNone

/-- `refines` of `pickPairNone` is `CoveredCasesEntryRefines` at the program and the runtime of the
inline-closure header, from headroom 0. -/
example :=
  (pickPairNone.certified.refines :
    CoveredCasesEntryRefines
      (pickPairNone.certified.input.headerProgram pickPairNone.certified.inline_closure)
      (pickPairNone.certified.input.headerRuntime pickPairNone.certified.inline_closure)
      Program.GeneratedMainInlineHeader.identifiers.projection _ _
      pickPairNone.certified.input.declaration pickPairNone.certified.input.function 0)

/-- `pairOf` of the head of a list and `a`, or of `a` twice for the empty list. -/
def headPair (xs : List Nat) (a : Nat) : Nat × Nat :=
  match xs with
  | x :: _ => pairOf x a
  | [] => pairOf a a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headPair

/-- `refines` of `headPair` is `CoveredCasesEntryRefines` from headroom 1: the arm for a nonempty
list increments the head. -/
example :=
  (headPair.certified.refines :
    CoveredCasesEntryRefines
      (headPair.certified.input.headerProgram headPair.certified.inline_closure)
      (headPair.certified.input.headerRuntime headPair.certified.inline_closure)
      Program.GeneratedMainInlineHeader.identifiers.projection _ _
      headPair.certified.input.declaration headPair.certified.input.function 1)

/-- `pairOf a a` for a left value and the pair `(a, a)` for a right one: the `cases` is on a
borrowed parameter, and each arm increments `a`. -/
def sumPair (s : Sum Nat Nat) (a : Nat) : Nat × Nat :=
  match s with
  | .inl _ => pairOf a a
  | .inr _ => (a, a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumPair

/-- `refines` of `sumPair` is `CoveredCasesEntryRefines` at the program and the runtime of the
inline-closure header, from headroom 1: each arm increments `a`. -/
example :=
  (sumPair.certified.refines :
    CoveredCasesEntryRefines
      (sumPair.certified.input.headerProgram sumPair.certified.inline_closure)
      (sumPair.certified.input.headerRuntime sumPair.certified.inline_closure)
      Program.GeneratedMainInlineHeader.identifiers.projection _ _
      sumPair.certified.input.declaration sumPair.certified.input.function 1)

/-- `(a, b)` when both values are left ones and `(b, a)` otherwise: two `cases` on borrowed
parameters, and arms that store the owned `a` and `b` into a pair. -/
def sumSwap (s t : Sum Nat Nat) (a b : Nat) : Nat × Nat :=
  match s, t with
  | .inl _, .inl _ => (a, b)
  | _, _ => (b, a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumSwap

/-- `refines` of `sumSwap` is `TaggedArgumentsCountedRefines` at the program and the runtime of the
inline-closure header, at the primitives with the partial applications of its module (it calls no
function of the module), from headroom 0 to 0. -/
example :=
  (sumSwap.certified.refines :
    TaggedArgumentsCountedRefines
      (Closing.Input.headerProgram sumSwap.certified.input sumSwap.certified.inline_closure)
      (Closing.Input.headerRuntime sumSwap.certified.input sumSwap.certified.inline_closure)
      _ (CertiLean.Source.Model.prims.withPartialApply _) sumSwap.certified.function
      sumSwap.certified.declaration sumSwap.certified.code 0 0)

end CertiLeanTest.Heap.RunModule
