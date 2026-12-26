/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Modules that release an owned object of any kind

The contract module route takes a module whose bodies release an owned object that is no number
(`Tactic.Certify.ReleasedRoute`): `f.certified.released` is
`EndToEnd.ReleasedModuleCallRefines`, or `EndToEnd.HeaderReleasedModuleCallRefines` at the
inline-closure header, whose tie is on the caller's heap (`ReleasedTie`), and
`f.certified.refines_reached` holds at every reached memory with no premise on the arguments.
`f.certified.refines` is the claim under big arguments when the route has one, and the claim with
releases otherwise.

* `copies` builds a list of copies of `x : List Nat` and releases `x` when the count is zero;
* `keepShort` releases one of two lists after a comparison and calls `copies`;
* `eitherCopies` releases the result of one of two calls of `copies`;
* `sizeOr` drops an array and a list after `Array.size`, over the calls of the `Array` table;
* `sizeEither` releases the result of a call there.

`ReleasedTie` allows objects of every kind and count. The claims of `sizeOr` and `sizeEither` cover
lists and arrays that are freed with their elements, and they say nothing of a run that makes the last
release of a task, a promise or an event-loop handle. The reached heaps hold only constructor objects
and closures.

They are examples of the route; the theorem holds for every module whose bodies pass the kernel
checks. `ReleasedTie` is satisfiable: it holds at every reached memory, the initial memory of the
program among them.
-/

namespace CertiLeanTest.Certify.ReleasedModule

open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (ReleasedTie)

/-- The tie of the released objects holds at every reached memory. -/
example {program code allocation state memory}
    (reached : ClosureEntryReached program code allocation state memory) :
    ReleasedTie allocation state memory :=
  reached.releasedTie

/-- `n` copies of the list `x` in front of `acc`. -/
def copies (x : List Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | n + 1, acc => copies x n (x :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean copies

example := (copies.certified.released : ReleasedModuleCallRefines false _ _ _ _ _)

/-- `copies` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns copies.certified.program runtime projectionIds model view
      copies.certified.function copies.certified.declaration copies.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, copies.certified.refines_reached⟩

/-- Two copies of the first list when `n` is below 3, the second list otherwise. -/
def keepShort (n : Nat) (x y : List Nat) : List (List Nat) :=
  if n < 3 then copies x 2 [] else [y]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepShort

example := (keepShort.certified.released : ReleasedModuleCallRefines false _ _ _ _ _)

/-- One of two lists of copies of `x`: the body releases the other. -/
def eitherCopies (n : Nat) (x : List Nat) : List (List Nat) :=
  let few := copies x 2 []
  let many := copies x n []
  if n < 3 then few else many

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eitherCopies

example := (eitherCopies.certified.released : ReleasedModuleCallRefines false _ _ _ _ _)

/-- `x` in a list when the array is empty, `acc` otherwise. -/
def sizeOr (values : Array Nat) (x : List Nat) (acc : List (List Nat)) : List (List Nat) :=
  if values.size = 0 then x :: acc else acc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeOr

example := (sizeOr.certified.released : ReleasedModuleCallRefines true _ _ _ _ _)

/-- One of two lists of copies of `x`, by the size of the array: the body releases the other. -/
def sizeEither (values : Array Nat) (n : Nat) (x : List Nat) : List (List Nat) :=
  let few := copies x 2 []
  let many := copies x n []
  if values.size = 0 then few else many

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeEither

example := (sizeEither.certified.released : ReleasedModuleCallRefines true _ _ _ _ _)

end CertiLeanTest.Certify.ReleasedModule
