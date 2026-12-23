/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.CountedRoute

/-!
# `Int.natAbs` and constructor numbers on the counted route

A module of the counted route may call `Int.natAbs` (`lean_nat_abs`, which `lean.h` defines) and
`getObjTagNat` (`lean_obj_tag_nat`), the extern to which Lean compiles `T.ctorIdx` for a type `T`
with more than one constructor.

* `magnitudes` replaces the `Int`s of a list by their absolute values, in place;
* `kinds` replaces the shapes of a list by the numbers of their constructors;
* `weigh` does both beside a read of an array and a join point;
* `kindOf` calls `getObjTagNat` and releases nothing;
* `orSmall` calls `Int.natAbs` beside a closed list, a static object, and `orLarge` beside a big
  number that a once cell holds;
* `kindBy` calls `getObjTagNat` on the result of a function that it applies, and `kindLater` in the
  body of each closure that it builds.

A module with a call of `Int.natAbs` has its claim at `externs = true`, where the runtime has the
contract of the slow path of `lean_int_to_nat`; a call of `getObjTagNat` alone leaves
`externs = false`. The route has no case yet for a call of `Int.natAbs` beside closures (`later`).
-/

namespace CertiLeanTest.Certify.CountedNatAbs

open Lean
open CertiLean.EndToEnd
open CertiLeanTest.Certify.CountedRoute (candidateText)

/-- The absolute values of the entries of a list. -/
def magnitudes : List Int → List Nat
  | [] => []
  | i :: rest => i.natAbs :: magnitudes rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean magnitudes

example := (magnitudes.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-- `magnitudes` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns magnitudes.certified.program runtime projectionIds model view
      magnitudes.certified.function magnitudes.certified.declaration magnitudes.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, magnitudes.certified.refines_reached⟩

/-- A type whose constructors have objects, so that the number of a constructor is read from the
header of the object or from the boxed scalar. -/
inductive Shape where
  | dot
  | box (side : Nat)
  | pair (left right : Nat)

/-- The constructor numbers of the entries of a list. -/
def kinds : List Shape → List Nat
  | [] => []
  | s :: rest => s.ctorIdx :: kinds rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kinds

example := (kinds.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ false)

/-- The constructor number of a shape beside the head of a list. -/
def kindOf (s : @& Shape) (x : List Nat) : List Nat :=
  s.ctorIdx :: x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kindOf

/-- Both calls beside a read of an array in the body of a join point. -/
def weigh (xs : Array Nat) (i : Int) (s : Shape) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys =>
      let weight := if h : y < xs.size then xs[y] else s.ctorIdx
      (weight + i.natAbs) :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean weigh

example := (weigh.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-! ## Beside closed terms and closures -/

/-- `Int.natAbs` in one branch, a closed list in the other. -/
def orSmall (i : Int) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if y < 5 then (y + i.natAbs) :: ys else [7, 8, 9]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orSmall

example := (orSmall.certified.refines_initial_cells :
  CountedClosedCellRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `Int.natAbs` beside a big number, which a once cell holds. -/
def orLarge (i : Int) (x : List Nat) : List Nat :=
  match x with
  | [] => [2 ^ 70 + i.natAbs]
  | y :: ys => (y + i.natAbs) :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orLarge

example := fun value typed => (orLarge.certified.refines value typed :
  HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ true)

/-- The constructor number of the shape that `f` gives, in front of a list. -/
def kindBy (f : Nat → Shape) (n : Nat) (x : List Nat) : List Nat :=
  (f n).ctorIdx :: x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kindBy

example := (kindBy.certified.refines :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ false)

/-- The functions that add an entry of `x` and the constructor number of `s`. -/
def kindLater (s : Shape) : List Nat → List (Nat → Nat)
  | [] => []
  | y :: ys => (fun n => n + y + s.ctorIdx) :: kindLater s ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kindLater

example := (kindLater.certified.refines :
  HeaderRouteBuiltModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ false)

/-! ## Rejections -/

/-- An absolute value beside a closure: the list holds a function of the value. -/
def later (i : Int) (x : List Nat) : List (Nat → Nat) :=
  match x with
  | [] => []
  | y :: _ =>
      let size := i.natAbs
      [fun n => if n < size then size else y]

/-- info: the counted route has no case for a call of `Int.natAbs` beside closures -/
#guard_msgs in
#eval candidateText ``later

end CertiLeanTest.Certify.CountedNatAbs
