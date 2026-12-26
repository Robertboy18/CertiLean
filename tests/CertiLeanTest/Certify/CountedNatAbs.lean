/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.World
import CertiLeanTest.Certify.CountedRoute
import CertiLeanTest.Certify.EarlierDecision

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

A module with a call of `Int.natAbs` has its claim for every relation `gives` at `externs = .tables gives`,
where the runtime has the contract of the slow path of `lean_int_to_nat`; a call of `getObjTagNat` alone
leaves `externs = .none`. The same map is used at every application depth, including when
the partially applied function itself calls `Int.natAbs` (`offset`).
-/

namespace CertiLeanTest.Certify.CountedNatAbs

open Lean CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLeanTest.Certify.CountedRoute (candidateText)

/-- The absolute values of the entries of a list. -/
def magnitudes : List Int → List Nat
  | [] => []
  | i :: rest => i.natAbs :: magnitudes rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean magnitudes

example := (magnitudes.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

/-- `magnitudes` at every reached memory and for all answers of the foreign calls: no premise on the
arguments. -/
example (gives : CertiLean.Source.Model.ForeignAnswers) : ∃ runtime projectionIds model view,
    CountedReachedRuns magnitudes.certified.program runtime projectionIds model view
      magnitudes.certified.function magnitudes.certified.declaration magnitudes.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, magnitudes.certified.refines_reached gives _ (.least _ _ _)⟩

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

example := (kinds.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ .none
  (asked := []))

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

example := (weigh.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-! ## Beside closed terms and closures -/

/-- `Int.natAbs` in one branch, a closed list in the other. -/
def orSmall (i : Int) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if y < 5 then (y + i.natAbs) :: ys else [7, 8, 9]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orSmall

example := fun gives base runtime => (orSmall.certified.refines_initial_cells gives base runtime :
  CountedClosedCellRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `Int.natAbs` beside a big number, which a once cell holds. -/
def orLarge (i : Int) (x : List Nat) : List Nat :=
  match x with
  | [] => [2 ^ 70 + i.natAbs]
  | y :: ys => (y + i.natAbs) :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orLarge

example := fun gives value typed => (orLarge.certified.refines gives value typed :
  HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ (.tables gives)
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- The constructor number of the shape that `f` gives, in front of a list. -/
def kindBy (f : Nat → Shape) (n : Nat) (x : List Nat) : List Nat :=
  (f n).ctorIdx :: x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kindBy

example := (kindBy.certified.refines :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ .none (asked := []))

/-- The functions that add an entry of `x` and the constructor number of `s`. -/
def kindLater (s : Shape) : List Nat → List (Nat → Nat)
  | [] => []
  | y :: ys => (fun n => n + y + s.ctorIdx) :: kindLater s ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kindLater

example := (kindLater.certified.refines :
  HeaderRouteBuiltModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ .none (asked := []))

/-! ## Absolute values beside closures -/

/-- An absolute value beside a closure: the list holds a function of the value. -/
def later (i : Int) (x : List Nat) : List (Nat → Nat) :=
  match x with
  | [] => []
  | y :: _ =>
      let size := i.natAbs
      [fun n => if n < size then size else y]

/- The old candidate diagnostic came from the counted pass itself:
info: the counted route has no case for a call of `Int.natAbs` beside closures
The earlier routes give the following separate rejection. -/
/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: cases on x.10 : tobj: the discriminant has the type tobj in the emitter context, not UInt8
  line: join point resetjp.13 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes later

/-- info: CertiLeanTest.Certify.CountedNatAbs.later is a candidate -/
#guard_msgs in
#eval candidateText ``later

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean later

example := (later.certified.refines :
  ∀ gives, HeaderRouteBuiltModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ (.tables gives) (asked := Contract.registry))

/-- An incoming closure supplies the integer. No local code accounts for its calls. -/
def magnitudeBy (f : Nat → Int) (n : Nat) (xs : List Nat) : List Nat :=
  (f n).natAbs :: xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean magnitudeBy

example := (magnitudeBy.certified.refines :
  ∀ gives, HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ [] _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

/-- Keep the application in a separate member so the closure escapes its builder. -/
@[noinline] def invoke (f : Int → Nat) (i : Int) : Nat := f i

/-- The partially applied member calls the absolute value under the application layer. -/
def offset (k i : Int) : Nat := invoke (fun x => (x - k).natAbs) i

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean offset

example := (offset.certified.refines : ∀ gives, HeaderRouteClosuresModuleCallRefines
  _ _ _ _ _ _ _ _ [`CertiLeanTest.Certify.CountedNatAbs.offset._lam_0._boxed] _ _ _ _ (.tables gives)
    (asked := Contract.registry ++ Contract.IntArith.family.entries))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world offset

/-- A static list and an incoming closure share a body. -/
def smallBy (f : Nat → Int) (n : Nat) : List Nat :=
  (f n).natAbs :: [7, 8, 9]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean smallBy

example := fun gives value typed => (smallBy.certified.refines gives value typed :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ value _ [] _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

/-- Once-cell reads and an incoming closure in the same body. -/
def largeBy (f : Nat → Int) (n : Nat) : List Nat :=
  [2 ^ 70 + (f n).natAbs]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean largeBy

example := fun gives value typed => (largeBy.certified.refines gives value typed :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ value _ [] _ _ _ _ (.tables gives)
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete.Runtime in
/-- At every depth the local closure needs no foreign runs. -/
example (gives : CertiLean.Source.Model.ForeignAnswers) (codes : Name → Concrete.Value)
    (named : CodePointers offset.certified.program
      (offset.certified.input.resolved.context offset.certified.input.runtime) codes)
    (depth : Nat) :
    ∃ runtime projectionIds model view warm,
      CountedStaticReachedRunsAt codes offset.certified.program runtime projectionIds model view
        (fun _ => warm) offset.certified.function offset.certified.declaration offset.certified.code :=
  ⟨_, _, _, _, _, offset.certified.refines_reached gives _ (.least _ _ _) codes named _ depth
    fun below _ => .none below⟩

/-- The combined route still requires a verified call target for every other call. -/
def measuredBy (f : Nat → Int) (xs : List Nat) : Nat := (f xs.length).natAbs

/-- info: the counted route has no call target for `List.lengthTR._redArg` -/
#guard_msgs in
#eval candidateText ``measuredBy

end CertiLeanTest.Certify.CountedNatAbs
