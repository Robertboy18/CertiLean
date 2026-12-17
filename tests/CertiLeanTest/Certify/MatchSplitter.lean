/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Passes.Boxing.Calls
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls

/-!
# The splitters of `match` expressions

Lean adds the splitter `f.match_1.splitter` of a `match` when it proves the equations of the
`match`, and compiles it. Its body is a tree of `cases` blocks on the discriminants: each leaf
releases the alternatives that it does not take and applies the other one to fields,
discriminants and erased arguments (the proofs that an earlier pattern does not match). The
type parameters and the motive are erased parameters of the body.

* The splitters of `mergeLike` (a block on a `List` with a block on a second `List` in an arm, a
  leaf applying an alternative to an erased argument), `stepLike` (a type of three constructors
  with two, one and no fields), `stepAt` (the same with a discriminant that no pattern inspects),
  `stepDep` (the same on a type that depends on a parameter, which the splitter takes and
  does not read), `ordLike` (an enumeration, a block on a `UInt8`), `zipLike` and `pathLike`
  (blocks with a `default` arm, whose leaf applies the last alternative to both discriminants
  and erased arguments) are certified.
* The splitter of `litLike` (a `Nat` literal and the rest) compares with `Nat.decEq` and
  subtracts nothing: the closure route certifies its literal and its comparison in front of the
  `cases` block on the comparison (`ClosureCasesReadyOn.natural`,
  `ClosureCasesReadyOn.contractLet_of_check`), with the claim
  `ModuleEntryClosureContractsRefines` for every entry world and entry heap.
* The splitter of `natLike` (`0` and `k + 1`) compares with `Nat.decEq` and subtracts before it
  applies an alternative: the closure route certifies the comparison in front of the `cases`
  block and, in the arm, the `Nat.sub` let whose result the application of the alternative
  consumes (`ClosureOwnedBodyReady.natArithApply`), with the claim over the contract map that
  sends `Nat.sub` to its C function.
-/

namespace CertiLean.Tactic.MatchSplitterTests

open Lean

/-- A `match` on two lists with overlapping patterns. -/
def mergeLike {α : Type} (xs ys : List α) : Nat :=
  match xs, ys with
  | [], ys => ys.length
  | xs, [] => xs.length
  | _ :: xs, _ :: ys => xs.length + ys.length

/-- A type of three constructors with two, one and no fields. -/
inductive Step (α β : Type) where
  | yield (it : α) (out : β)
  | skip (it : α)
  | done

/-- A `match` on a `Step`. -/
def stepLike {α β : Type} (s : Step α β) : Nat :=
  match s with
  | .yield _ _ => 1
  | .skip _ => 2
  | .done => 3

/-- A `match` on a `Step` beside a discriminant that no pattern inspects. -/
def stepAt {α β : Type} (it : α) (s : Step α β) : Nat :=
  match it, s with
  | _, .yield _ _ => 1
  | _, .skip _ => 2
  | _, .done => 3

/-- A `match` on a `Step` whose type depends on a parameter, an unused parameter of the
splitter. -/
def stepDep {α : Type} (n : Nat) (s : Step (Fin (n + 1)) α) : Nat :=
  match s with
  | .yield _ _ => 1
  | .skip _ => 2
  | .done => 3

/-- A `match` on an enumeration. -/
def ordLike (o : Ordering) : Nat :=
  match o with
  | .lt => 1
  | .eq => 2
  | .gt => 3

/-- A `match` on two options with a last pattern that matches what the first one does not. -/
def zipLike {α : Type} (o p : Option α) : Nat :=
  match o, p with
  | some _, some _ => 1
  | _, _ => 0

/-- A type of three constructors with no, two and two fields. -/
inductive Path where
  | root
  | str (parent : Path) (s : String)
  | num (parent : Path) (n : Nat)

/-- A `match` on two `Path`s, constructor by constructor, with a last pattern for the rest. -/
def pathLike (p q : Path) : Nat :=
  match p, q with
  | .root, .root => 1
  | .str _ _, .str _ _ => 2
  | .num _ _, .num _ _ => 3
  | _, _ => 0

/-- A `match` on `0` and `k + 1`. -/
def natLike (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 => k

/-- A `match` on a `Nat` literal and the rest. -/
def litLike (n : Nat) : Nat :=
  match n with
  | 5 => 1
  | _ => 0

#guard_msgs in
run_meta
  for matcher in [``mergeLike.match_1, ``stepLike.match_1, ``stepAt.match_1, ``stepDep.match_1,
      ``ordLike.match_1, ``zipLike.match_1, ``pathLike.match_1, ``natLike.match_1,
      ``litLike.match_1] do
    discard <| Meta.Match.getEquationsFor matcher

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mergeLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stepLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stepAt.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stepDep.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zipLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pathLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean litLike.match_1.splitter

end CertiLean.Tactic.MatchSplitterTests
