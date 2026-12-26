/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Passes.Boxing.Calls
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
import CertiLeanTest.Certify.EarlierDecision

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
  `ModuleEntryClosureContractsLayoutRefines`: the claim for every entry world and entry heap, the
  run from every memory reached by emitted closure placements and constructor objects, and the
  run at kept arguments laid out from the initial memory.
* The splitter of `natLike` (`0` and `k + 1`) compares with `Nat.decEq` and subtracts before it
  applies an alternative: the closure route certifies the comparison in front of the `cases`
  block and, in the arm, the `Nat.sub` let whose result the application of the alternative
  consumes (`ClosureOwnedBodyReady.natArithApply`), with the claim over the contract map that
  sends `Nat.sub` to its C function.
* The splitter of `dropLike` (`0` and any list, `k + 1` and `[]`, `k + 1` and a cons) subtracts
  before a `cases` block on the list, whose arms release, project and increment before the
  alternative that consumes the difference: the closure route certifies the difference held
  across that block (`ClosureCasesReadyOn.natSub_of_check` over `ClosureBigCasesReadyOn`, with
  the release of the cons cell by its field count, `decrementOwnedKnown`), with the same claim.
* The splitter of `insertLike` (any number and `[]`, `0` and a list, `k + 1` and a cons) inspects
  the list first and compares in an arm of that block: the `[]` arm applies its alternative to
  the number, and the cons arm projects, releases the list, compares and subtracts before the
  alternative that consumes the difference. With no comparison before the block, the closure
  route certifies the comparison inside the arm (`ClosureCasesReadyOn.contractLet_of_check` in
  the tree of the difference), with the same claim.
* The splitter of `insertIdxLike` (`0` and a list, any number and `[]`, `k + 1` and a cons)
  compares the number first and, in the other arm, inspects the list: the `[]` arm applies its
  alternative to the number, and the cons arm releases the list after its projections and
  subtracts before the alternative that consumes the difference. The closure route certifies the
  list's `cases` block and the release of the inspected list inside the tree of the difference
  (`ClosureCasesReadyOn.forget`).
* `casesNat` (`0` returns a parameter, `k + 1` applies a closure parameter to `k`) has the body
  of `Nat.casesAuxOn` at fixed types: the `0` arm releases the closure and returns the parameter,
  the other arm subtracts before the application. The counted route at the inline-closure header
  certifies it, the release as a leading step of the arm that reads no other step beside the
  `Nat.sub` let of the other arm, with the claim `ModuleEntryClosureContractsRefines`.
* The splitter of `twoLike` (`0`, `1` and `k + 2`) compares the difference `k + 1` with `0` again
  in an arm: the comparison of a `Nat.sub` result is no step of the closure route, so it is not
  certified.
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

/-- A `match` on `0` and `k + 1` and a list. -/
def dropLike : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropLike n l

/-- A `match` on any number and `[]`, `0` and a list, `k + 1` and a cons, with an array. -/
def insertLike (a : α) : Nat → List α → Array α → List α
  | _, [], acc => acc.toList
  | 0, xs, acc => acc.toListAppend (a :: xs)
  | n + 1, x :: xs, acc => insertLike a n xs (acc.push x)

/-- A `match` on `0` and a list, any number and `[]`, `k + 1` and a cons, with an array. -/
def insertIdxLike (a : α) : Nat → List α → Array α → List α
  | 0, xs, acc => acc.toListAppend (a :: xs)
  | _, [], acc => acc.toList
  | n + 1, x :: xs, acc => insertIdxLike a n xs (acc.push x)

/-- A `match` on a `Nat` literal and the rest. -/
def litLike (n : Nat) : Nat :=
  match n with
  | 5 => 1
  | _ => 0

/-- `zero` at `0`, `succ k` at `k + 1`: the body of `Nat.casesAuxOn` at fixed types. -/
def casesNat (t : Nat) (zero : List Nat) (succ : Nat → List Nat) : List Nat :=
  match t with
  | 0 => zero
  | k + 1 => succ k

/-- A `match` on `0`, `1` and `k + 2` with a list of that length. -/
def twoLike : (n : Nat) → { l : List Nat // l.length = n } → Nat
  | 0, ⟨[], _⟩ => 0
  | 1, ⟨[a], _⟩ => a
  | n + 2, xs => n + xs.1.length

#guard_msgs in
run_meta
  for matcher in [``mergeLike.match_1, ``stepLike.match_1, ``stepAt.match_1, ``stepDep.match_1,
      ``ordLike.match_1, ``zipLike.match_1, ``pathLike.match_1, ``natLike.match_1,
      ``litLike.match_1, ``dropLike.match_1, ``insertLike.match_1,
      ``insertIdxLike.match_1, ``twoLike.match_1] do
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean insertLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean insertIdxLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean casesNat

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of _private.CertiLeanTest.Certify.MatchSplitter.0.CertiLean.Tactic.MatchSplitterTests.twoLike.match_1.splitter (witness value (hole), without node checks): let isZero.8 := Nat.decEq x.2 _uniq.7; the hole calls `Nat.decEq`, a comparison of the contract registry (`CallResultType.contractNames`): the lowered unit defines `lean_nat_dec_eq` (`ToClight.natCompareBodies`), but it has a call run only under the memory-reading invariant (`MpzTied`, `ClightCallRunAt`), and the contract route of the validator takes only bodies that pass `ContractLine.check` (lets of erased values, projections, literals other than strings and `Nat` literals at or above `2 ^ 63`, full applications of names that no declaration of the module has, constructors and the boxes of `UInt8`, `UInt16` and `UInt32`; persistent increments, byte cases lowered to an `if` or a `switch`, `return`s and `unreachable`s) or, in a body without a header comparison, cell read, `Nat` to `Int` call or `Int` arithmetic node, `ContractLine.checkCounted` (the same with increments of any count and scalar setters), which this body does not; the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation -/
#guard_msgs (drop warning, all) in
certilean_before_passes twoLike.match_1.splitter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twoLike.match_1.splitter
open CertiLean.CompCert.V318.Concrete.Runtime in
example := (twoLike.match_1.splitter.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.MatchSplitterTests
