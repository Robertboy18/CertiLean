/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Blocks on the tail of a list parameter

A match on the first two constructors of a list, as the splitters of `List.mergeSort`,
`List.intercalateTR` and `BitVec.flattenList.toNatAux` do, compiles to a `cases` block on the
parameter, then, in its `cons` arm, the projection `let t := proj[1] x` of the tail and a `cases`
block on `t`. On the owned closure route the tree of these blocks (`Counted.pathsHead?`) reads
the projection as a field of a spine: the claim
(`Closing.Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo`, at the pointed closure
relation) states that the argument of the parameter is a spine value at the position `1` and so is
its tail (`ModuleEntryClosureSpinesRefinesTo`, premise `ParametersSpines`), from every caller with
the counts and the closure blocks back to a memory with both, and the initial memory of the
program has both (`ModuleEntryClosureSpinesRootsRefines`), and the body is
`ClosureCasesReadyOn` at these spines, with `ClosureCasesReadyOn.projection` and
`ClosureCasesReadyOn.objectCasesSpine`. `splitQ` below is certified there, and so are `splitLe`,
which matches on a second parameter passed through to each case as the splitter of
`List.mergeSort` does, and `splitOver`, a match on a list of lists with an erased proof argument.
A block on a field of a parameter that no block inspects is on the route too: `pairNil` matches
on the list of its pair parameter, whose other field the arms read after the block, so the body
projects the list and inspects it with the pair still alive; the claim states the spine of the
pair at the position `1`. So is `pairTail`, whose pair is not needed after the projection: the
body takes the list with an increment (`ClosureCasesReadyOn.increment`) and releases the pair
before its block, and the tree no longer tags the pair after that release
(`ClosureCasesReadyOn.forget`). `appTail`, a match on the list of the pair that a closure
returns, stays off the route: its block inspects no field of a parameter.
-/

namespace CertiLean.Tactic.SplitterCasesTests

/-- A match on the empty list, a list of one element and a list of two or more, each case by a
closure parameter. -/
def splitQ (x : List Nat) (h1 : Unit → Nat) (h2 : Nat → Nat) (h3 : Nat → Nat → List Nat → Nat) :
    Nat :=
  match x with
  | [] => h1 ()
  | [a] => h2 a
  | a :: b :: t => h3 a b t

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean splitQ

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms splitQ.certified.refines_layout_paths

-- The claim of `splitQ` is `ModuleEntryClosureSpinesRootsRefines`, with the premise
-- `ParametersSpines` in it except at kept arguments laid out from the initial memory whose spine
-- argument is a spine tree of the layout (`ParametersSpineTrees`).
open Lean Meta in
run_meta do
  let info ← getConstInfo ``splitQ.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines do
      throwError "splitQ: unexpected claim {body}"

/-- A match on a list and a second parameter, the second passed through to each case. -/
def splitLe (x : List Nat) (le : Nat → Nat → Bool) (h1 : (Nat → Nat → Bool) → Nat)
    (h2 : Nat → (Nat → Nat → Bool) → Nat) (h3 : Nat → Nat → List Nat → (Nat → Nat → Bool) → Nat) :
    Nat :=
  match x, le with
  | [], l => h1 l
  | [a], l => h2 a l
  | a :: b :: t, l => h3 a b t l

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean splitLe

/-- A match on a list of lists, the last case with a proof that the tail is not empty. -/
def splitOver (x : List (List Nat)) (h1 : Unit → Nat) (h2 : List Nat → Nat)
    (h3 : List Nat → (xs : List (List Nat)) → xs ≠ [] → Nat) : Nat :=
  match x with
  | [] => h1 ()
  | [a] => h2 a
  | a :: b :: t => h3 a (b :: t) (by simp)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean splitOver

/-- A match on the list of a pair, each case by a closure parameter on the other field too: the
pair is inspected by no block. -/
def pairNil (x : Nat × List Nat) (h1 : Nat → Nat) (h2 : Nat → Nat → Nat) : Nat :=
  match x with
  | (u, []) => h1 u
  | (u, a :: _) => h2 u a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairNil

-- The claim of `pairNil` is `ModuleEntryClosureSpinesRootsRefines` too.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``pairNil.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines do
      throwError "pairNil: unexpected claim {body}"

/-- A match on the list of a pair and on its tail, each case by a closure parameter: the pair is
inspected by no block, and released before the first one. -/
def pairTail (p : Nat × List Nat) (h1 : Unit → Nat) (h2 : Nat → Nat) : Nat :=
  match p.2 with
  | [] => h1 ()
  | [a] => h2 a
  | _ :: b :: _ => h2 b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairTail

-- The claim of `pairTail` is `ModuleEntryClosureSpinesRootsRefines` too.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``pairTail.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines do
      throwError "pairTail: unexpected claim {body}"

/-- A match on the list of the pair that a closure returns, each case by a closure parameter. -/
def appTail (h0 : Unit → Nat × List Nat) (h1 : Unit → Nat) (h2 : Nat → Nat) : Nat :=
  match (h0 ()).2 with
  | [] => h1 ()
  | a :: _ => h2 a

/-- error: certilean: G (residual): callee: the body validator leaves 2 holes in the body of CertiLean.Tactic.SplitterCasesTests.appTail (witness value (rc (rc (cases [rc (hole), rc (value (rc (rc (hole))))]))), without node checks): let _x.7 := h1.2 _uniq.4; let _x.9 := h2.3 _uniq.8; the search has no case for these nodes, and the search with node checks leaves a hole at each of them or above it, so certify stops before the kernel evaluation -/
#guard_msgs (drop warning, all) in
certilean_before_passes appTail

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean appTail
example := (appTail.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

end CertiLean.Tactic.SplitterCasesTests
