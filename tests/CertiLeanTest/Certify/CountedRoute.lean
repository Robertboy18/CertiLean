/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# Modules of the counted route

The counted route (`Tactic.Certify.CountedRoute`) takes a module whose bodies have reference-count
steps that are not persistent beside `cases` on objects, join points, in-place stores, calls of the
module, of the contract registry and of the Nat and `Int` arithmetic, and reads of closed terms.
`f.certified.refines` is `EndToEnd.HeaderRouteModuleCallRefines`, or with closed terms
`EndToEnd.HeaderRouteTablesModuleCallRefines`; `f.certified.refines_reached` holds at every reached
memory with no premise on the arguments, and `f.certified.refines_trees` builds the memory and the
arguments when every parameter is an object.

* `raise` puts a number in place of a smaller head: a reset and a reuse of the cell, after a
  comparison;
* `insertSorted` calls itself between the reset and the reuse;
* `addAll` calls `Int.add` in the body of a join point, beside decrements;
* `orDefault` returns a closed list, a ground static: its initial claim has no premise;
* `dropHead` deletes the cell that it takes apart, after the test that it is not shared;
* `joined` has a join point before its first `cases`, whose body holds the `cases`;
* `skip` calls itself in tail position from the body of a join point;
* `skipIO` is `skip` in `BaseIO`: its state token is a void parameter, which its C function lacks.

The route rejects a body with a node that it does not simulate, with the node in the reason:
`measured` calls a function of another module that has no contract. It takes `depth`, which has a
default arm on an object, with a bound on the tags (`Certify.CountedDefaults`).

Bodies that build or apply closures are in `Certify.CountedClosures`. They are examples of the
route; its theorems hold for every module whose bodies pass the check of the kernel. The reports of
the claims name every part of the tie that a body asks for, and no other.
-/

namespace CertiLeanTest.Certify.CountedRoute

open Lean
open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.IntArith.family)
open CertiLean.EndToEnd

/-- Puts `n` in place of a smaller head. -/
def raise (n : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => [n]
  | y :: ys => if y < n then n :: ys else x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean raise

example := (raise.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := false } _ _ _ _ _
    (asked := Contract.registry))

/-- `raise` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns raise.certified.program runtime projectionIds model view
      raise.certified.function raise.certified.declaration raise.certified.code (fun _ _ => True) :=
  ⟨_, _, _, _, raise.certified.refines_reached _ (.least _ _ _)⟩

/-- `raise` on every list of argument trees, from the initial memory of its program. -/
example : ∃ runtime projectionIds model,
    CountedTreeRuns raise.certified.program runtime projectionIds model raise.certified.function
      raise.certified.declaration raise.certified.code :=
  ⟨_, _, _, raise.certified.refines_trees _ (.least _ _ _)⟩

/-- Puts `n` in front of the first element that is larger. -/
def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | y :: ys => if n < y then n :: y :: ys else y :: insertSorted n ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean insertSorted

example := (insertSorted.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := Contract.registry))

/-- Adds `k` to every element. -/
def addAll (k : Int) : List Int → List Int
  | [] => []
  | y :: ys => (k + y) :: addAll k ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addAll

example := (addAll.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _
  (asked := Contract.registry ++ Contract.IntArith.family.entries))

/-- The tail when the head is small, a closed list otherwise. -/
def orDefault : List Nat → List Nat
  | [] => [7, 8, 9]
  | y :: ys => if y < 5 then ys else [7, 8, 9]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orDefault

/-- The statics of `orDefault` are placed at some reached memory, so its claim there has no
premise. -/
example : ∃ runtime projectionIds model view members pointers inits value,
    CountedClosedCellRuns orDefault.certified.program runtime projectionIds model view members
      pointers [] inits value orDefault.certified.function orDefault.certified.declaration
      orDefault.certified.code (fun _ _ => True) :=
  ⟨_, _, _, _, _, _, _, _, orDefault.certified.refines_initial_cells _ (.least _ _ _)⟩

/-- Drops the head when it is `n`, and puts `n` in its place otherwise. -/
def dropHead (n : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if y = n then ys else n :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropHead

/-- A choice before the first `cases` of the list. -/
def joined (n : Nat) (x : List Nat) : List Nat :=
  let m := if n < 3 then n else 4
  match x with
  | [] => [m]
  | _ :: ys => m :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean joined

example := (joined.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := Contract.registry))

/-- Drops the elements below `n`, with a new head on each step. -/
def skip (n : Nat) (x : List Nat) (acc : List Nat) : List Nat :=
  match x with
  | [] => acc
  | y :: ys => skip n ys (if y < n then acc else y :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean skip

example := (skip.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := Contract.registry))

/-- `skip` with a state token, which the C function does not take. -/
def skipIO (n : Nat) (x : List Nat) (acc : List Nat) : BaseIO (List Nat) :=
  match x with
  | [] => pure acc
  | y :: ys => skipIO n ys (if y < n then acc else y :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean skipIO

example := (skipIO.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := Contract.registry))

/-! ## Candidates and rejections -/

/-- Calls a function of another module. -/
def measured (x : List Nat) : List Nat := [x.length]

/-- A type with three constructors. -/
inductive Shade
  | light (n : Nat)
  | dark (n : Nat)
  | mixed (left right : Shade)

/-- One arm for two constructors. -/
def depth : Shade → Nat
  | .dark n => n
  | _ => 0

/-- What the counted route says of `f` before the kernel sees its bodies: the reason of a rejection,
or that it takes the module. -/
def candidateText (f : Name) : Elab.Term.TermElabM Unit := do
  match ← (CertiLean.Tactic.Certify.recordDeclaration f).run with
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"
  | .ok recording =>
      match evaluate Config.lp64InlineClosure recording with
      | .error _ => logInfo m!"no evaluation of {f}"
      | .ok evaluation =>
          match CertiLean.Tactic.Certify.CountedRoute.candidate f recording evaluation with
          | .ok _ => logInfo m!"{f} is a candidate"
          | .error reason => logInfo m!"{reason}"

/-- info: CertiLeanTest.Certify.CountedRoute.dropHead is a candidate -/
#guard_msgs in
#eval candidateText ``dropHead

/-- info: the counted route has no call target for `List.lengthTR._redArg` -/
#guard_msgs in
#eval candidateText ``measured

/-- info: CertiLeanTest.Certify.CountedRoute.depth is a candidate -/
#guard_msgs in
#eval candidateText ``depth

/-! ## Reports -/

/-- What the report lists for the claim of a body that drops owned objects and takes a `cases` on
objects, at a memory that is not reached: the counts and the parts of its tie. -/
def dropsAndTags : Array String :=
  #["CountsReady entry",
    "MpzTied caller (every big number has its value and its header at its block)",
    "ReleasedObjects caller (every object array, thunk and reference whose count is a number has its \
      header and its children at its block, an object array of fewer than 2^64 elements in a block of \
      the size computed from its capacity, and every closure whose count is a number has fewer than \
      2^16 fixed arguments; the source model has no last release of a task, a promise or an \
      event-loop handle, so the claim says nothing about a run that makes one; the steps are those of \
      the calling thread, and docs/TRUST.md (Other threads) says why other threads can change a shared \
      count between them)",
    "PayloadHeaders caller (every string and scalar array that is not persistent has its header at its \
      block, its capacity can be read, and the block has the size computed from it; every file or lock \
      that is not persistent has its header and the word of a plain class at its block)",
    "EmbeddedClosureHeapRelation caller (every closure is at its block, at the code map of the \
      claim)",
    "OtherHeaders caller (every object that is no constructor object has its tag at its block)"]

run_meta do
  let env ← getEnv
  let report := CertiLeanCertify.claimReportWithReached env
  let general := report ``raise.certified.refines
  unless general.1.1 == some dropsAndTags && general.2.isNone do
    throwError "raise.certified.refines: {general.1.1}"
  -- No premise at the reached memories, and the parts of the tie at any other memory.
  let reached := report ``raise.certified.refines_reached
  unless reached.1.1 == some #[] &&
      reached.2 == some { predicate := "ClosureEntryReached", others := dropsAndTags } do
    throwError "raise.certified.refines_reached: {reached.1.1}"
  unless (report ``orDefault.certified.refines_initial_cells).1.1 == some #[] do
    throwError "orDefault.certified.refines_initial_cells has premises"
  -- A body without drops and `cases` on objects asks for the counts and the big numbers only.
  let some info := env.find? ``raise.certified.refines | throwError "no claim of raise"
  let switches := CertiLean.Tactic.Certify.CountedRoute.needsExpr
    { drops := false, closures := false, tags := false, scalars := false, arrays := false }
  let type := mkAppN info.type.getAppFn (info.type.getAppArgs.set! 0 switches)
  unless (CertiLeanCertify.claimForm? env type).map (·.premises) ==
      some (dropsAndTags.extract 0 2) do
    throwError "the claim without switches lists other premises"

end CertiLeanTest.Certify.CountedRoute
