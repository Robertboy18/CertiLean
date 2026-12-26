/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Heap.CountedJoins

/-!
# `checkCoveredJoins` on bodies whose object `cases` arms declare reset blocks

Lean 4.35 compiles `listTail` and `listHead` to an object `cases` on the owned list `xs` whose
`cons` arm reads a field of `xs` and then declares a reset block: `jp resetjp _x isShared :=
(jp reusejp r := return r; cases isShared | false => (stores into _x); goto reusejp _x | true =>
let a := ctor ...; goto reusejp a)`, followed by the `isShared xs` switch, whose fast arm
releases the other field of `xs` and whose slow arm increments the field read. `wrapBoth` and
`bothList` declare their reset blocks with no field read before them, and `bothList` declares a
second reset block inside the first.

Each example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoins` on the
recorded impure body (`recording_of%`), in the emitter context of the declaration, with the
layouts of `List` for its object parameters, no calls, fuel 64 and the budget shown:
* `listTail` and `listHead` pass it with budget 1 (the increment of the slow arm), so
  `CoveredJoinsReady.of_check` gives `CoveredJoinsReady` for their bodies, and not with budget 0;
* `bothList`, whose first reset block holds a second one, does not pass it (shown with budget 4).

certify takes `listTail` and `listHead` by the covered route with reset blocks
(`CoveredJoinsRoute`): `f.certified.refines` is `CoveredJoinsEntryRefines` at budget 1 and the
layouts of `List` at `xs`, from `Closing.Input.coveredJoinsEntryRefines`, which holds for every
program; these two declarations are examples of it. certify also takes `wrapBoth`, whose reset
block has no field read before it: the covered joins check takes such a block when its reset local
is owned and has known layouts whose released fields are those of every selected constructor.

`consWrap` and `nilCall` call `idList`, the other member of their module, in an arm with a reset
block (after the reuse) and in an arm without one: certify takes them by the same route with the
call check of the module (`BodyModule.coveredCallAt`), and `f.certified.refines` is
`CoveredJoinsEntryRefines` in the module of `f` and `idList`, from
`Closing.Input.coveredJoinsMembersRefinesAt` at `boxes = false`, which holds for every program;
these two declarations are examples of it.

`swapPair` and `setFirst` begin with no `cases`: their bodies read the fields of the pair or point
`p` and then declare a reset block of `p`. certify takes them by the same route with the claim of
`p` at the layouts of its structure type, which `CoveredJoinsRoute.resetClaims` finds from the
type of `p` in the mono phase: `swapPair.certified.refines` is `CoveredJoinsEntryRefines` at budget
2 (its slow arm increments both fields) and the layouts of `Prod` at `p`, from
`Closing.Input.coveredJoinsEntryRefines`, and `setFirst`, whose slow arm increments one field,
passes the check with budget 1. `pushFront` makes the constructor `v :: q.front` inside its reset
block, before the reuse join point: a constructor `let` of `resetLets`, on the owned `v` and the
field read `q.front`. It passes the check with budget 2 (its slow arm increments both fields) and
not with budget 1, and certify takes it by the same route. `setCount`, whose body reads the scalar
field of `f` and then declares a reset block of `f` with no object field read, fails the check;
`checkScalarJoinsWith` takes a scalar field read as the start of a reset
(`checkScalarResetScalarWith`), so certify takes it by the same route with that check
(`CoveredJoinsRoute.scalarBudgetWith?`): its `refines` is `CoveredScalarJoinsEntryRefines`, which
gives a world of the boundary that relates the scalar fields of the source heap to the placed
memory (`ScalarHeapReady`) and states the call in it. The heap image places every object with its
scalar bytes (`ConstructorImage`), so at `f` the claim covers calls with a heap-allocated
`Flagged` argument.

These are eight certified examples and one rejected one; `CoveredJoinsReady.of_check` and the
theorems of the route hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.CoveredJoinsCheck

/-- The head of `xs` paired with `a`, or `(a, a)`. -/
def listHead (xs : List Nat) (a : Nat) : Nat × Nat := match xs with
  | [] => (a, a)
  | x :: _ => (x, a)

/-- The tail of `xs` behind `a`, or `[a]`. -/
def listTail (xs : List Nat) (a : Nat) : List Nat := match xs with
  | [] => [a]
  | _ :: t => a :: t

/-- `some (a, b)` when `o` is `some`, else `some (b, a)`. -/
def wrapBoth (o : Option Nat) (a b : Nat) : Option (Nat × Nat) := match o with
  | none => some (b, a)
  | some _ => some (a, b)

/-- `(a, b)` when both lists are nonempty, else `(b, a)`. -/
def bothList (xs ys : List Nat) (a b : Nat) : Nat × Nat := match xs, ys with
  | _ :: _, _ :: _ => (a, b)
  | _ :: _, _ => (b, a)
  | _, _ => (b, a)

/-- The layouts of `List`: `nil` with no field, `cons` with two object fields. -/
def listLayouts : List ConstructorLayout := [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]

/-- The emitter context of the declaration `d` of the recording `r`, when its function table
resolves. -/
def contextOf (r : Recording) (d : Decl .impure) : Option Direct.Context :=
  match resolved : Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
      r.otherModuleDeclarations with
  | .error _ => none
  | .ok functions =>
      some (FunctionContext.forDeclaration
        ((r.functionSection functions resolved).context r.runtime) d)

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkCoveredJoins` on the first body of the recording `r`, in its emitter
context, with the layouts `layouts` of its parameters in order, no calls, fuel 64 and the budget
`budget`, at the parameters and the owned parameters. -/
def verdict (r : Recording) (layouts : List (Option (List ConstructorLayout))) (budget : Nat) :
    Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d with
      | .code code, some context =>
          let params := d.params.toList
          checkCoveredJoins context (fun _ _ => none) budget (params.map (·.fvarId))
            (fun x => ((params.zip layouts).find? (·.1.fvarId == x)).bind (·.2))
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
            [] 64 code
      | _, _ => false

example : verdict (recording_of% listTail) [some listLayouts] 1 = true := by decide +kernel

example : verdict (recording_of% listTail) [some listLayouts] 0 = false := by decide +kernel

example : verdict (recording_of% listHead) [some listLayouts] 1 = true := by decide +kernel

example : verdict (recording_of% listHead) [some listLayouts] 0 = false := by decide +kernel

example :
    verdict (recording_of% bothList) [some listLayouts, some listLayouts] 4 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean listTail

/-- `refines` of `listTail` is the claim of the covered route with reset blocks in the module of
`listTail` alone, at budget 1, the increment of the slow arm, and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (listTail.certified.input.headerProgram listTail.certified.inline_closure)
    (listTail.certified.input.headerRuntime listTail.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [listTail.certified.input.declaration]))
    [listTail.certified.input.declaration] listTail.certified.input.declaration
    listTail.certified.input.function 1 listTail.certified.layouts :=
  listTail.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean listHead

/-- `refines` of `listHead` is the claim of the covered route with reset blocks in the module of
`listHead` alone, at budget 1, the increment of the slow arm, and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (listHead.certified.input.headerProgram listHead.certified.inline_closure)
    (listHead.certified.input.headerRuntime listHead.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [listHead.certified.input.declaration]))
    [listHead.certified.input.declaration] listHead.certified.input.declaration
    listHead.certified.input.function 1 listHead.certified.layouts :=
  listHead.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wrapBoth

/-- `xs`, behind a call boundary. -/
@[noinline] def idList (xs : List Nat) : List Nat := xs

/-- `idList` of the tail of `xs` behind `a`, or `[a]`. -/
def consWrap (xs : List Nat) (a : Nat) : List Nat := match xs with
  | [] => [a]
  | _ :: t => idList (a :: t)

/-- `idList [a]`, or the tail of `xs` behind `a`. -/
def nilCall (xs : List Nat) (a : Nat) : List Nat := match xs with
  | [] => idList [a]
  | _ :: t => a :: t

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean consWrap

/-- `refines` of `consWrap` is the claim of the covered route with reset blocks in the module of
`consWrap` and `idList`, at budget 2 and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (consWrap.certified.input.headerProgram consWrap.certified.inline_closure)
    (consWrap.certified.input.headerRuntime consWrap.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [consWrap.certified.input,
          consWrap.certified.callee.CertiLeanTest.Heap.CoveredJoinsCheck.idList.input])))
    (List.map Closing.Input.declaration
      [consWrap.certified.input,
        consWrap.certified.callee.CertiLeanTest.Heap.CoveredJoinsCheck.idList.input])
    consWrap.certified.input.declaration consWrap.certified.input.function 2 consWrap.certified.layouts :=
  consWrap.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nilCall

/-- `p` with its components swapped. -/
def swapPair (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

/-- A point with two natural coordinates. -/
structure Point where
  /-- The first coordinate. -/
  x : Nat
  /-- The second coordinate. -/
  y : Nat

/-- `p` with the first coordinate `v`. -/
def setFirst (p : Point) (v : Nat) : Point := { p with x := v }

/-- A natural with a flag. -/
structure Flagged where
  /-- The natural. -/
  n : Nat
  /-- The flag. -/
  b : Bool

/-- `f` with the natural `v`. -/
def setCount (f : Flagged) (v : Nat) : Flagged := { f with n := v }

/-- Two lists. -/
structure Lists where
  /-- The first list. -/
  front : List Nat
  /-- The second list. -/
  back : List Nat

/-- `q` with `v` in front of its first list. -/
def pushFront (v : Nat) (q : Lists) : Lists := { q with front := v :: q.front }

/-- The layouts of `Prod` and `Point`: one constructor with two object fields. -/
def pairLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩]

example : verdict (recording_of% swapPair) [some pairLayouts] 2 = true := by decide +kernel

example : verdict (recording_of% swapPair) [some pairLayouts] 1 = false := by decide +kernel

example : verdict (recording_of% setFirst) [some pairLayouts, none] 1 = true := by decide +kernel

example : verdict (recording_of% setFirst) [some pairLayouts, none] 0 = false := by decide +kernel

example : verdict (recording_of% pushFront) [none, some pairLayouts] 2 = true := by decide +kernel

example : verdict (recording_of% pushFront) [none, some pairLayouts] 1 = false := by decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swapPair

/-- `refines` of `swapPair` is the claim of the covered route with reset blocks in the module of
`swapPair` alone, at budget 2, the increments of the slow arm, and the layouts of `Prod` at `p`,
whose fields the body reads before its reset block. -/
example : CoveredJoinsEntryRefines
    (swapPair.certified.input.headerProgram swapPair.certified.inline_closure)
    (swapPair.certified.input.headerRuntime swapPair.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [swapPair.certified.input.declaration]))
    [swapPair.certified.input.declaration] swapPair.certified.input.declaration
    swapPair.certified.input.function 2 swapPair.certified.layouts :=
  swapPair.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setFirst

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setCount

/-- `refines` of `setCount` is the claim of the covered route with the scalar join check at budget
0 (its slow arm increments nothing) and the layouts of `Flagged` at `f`. -/
example : CoveredScalarJoinsEntryRefines
    (setCount.certified.input.headerProgram setCount.certified.inline_closure)
    (setCount.certified.input.headerRuntime setCount.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [setCount.certified.input.declaration]))
    [setCount.certified.input.declaration] setCount.certified.input.declaration
    setCount.certified.input.function 0 setCount.certified.layouts :=
  setCount.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushFront

/-- The recorded impure body of `setCount`. -/
abbrev setCountCode : Code .impure := body_of% setCount

/-- The parameters of the recorded impure declaration of `setCount`. -/
abbrev setCountParams : Array (Param .impure) := params_of% setCount

/-- The body of the claim of `setCount` is the recorded body, by one kernel evaluation. -/
theorem setCount_value : setCount.certified.input.declaration.value = .code setCountCode := by
  kernel_rfl

/-- The parameters of the claim of `setCount` are the recorded parameters, by one kernel
evaluation. -/
theorem setCount_params : setCount.certified.input.declaration.params = setCountParams := by
  kernel_rfl

end CertiLeanTest.Heap.CoveredJoinsCheck
