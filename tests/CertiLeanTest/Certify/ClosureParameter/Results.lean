/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.Closing.Closure.Reached
import CertiLean.Passes.Boxing.Calls
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
import CertiLeanTest.Certify.EarlierDecision

/-!
# Branches on the result of a closure application

The bodies of `ClosureParameter` that apply a closure parameter and then branch on the result, with
the releases in the arms.

* `applyCasesResult` (`match x a with | some b => b | none => 0`) applies the closure parameter
  and then cases on the result, whose `some` arm projects the field. The closure route takes the
  application and the release of the result at the head as `ClosureCasesReadyWith.applyCases`: its
  premises `ApplicationsKeepUnreached` and `ApplicationsReturnConstructors` (every application
  keeps the objects that its closure and arguments do not reach, and returns a constructor value)
  go into the claim `ModuleEntryClosureOwnedRootsRefines` at `closures := true` (at the pointed
  closure relation), so it is certified,
  and so is `applyCasesExcept`, the same on `Except`. `applyCasesConst`, whose arms project
  nothing, is taken at the inline-closure header by that head (`Counted.appliesCases`) and is
  certified too. `applyThenApply`, whose `some` arm applies a second closure parameter to the
  field, is certified as well (`ClosureOwnedBodyReady.apply` in the arm), and so is
  `applyTwiceSame`, whose `some` arm applies the same closure again and cases on that result: the
  arm reads its projection, increment and release (of the first result, whose object count is
  known) as `ClosureCasesReadyWith.projection`, `increment` and `decrementOwnedKnown` in front of
  `ClosureCasesReadyWith.applyCases`, at any depth: `applyTwiceOther` (a second closure
  parameter), `applyThrice`, `applyTwiceBoth` (in both arms), `applyTwiceList` and
  `applyTwiceExcept` are certified too.
* `applyGetD` (`(f a).getD a` at `List Nat`) copies its parameter `a` (`inc a`) before it applies
  `f` to it and cases on the result; the `none` arm returns `a` and the `some` arm releases it.
  The closure route reads the increment as `ClosureCasesReadyWith.increment` in front of
  `ClosureCasesReadyWith.applyCases`, with the copy among the owned locals that the application
  and the arms consume, so it is certified. `applyGetDNat`, the same at `Nat`, is certified too:
  a parameter that a closure application consumes is owned whatever its type, since the premise
  of the claim on the arguments of the owned parameters (`ArgumentsReady`) is on their values, so
  the release of `a` in the `some` arm is read as well.
* `guardList` (`Option.guard` at `List Nat`: `inc a`, `p a`, the unbox of its `Bool` result and a
  branch on it whose `false` arm releases `a`) and `guardOption` (at `Option Nat`) are certified:
  the closure route reads the releases at the head of an arm of a block after an application as
  the arm's steps (`Counted.leadingReleases`), so the block is part of the owned head, read by
  `ClosureOwnedBodyReady.scalarIf` and `decrement`, and the parameters that the applications of
  that head consume are owned with the released ones (`p` a closure, at `closures := true`), of
  any type: `applyThenBranch` of the tests of closure callees, the same at `Nat`, is certified
  too. `pickNat` (`if p c then some a else none` at `a : Nat`) is outside that route: its `false` arm
  releases `a`, which no application consumes and which is not of a constructor type, so only the
  counted route certifies it;
  `pickList`, the same at `List Nat`, is certified. `guardAny`, `Option.guard` itself (at a type
  variable), calls the copy of its body without the type argument (`guardAny._redArg`): the
  caller keeps the parameter `a` that it passes to a parameter of that callee which the callee's
  application consumes, whatever its type, so it is certified; `pickAny`, `pickNat` at a type
  variable, needs the counted route too: its callee only releases `a`.
-/

namespace CertiLean.Tactic.ClosureParameterTests

/-- A closure application whose result is the discriminant of the `cases` that follows it: the
`some` arm returns the field of the result. -/
def applyCasesResult (x : Nat → Option Nat) (a : Nat) : Nat :=
  match x a with
  | some b => b
  | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyCasesResult

-- The claim of `applyCasesResult` is `ModuleEntryClosureOwnedRootsRefines` at
-- `closures := true`, under the premises `ApplicationsKeepUnreached` and
-- `ApplicationsReturnConstructors` on the applications of the closures.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``applyCasesResult.certified.refines
  forallTelescope info.type fun premises body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines do
      throwError "applyCasesResult: unexpected claim {body}"
    unless body.getAppArgs[13]!.isConstOf ``Bool.true do
      throwError "applyCasesResult: the claim is not at closures := true: {body}"
    let heads ← premises.filterMapM fun premise =>
      return (← inferType premise).getAppFn.constName?
    for head in [``CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsKeepUnreached,
        ``CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsReturnConstructors] do
      unless heads.contains head do
        throwError "applyCasesResult: no premise {head}"

/-- The same on `Except`: the `ok` arm returns the field of the result. -/
def applyCasesExcept (x : Nat → Except String Nat) (s : Nat) : Nat :=
  match x s with
  | .ok v => v
  | .error _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyCasesExcept

/-- A closure application whose result is the discriminant of the `cases` that follows it, with
arms that return literals and project nothing. -/
def applyCasesConst (x : Nat → Option Nat) (a : Nat) : Nat :=
  match x a with
  | some _ => 1
  | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyCasesConst

/-- A closure application whose result is the discriminant of the `cases` that follows it, whose
`some` arm applies a second closure parameter to the field. -/
def applyThenApply (f : Nat → Option Nat) (g : Nat → Nat) (a : Nat) : Nat :=
  match f a with
  | some b => g b
  | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenApply

/-- A closure application whose result is the discriminant of the `cases` that follows it, whose
`some` arm applies the same closure again and cases on that result: the body starts with `inc f`,
the `some` arm projects the field `b`, increments it and releases the result (a release with a
known object count), then applies `f` to `b` and reads that result by `cases` in turn
(`ClosureCasesReadyWith.projection`, `increment`, `decrementOwnedKnown` and `applyCases` in the
arm). -/
def applyTwiceSame (f : Nat → Option Nat) (a : Nat) : Nat :=
  match f a with
  | some b => match f b with | some c => c | none => 0
  | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwiceSame

/-- The same with a second closure parameter `g` in the `some` arm. -/
def applyTwiceOther (f g : Nat → Option Nat) (a : Nat) : Nat :=
  match f a with
  | some b => match g b with | some c => c | none => 0
  | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwiceOther

/-- Three closure applications, each read by the `cases` that follows it in the `some` arm of the
one before. -/
def applyThrice (f : Nat → Option Nat) (a : Nat) : Nat :=
  match f a with
  | some b => match f b with
    | some c => match f c with | some d => d | none => 2
    | none => 1
  | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThrice

/-- A second application of `f` in both arms, the `none` arm on the parameter again. -/
def applyTwiceBoth (f : Nat → Option Nat) (a : Nat) : Nat :=
  match f a with
  | some b => match f b with | some c => c | none => 1
  | none => match f a with | some c => c | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwiceBoth

/-- `applyTwiceSame` at `List Nat`, whose fields are objects. -/
def applyTwiceList (f : List Nat → Option (List Nat)) (a : List Nat) : List Nat :=
  match f a with
  | some b => match f b with | some c => c | none => []
  | none => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwiceList

/-- `applyTwiceSame` on `Except String Nat`. -/
def applyTwiceExcept (f : Nat → Except String Nat) (a : Nat) : Nat :=
  match f a with
  | .ok b => match f b with | .ok c => c | .error _ => 1
  | .error _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwiceExcept

/-- A closure application of a copy of a parameter whose result is the discriminant of the
`cases` that follows it (`Option.getD`): the body starts with `inc a`, the `none` arm returns `a`
and the `some` arm releases `a` and returns the field of the result. -/
def applyGetD (f : List Nat → Option (List Nat)) (a : List Nat) : List Nat := (f a).getD a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyGetD

/-- The same at `Nat`: `a`, which the application consumes, is owned whatever its type, so the
release in the `some` arm is read as well. -/
def applyGetDNat (f : Nat → Option Nat) (a : Nat) : Nat := (f a).getD a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyGetDNat

/-- `Option.guard` at `List Nat`: the body copies `a` (`inc a`), applies `p` to it, unboxes the
`Bool` result and branches on it; the `false` arm releases `a` and the `true` arm returns it in
`some`. -/
def guardList (p : List Nat → Bool) (a : List Nat) : Option (List Nat) :=
  if p a then some a else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guardList

/-- `guardList` at `Option Nat`. -/
def guardOption (p : Option Nat → Bool) (a : Option Nat) : Option (Option Nat) :=
  if p a then some a else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guardOption

/-- A release in the `false` arm of the owned parameter `a : Nat`, which no closure application
consumes and which is not of a constructor type: rejected. -/
def pickNat (p : Bool → Bool) (c : Bool) (a : Nat) : Option Nat :=
  if p c then some a else none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.pickNat (witness value (hole)): let _x.5 := p.1 _uniq.4; the residual CertiLean.Tactic.ClosureParameterTests.pickNat.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pickNat.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady pickNat.certified.input.programCertificate pickNat.certified.program (EndToEnd.dispatcher pickNat.certified.program) EndToEnd.dispatcherIds [pickNat.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [pickNat.certified.declaration])) pickNat.certified.input.functions (pickNat.certified.ready.callee pickNat.certified.program (EndToEnd.dispatcher pickNat.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickNat
example := (pickNat.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- `pickNat` at `List Nat`, a constructor type: certified. -/
def pickList (p : Bool → Bool) (c : Bool) (a : List Nat) : Option (List Nat) :=
  if p c then some a else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickList

/-- `Option.guard` at a type variable: `guardAny` calls `guardAny._redArg`, which applies `p` to
`a` and releases `a` in the `false` arm. -/
def guardAny {α : Type} (p : α → Bool) (a : α) : Option α :=
  if p a then some a else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guardAny

/-- `pickNat` at a type variable: the callee `pickAny._redArg` releases `a` and applies nothing to
it: rejected. -/
def pickAny {α : Type} (p : Bool → Bool) (c : Bool) (a : α) : Option α :=
  if p c then some a else none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.pickAny (witness hole): let _x.13 := CertiLean.Tactic.ClosureParameterTests.pickAny._redArg p.10 c.11 a.12; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLean.Tactic.ClosureParameterTests.pickAny.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pickAny.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady pickAny.certified.input.programCertificate pickAny.certified.program (EndToEnd.dispatcher pickAny.certified.program) EndToEnd.dispatcherIds [pickAny.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [pickAny.certified.declaration])) pickAny.certified.input.functions (pickAny.certified.ready.callee pickAny.certified.program (EndToEnd.dispatcher pickAny.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickAny

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickAny
example := (pickAny.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- `compareOfLessAndEq` at a type variable: `compareAny` calls `compareAny._redArg`, which
cases on the `x < y` instance and applies the equality instance to `x` and `y` in an arm of that
block, so `x` and `y` are owned although their type is a type variable. Certified. -/
def compareAny {α : Type} (x y : α) [LT α] [Decidable (x < y)] [DecidableEq α] : Ordering :=
  if x < y then Ordering.lt else if x = y then Ordering.eq else Ordering.gt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean compareAny

/-- `compareOfLessAndEq` at `Nat` with the equality as a closure parameter, the shape without
`_redArg`: a `Bool` case on the `x < y` instance at the head of the body, whose `false` arm
applies `eq` to `x` and `y` and whose `true` arm releases `eq`, `y` and `x`. Certified. -/
def compareNatWith (x y : Nat) [Decidable (x < y)] (eq : Nat → Nat → Bool) : Ordering :=
  if x < y then Ordering.lt else if eq x y then Ordering.eq else Ordering.gt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean compareNatWith

/-- `Option` equality with the element equality as a closure parameter: a `cases` on `o` whose
`some` arm holds a second `cases`, on `p`, whose `some` arm applies `beq`: a tree of blocks on
the parameters `o` and `p`, both tagged. Certified. -/
def beqOptNat2 (beq : Nat → Nat → Bool) (o p : Option Nat) : Bool :=
  match o with
  | none => false
  | some x => match p with
    | none => false
    | some y => beq x y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beqOptNat2

/-- The same with `default` arms, as `instBEqOption` compiles: the `none` arm of the block on the
first `Option` releases `beq` before its block on the second one. Certified. -/
def beqOptionNat (beq : Nat → Nat → Bool) : Option Nat → Option Nat → Bool
  | none, none => true
  | some x, some y => beq x y
  | _, _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beqOptionNat

/-- A tree of three blocks, one per `Option` parameter. Certified. -/
def beqOpt3 (f : Nat → Nat → Nat → Bool) (o p q : Option Nat) : Bool :=
  match o with
  | none => false
  | some x => match p with
    | none => false
    | some y => match q with
      | none => true
      | some z => f x y z

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beqOpt3

/-- The shape of a match splitter on two lists, its alternatives as closure parameters: the
`nil` arm of the block on the first list applies `h1` to the second list, which the block in the
`cons` arm reads; that arm releases `h1` before its block. Certified. -/
def mergeSplit (xs ys : List Nat) (h1 h2 : List Nat → Nat)
    (h3 : Nat → List Nat → Nat → List Nat → Nat) : Nat :=
  match xs, ys with
  | [], ys => h1 ys
  | xs, [] => h2 xs
  | x :: xs, y :: ys => h3 x xs y ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mergeSplit

-- The claims of `beqOptNat2`, `beqOptionNat`, `beqOpt3` and `mergeSplit`, whose heads are trees
-- of `cases` blocks: their certificates are at the pointed closure relation.
open Lean Meta in
run_meta do
  let mut unexpected := #[]
  for name in [``beqOptNat2, ``beqOptionNat, ``beqOpt3, ``mergeSplit] do
    let info ← getConstInfo (name ++ `certified ++ `refines)
    let head ← forallTelescope info.type fun _ body => pure body.getAppFn.constName?
    unless head == some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines do
      unexpected := unexpected.push (name, head)
  unless unexpected.isEmpty do throwError "unexpected claims {unexpected}"

/-- The inner block matches a field of `Option (Option Nat)`. Its arm applies the
closure to the nested field. -/
def beqOptOpt (beq : Nat → Nat → Bool) (o : Option (Option Nat)) (y : Nat) : Bool :=
  match o with
  | some (some x) => beq x y
  | _ => false

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ClosureParameterTests.beqOptOpt
-/
#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean_before_passes beqOptOpt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beqOptOpt
example := (beqOptOpt.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ .none true (asked := []))

end CertiLean.Tactic.ClosureParameterTests
