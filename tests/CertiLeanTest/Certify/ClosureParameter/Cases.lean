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
# Applications of a closure parameter in the arms of a `cases`

The bodies of `ClosureParameter` with a branch on a parameter at the head: the closure route
(`Counted.certifyClosure`) reads the block and the releases in its arms.

* `optApply` (`match x with | none => f 0 | some a => f a` on a borrowed `x : @& Option Nat`) and
  `listApply` (the same on `x : @& List Nat`) begin with a `cases` on a parameter of object type
  whose arms apply the closure parameter, the second arm to the field it projects: the closure
  route reads the block as `ClosureCasesReadyWith.objectCases` on the `lean_obj_tag` route, with the
  claim `EndToEnd.ModuleEntryClosureOwnedUnkeptRefines` (they keep no parameter, so the run from
  reached memories asks no `ArgumentsReady`) from callers whose argument of `x` is a
  constructor value (`ObjectTagDiscriminant`, which `.tagged 0` is in every state:
  `optApply_tagged`), so they are certified. `optApplyOwned`, the same on an owned `x`, releases
  `x` after the projection by `lean_dec_ref_known` (`dec[ref][1 objs]`): the owned arm reads it as
  `ClosureOwnedBodyReady.decrementKnown`, so it is certified too. `optBind` (`none => none`)
  releases the closure parameter `f` at the head of its first arm (`dec f`, a value of no
  constructor): the arm reads it as `ClosureCasesReadyWith.decrementShared`, with the claim from
  callers whose argument of `f` is shared (`SharedValues`: an object of no constructor whose
  count exceeds the number of arguments that name it, which the closure of count 2 of
  `State.sharedClosure` is), so it is certified. It keeps no parameter, so its claim
  `EndToEnd.ModuleEntryClosureOwnedUnkeptRefines` also runs, with no `ArgumentsReady`, from every
  memory reached from the initial memory by closure placements
  (`EndToEnd.ModuleEntryClosureOwnedRefinesAt.reached`,
  `EndToEnd.ModuleEntryClosureOwnedInitialRefines.reachedRefines` and
  `EndToEnd.ModuleEntryClosureOwnedReachedRefines.unkept`, one example of those general
  theorems); `optEither` releases in each arm the closure parameter that the arm does not apply,
  then applies the other one, and is certified the same way. `optAll` (`Option.all` by equations)
  has an owned parameter that its type does not name
  (the binder of the arrow is `a`, the compiler names the parameter `x`): the closure route finds
  the parameter's type by its position (`Counted.paramDomain?`), so its `some` arm releases it by
  `lean_dec_ref_known`, applies `p` and unboxes the `Bool` result, and it is certified.
  `applyThenBind` binds `g 0` before its `match`, but the compiler moves that application into
  the `some` arm, so its body begins with the `cases` on `x`, whose `none` arm releases both
  closure parameters. It projects nothing: the closure route takes it at the inline-closure header
  by the `cases` on a parameter of object type (`CoveredRoute.objectCasesTop`), and it is
  certified. `casesApply` applies the closure parameter in both arms of such a `cases` and is
  certified too.
* `optRun`, the shape of `optApply` at a closure `f : Nat → BaseIO Nat`, has the claim
  `EndToEnd.ModuleEntryClosureOwnedUnkeptRefines`, which also relates the C arguments to the
  non-void entries of the arguments, so it is certified. One example; the claim has this form for
  every program.
* `pickApply` (`if b then f a else g a`) releases in each arm of its `Bool` case the owned
  closure parameter that the arm does not apply, which no argument shares. Its head has releases
  and no projection (`Counted.releasesClosure`), so it is evaluated at the inline-closure header
  after the other routes of that header, where the closure route reads the case as
  `ClosureOwnedBodyReady.scalarIf` and each release as `ClosureOwnedBodyReady.decrement` of a
  closure (`Counted.closureParam`), with the claim `EndToEnd.ModuleEntryClosureOwnedRefines` at
  `closures := true`, from callers whose arguments of `f` and `g` are `ArgumentsReady` at
  `closures := true` (a counted object they reach may be a closure, which a release may free): it
  is certified. `optSplit` releases the same way in the arms of a `cases` on an owned `Option`,
  after the projection of the field. `pickPairApply` releases in each arm the owned pair that it
  does not pass to the closure, a parameter of a constructor type, and is certified the same way
  at `closures := false`. `pickArrayApply`, the same on arrays, which are neither of a
  constructor type nor closures, is certified too: an array that an arm applies the closure to is
  owned whatever its type (`Counted.releasedParams` at `applied`).
* `diteApply` (`if p then q () else r ()` at a `Decidable p` instance) and `diteProofApply` (the
  same at `dite`, the branches taking the proof) are moved by the compiler into a callee `_redArg`
  without the erased proposition whose body is the `Bool` case with a release in each arm; the
  body is one `ClosureOwnedBodyReady.ownedCall` of that callee, as for `mapRevAt`: both are
  certified.
* `ordSplitApply` (a `match` on an `Ordering` with three arms) releases in each arm the two closure
  parameters that the arm does not apply; the emitter lowers the block to a C `switch`, which the
  closure route reads as `ClosureOwnedBodyReady.scalarSwitch`: it is certified.
  `ordSplitArrayApply`, the same on arrays, is certified the same way as `pickArrayApply`.
-/

namespace CertiLean.Tactic.ClosureParameterTests

/-- A `cases` on a borrowed `Option` whose arms apply a `BaseIO` closure, at a void parameter. -/
def optRun (x : @& Option Nat) (f : Nat → BaseIO Nat) : BaseIO Nat :=
  match x with
  | none => f 0
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optRun

/-- A `cases` on a borrowed `Option` parameter at the head, each arm applying the closure
parameter; the `some` arm applies it to the field it projects. -/
def optApply (x : @& Option Nat) (f : Nat → Nat) : Nat :=
  match x with
  | none => f 0
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optApply

/-- The premise that the claim of `optApply` adds for `x` holds at the boxed `none`: `.tagged 0`
is a constructor value in every state. -/
theorem optApply_tagged (state : CertiLean.Runtime.State) :
    CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant state (.tagged 0) :=
  .tagged 0 (by decide)

/-- A `cases` on a borrowed `List` parameter at the head, each arm applying the closure
parameter. -/
def listApply (x : @& List Nat) (f : Nat → Nat) : Nat :=
  match x with
  | [] => f 0
  | a :: _ => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean listApply

/-- `optApply` on an owned `Option`: the `some` arm releases `x` by `lean_dec_ref_known`. -/
def optApplyOwned (x : Option Nat) (f : Nat → Nat) : Nat :=
  match x with
  | none => f 0
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optApplyOwned

/-- A `cases` on a borrowed `Option` parameter at the head whose `none` arm releases the unused
closure parameter. -/
def optBind (x : @& Option Nat) (f : Nat → Option Nat) : Option Nat :=
  match x with
  | none => none
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optBind

-- The claims of `optRun`, `optApply` and `listApply`, whose heads are one `cases` block and which
-- keep no parameter: `ModuleEntryClosureOwnedUnkeptRefines`.
open Lean Meta in
run_meta do
  let mut unexpected := #[]
  for name in [``optRun, ``optApply, ``listApply] do
    let info ← getConstInfo (name ++ `certified ++ `refines)
    let head ← forallTelescope info.type fun _ body => pure body.getAppFn.constName?
    unless head == some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines do
      unexpected := unexpected.push (name, head)
  unless unexpected.isEmpty do throwError "unexpected claims {unexpected}"

-- The claim of `optBind`, whose head is one `cases` block and which keeps no parameter, is
-- `ModuleEntryClosureOwnedUnkeptRefines`: its certificate is at the pointed closure relation, so
-- the closure heap relation holds at the initial memory of the program. At the arguments
-- `[.tagged 0, .heap 0]` (`x = none` and the closure `f`) and the state `State.sharedClosure`, a
-- closure object of count 2, the premise of its `ModuleEntryClosureOwnedRefinesAt` part on the
-- closure parameter that its `none` arm releases is the instance
-- `State.sharedClosure_sharedValues`.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``optBind.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines do
      throwError "optBind: unexpected claim {body}"
    let some reached ← unfoldDefinition? body | throwError "optBind: the claim does not unfold"
    let some initial ← unfoldDefinition? reached.appFn!.appArg!
      | throwError "optBind: the claim does not unfold"
    let some claim ← unfoldDefinition? initial.appArg!
      | throwError "optBind: the claim does not unfold"
    let value := mkConst ``CertiLean.Runtime.Value
    let arguments ← mkListLit value
      [← mkAppM ``CertiLean.Runtime.Value.tagged #[toExpr (0 : Nat)],
        ← mkAppM ``CertiLean.Runtime.Value.heap #[toExpr (0 : Nat)]]
    let locals ← withLocalDeclD `x (mkConst ``Lean.FVarId) fun x => do
      mkLambdaFVars #[x] (← mkAppOptM ``Option.none #[value])
    let state := mkApp (mkConst ``CertiLean.Runtime.State.sharedClosure) locals
    let claim ← instantiateForall claim #[arguments, state]
    let shared ← inferType
      (mkApp (mkConst ``CertiLean.Runtime.State.sharedClosure_sharedValues) locals)
    forallTelescope claim fun premises _ => do
      unless ← isDefEq (← inferType premises[6]!) shared do
        throwError "optBind: the shared arguments differ"

-- The `ModuleEntryClosureOwnedRefinesAt` part of the claim of `optBind`, at every premise of the
-- certificate, gives `EndToEnd.ClosureReachedRun` through
-- `EndToEnd.ModuleEntryClosureOwnedRefinesAt.reached`: the Clight call runs from every memory
-- reached from the initial memory of its program by closure placements
-- (`EndToEnd.ClosureEntryReached`), with no premise on the counts or the closure heap relation at
-- that memory. The claim `EndToEnd.ModuleEntryClosureOwnedUnkeptRefines` (certify proves it by
-- `EndToEnd.ModuleEntryClosureOwnedInitialRefines.reachedRefines`, then
-- `EndToEnd.ModuleEntryClosureOwnedReachedRefines.unkept`, since `optBind` keeps no parameter)
-- states that run as its second part, with no `ArgumentsReady`. This is one example; these
-- theorems hold for every closure-owned claim.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``optBind.certified.refines
  forallTelescope info.type fun premises _ => do
    let claim ← mkAppM ``And.right
      #[← mkAppM ``And.left #[mkAppN (mkConst ``optBind.certified.refines) premises]]
    let reached ← mkAppM ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRefinesAt.reached #[claim]
    forallTelescope (← inferType reached) fun _ body => do
      unless body.getAppFn.constName? == some ``CertiLean.EndToEnd.ClosureReachedRun do
        throwError "optBind: unexpected reached run {body}"
    let some whole ← unfoldDefinition?
        (← inferType (mkAppN (mkConst ``optBind.certified.refines) premises))
      | throwError "optBind: the claim does not unfold"
    forallTelescope whole.appArg! fun _ body => do
      unless body.getAppFn.constName? == some ``CertiLean.EndToEnd.ClosureReachedRun do
        throwError "optBind: unexpected reached part {body}"

-- The initial memory of the program of every closing input is reached
-- (`EndToEnd.ClosureEntryReached.of_found` at `EndToEnd.Closing.Input.emptyInitialWorld`), so the
-- run of the claim at reached memories holds from the initial memory of the program of `optBind`,
-- where the memory invariant is derived under the restriction of the construction histories to
-- emitted closure placements and constructor objects. This holds for every closing input.
open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete in
example (input : Closing.Input) (code : Lean.Name → Value) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ allocation state, ClosureEntryReached input.program code allocation state memory :=
  ClosureEntryReached.of_found input.emptyInitialWorld code

-- The premise `SharedValues` on the closure parameter of `optBind` is met at the count 2 of `State.sharedClosure`. No
-- object at a reached memory has a count above 1 (`EndToEnd.ClosureEntryReached.sharedValues_noObject`), so there the
-- claim says nothing of a call with a closure, and the report states the premise at these memories too.
open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete in
example {program code allocation state memory}
    (reached : ClosureEntryReached program code allocation state memory) (address : Nat) :
    ¬ CertiLean.Runtime.SharedValues [.heap address] state :=
  fun shared => reached.sharedValues_noObject shared address (by simp)

/-- A `cases` on a borrowed `Option` parameter at the head whose arms each release the closure
parameter that they do not apply, then apply the other one. -/
def optEither (x : @& Option Nat) (f g : Nat → Nat) : Nat :=
  match x with
  | none => g 0
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optEither

/-- `Option.all` at `Nat` by equations, on an owned parameter without a name in its type. -/
def optAll (p : Nat → Bool) : Option Nat → Bool
  | some a => p a
  | none => true

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optAll

/-- A `Bool` case at the head whose arms each release the owned closure parameter that they do
not apply, then apply the other one. -/
def pickApply (f g : Nat → Nat) (b : Bool) (a : Nat) : Nat := if b then f a else g a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean pickApply

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pickApply.certified.refines_placed

section
open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- Release and headroom are derived for every owned construction. -/
example {s : CertiLean.Runtime.State} {vs : List SourceValue} {closures : Bool} {room : Nat}
    (built : OwnedLayout closures room s vs) (small : 1 + room < 2 ^ 31) :
    CertiLean.Runtime.ArgumentsReady vs s closures ∧ CountsFit room s :=
  built.ready small

/-- The count of a saturated string can be placed and the string held at two roots. -/
example {s : CertiLean.Runtime.State} {vs : List SourceValue} {closures : Bool} {room : Nat}
    {program code w m} (built : OwnedLayout closures room s vs)
    (placed : CountedPlacement program code w s m) (text : String) :
    let obj := { CertiLean.Runtime.HeapObject.initialString text with header.references := .stuck }
    OwnedLayout closures room (s.allocate obj).1 (.heap s.next :: .heap s.next :: vs) ∧
      ∃ final, CountedPlacement program code w.extend (s.allocate obj).1 final := by
  intro obj
  have object : OpaqueObject obj (-2147483648) := by
    refine ⟨⟨trivial, ?_⟩, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h), ?_⟩
    · exact (CertiLean.Runtime.HeapObject.initialString_valid
        (limits := CertiLean.RuntimeLimits.lean64) text).2
    · rfl
  exact ⟨built.push (extra := [.heap s.next, .heap s.next]) object (.inl rfl)
    (by simp [obj]), placed.exists_push object 8 (by decide)⟩

/-- A single-threaded opaque object cannot be put on the release list. -/
example {s : CertiLean.Runtime.State} {vs : List SourceValue} {closures : Bool} {room : Nat}
    {obj rc n} (small : 1 + room < 2 ^ 31) (opaqueObj : OpaqueObject obj rc)
    (single : obj.header.references = .singleThreaded n) :
    ¬ OwnedLayout closures room (s.allocate obj).1 (.heap s.next :: vs) := by
  intro built
  obtain ⟨o, lookup, safe⟩ := (built.ready small).1.1 s.next (.root List.mem_cons_self)
  rw [CertiLean.Runtime.State.allocate_lookup] at lookup
  cases lookup
  rw [single] at safe
  rcases safe with h | h | ⟨_, _, cascade, _⟩
  · cases h
  · cases h
  rcases cascade with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
  · exact opaqueObj.other _ _ _ h
  · exact opaqueObj.data _ _ _ h
  all_goals cases h

end

-- The arms of `pickApply` release the closure that they do not apply, an owned parameter that no
-- argument shares, so its claim is `ModuleEntryClosureOwnedRootsRefines` at `closures := true`:
-- the kept arguments are `ArgumentsReady` at `closures := true`, and the body, with no call, no
-- partial application and no head `cases` block, is certified at the pointed closure relation, so
-- the closure heap relation holds at the initial memory of the program.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``pickApply.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines do
      throwError "pickApply: unexpected claim {body}"
    unless body.getAppArgs[13]!.isConstOf ``Bool.true do
      throwError "pickApply: the claim is not at closures := true: {body}"

/-- A `cases` on an owned `Option` parameter at the head whose arms each release the closure
parameter that they do not apply, then apply the other one, the `some` arm to the field. -/
def optSplit (x : Option Nat) (h₁ : Nat → Nat) (h₂ : Unit → Nat) : Nat :=
  match x with
  | some a => h₁ a
  | none => h₂ ()

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optSplit

/-- A `Bool` case at the head whose arms each release the owned pair that they do not pass to
the closure parameter, then apply it. -/
def pickPairApply (p q : Nat × Nat) (c : Bool) (f : Nat × Nat → Nat) : Nat :=
  if c then f p else f q

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickPairApply

/-- The same on owned arrays, which are neither of a constructor type nor closures: each array is
applied in one arm and released in the other, so it is owned. Certified. -/
def pickArrayApply (a b : Array Nat) (c : Bool) (f : Array Nat → Nat) : Nat :=
  if c then f a else f b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickArrayApply

/-- A decidable proposition chooses which closure parameter to apply: the compiler moves the body
into `diteApply._redArg`, a `Bool` case whose arms each release the closure they do not apply. -/
def diteApply (p : Prop) [Decidable p] (q r : Unit → Bool) : Bool := if p then q () else r ()

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean diteApply

/-- The same at `dite`: each branch takes the proof, which is erased. -/
def diteProofApply (c : Prop) [Decidable c] (t : c → Bool) (e : ¬c → Bool) : Bool :=
  if h : c then t h else e h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean diteProofApply

/-- A `match` on an `Ordering`, lowered to a C `switch`, whose three arms each release the two
closure parameters that they do not apply. -/
def ordSplitApply (o : Ordering) (a b c : Unit → Nat) : Nat :=
  match o with
  | .lt => a ()
  | .eq => b ()
  | .gt => c ()

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordSplitApply

/-- The same on owned arrays, which are neither of a constructor type nor closures: each array is
applied in one arm and released in the others, so it is owned. Certified. -/
def ordSplitArrayApply (o : Ordering) (a b c : Array Nat) (f : Array Nat → Nat) : Nat :=
  match o with
  | .lt => f a
  | .eq => f b
  | .gt => f c

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordSplitArrayApply

/-- A `match` on a borrowed `Option` parameter after a closure application, which the compiler
moves into the `some` arm: the body begins with the `cases`, whose `none` arm releases both closure
parameters. -/
def applyThenBind (x : @& Option Nat) (f : Nat → Option Nat) (g : Nat → Nat) : Option Nat :=
  let b := g 0
  match x with
  | none => none
  | some _ => f b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenBind

/-- A `cases` on a borrowed `Option` parameter whose arms both apply the closure parameter and
project nothing. -/
def casesApply (x : @& Option Nat) (f : Nat → Nat) : Nat :=
  match x with
  | none => f 0
  | some _ => f 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean casesApply

end CertiLean.Tactic.ClosureParameterTests
