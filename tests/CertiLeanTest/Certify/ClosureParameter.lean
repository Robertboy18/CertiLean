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
# Applications of a closure the body receives

A body that applies a closure value it did not allocate, `let x := f a₁ … aₙ` with `f` a
parameter (`LetValue.fvar`), passes the line check (`Closing.lineValueCheck` takes it at 1 to
`closureMaxArgs` arguments), so the line route is selected, and the counted route certifies it
(`Counted.certifyClosure`): one `ClosureBodyReadyOn.apply` per application at the header
`EndToEnd.lp64ApplicationHeader` of its arity, then the body validator on the rest of the body.

* `applyParam` (`f a`, `lean_apply_1`) and `applyTwo` (`f a b`, `lean_apply_2`) are certified
  there, with `refines` stated as `EndToEnd.ModuleEntryClosureCountedRefinesWith` at the closure
  applications `MatchedApplyClosure call`, for every call relation `call` (the shapes of most of
  the Init/Std functions whose only blocker is a closure application).
* An example: the premises `callees`, `reads` and `results` of `applyParam.certified.refines` hold
  at the empty call relation. At that relation the source model has no run through the
  application, so the example shows only that the premises are consistent.
* `applyBoth` (two applications, `g (f a)`), `applySixteen` (16 arguments, `lean_apply_16`),
  `applyErased` (`f ◾ a`, an erased type argument, boxed by `lean_box(0)`), `applySome` (a
  constructor of the application's result) and `applyTagged` (a result of the impure type
  `tagged`) are certified the same way.
* `applyByte` unboxes the byte result of the application, `applyHalf` the `UInt16` result,
  `applyThenPick` branches on the unboxed `Bool` result and `applyBoolThen` passes it boxed to a
  second closure: `certilean` evaluates these bodies with the inline-closure header, where
  the closure route reads each unbox right after an application as a `ClosureBodyReadyOn.unbox`
  step, so it certifies them. `applyWord` unboxes a `UInt64` result, which `lean_unbox_uint64`
  reads from a boxed object and no `ClosureBodyReadyOn.unbox` step takes, so it needs the scalar heap
  of the counted route.
* `instDecidableEqLower`, the derived `DecidableEq` of a structure of one field, projects the
  fields, applies the instance parameter and unboxes its `Bool` result: certified.
* `applyLitArg` boxes a `UInt8` literal before the application: the closure route reads the
  literal as a `ClosureBodyReadyOn.scalarLiteral` step, so it is certified. `applyThenCompare` takes
  the literal and the unbox after the application the same way and stops at the following call
  of `instDecidableEqOrdering`, which no closure step takes. `applyWordArg` passes a boxed
  `UInt64` literal, a closed constant read under an `inc`: the routes before the counted route reject
  it, and the counted route certifies it.
* `applyEqVar` (`f a == b`, `lean_uint8_dec_eq`), `applyAddVar` (`f a + b`, `lean_uint8_add`) and
  `applyEqSeven` (`f a == 7`) call a `lean.h` function with a header row after the application:
  the closure route takes the call as a call target of the body after the applications, over the
  function map `Closing.moduleLinkedFunctions` at the links of the header rows, and the claim
  takes the links with their proof `Header.ExternLink`, so they are certified. `applyNatAdd`
  (`f a + a`) calls `Nat.add`, which has no header row of the line route, so the residual route
  rejects it in the phase G, with the hole at that call after the application; the counted route
  certifies it.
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
* `composeAt` (`g (f x)` at type parameters) applies `f` and `g` in the callee `_redArg` that the
  compiler makes of the body (`reduceArity` drops the erased type parameters), and the body is a
  call of it: the call is one `ClosureBodyReadyOn.ofCheckCall`, the body of the callee is certified
  by the closure steps, and `refines` is stated by
  `Closing.Input.CalleeEntryReady.entryClosureCalleesRefines` at the closure map of the callee, so
  it is certified. `compBoolAt` (`p (f x)` at a `Bool` result, the shape of
  `instDecidablePredComp`) and `compByteAt` (`g (f x)` at a `UInt8` result) unbox the result in
  the callee after the two applications, which the closure steps take at the inline-closure
  header: a body that starts with the call of a callee whose body the closure route takes there
  is evaluated with that header (`Counted.takesClosureCall`), so they are certified. `mapRevAt`
  (`g <$> a`) releases the `Functor` instance in the callee before the application: the body is
  one `ClosureOwnedBodyReady.ownedCall` of that callee (`ClosureOwnedBodyReady.ofCheckCallAt`),
  the callee's body is `ClosureCasesReadyOn.owned` with the instance as its owned parameter, at
  the pointed closure relation of the callee (`PointedClosureRelation`), and the claim is
  `headerEntryClosureOwnedCallsRefinesAt`, at the initial memory of the program
  (`ModuleEntryClosureOwnedRootsRefines`), so it is certified. `forallBoolAt` (the shape of
  `Bool.instDecidableForallOfDecidablePred`) and `decEqProdAt` (the shape of
  `instDecidableEqProd`) apply the instances inside the callee's owned head, before the releases
  in an arm of a `cases` block: the head reads the scalar steps and the applications
  (`ClosureOwnedBodyReady.unbox`, `scalarLiteral`, `box` and `apply`), and the claim takes the
  premise `ApplicationsKeepReady (MatchedApplyClosure call)`, so they are certified. So is
  `lexLtDecAt` (the shape of `Prod.lexLtDec`), whose owned head ends with `cases` blocks at two
  depths, and `ordForallAt` (the shape of `Ordering.instDecidableForallOfDecidablePred`), which
  increments the instance after an application: the owned head runs at room `0`, where an
  increment needs no room (`ClosureOwnedBodyReady.increment`), so its claim takes only
  `ApplicationsKeepReady` as well. In
  `applyAtSucc` (`f x + 1`) the callee calls `Nat.add` after the application,
  which no closure step takes (as in `applyNatAdd`), and in `applyAtWordSucc` it unboxes the
  `UInt64` result off the inline-closure header: these routes reject both in the phase G, with the
  hole at the call of the callee (`applyAtWordSucc` after the kernel evaluation, with its residual
  open). The counted route certifies both.
* `wordCall test`: the calls of a closure on one boxed scalar that keep the state and return the
  boxed `test word`, which are tagged-word calls (`wordCall_tagged`). Applying a closure of
  arity 1 to the boxed `true` is an exclusive application of them at count 1
  (`wordApplication`) and a shared one at count 2 (`sharedWordApplication`). At these calls
  `MatchedApplyClosure.keepsReady` discharges the premise `ApplicationsKeepReady` of the claims of
  `forallBoolAt` and `ordForallAt`: two examples state these claims with only the callee
  premise `CalleesRun` left. The premise is proved for every relation of tagged-word calls;
  `wordCall` is one example. The callee premise needs a generated function of the program for
  the function that the closure names, and these programs hold none:
  `CertiLeanTest.Header.ApplyThen` discharges it in a program that holds one
  (`NatIdTable.calleesRun`), at an exclusive and at a shared application. At the calls
  `wordCall fun _ => 1`, which return the boxed `1`, `MatchedApplyClosure.returnsConstructors`
  gives `ApplicationsReturnConstructors`, the premise of `ClosureCasesReadyWith.applyCases` that
  every application returns a constructor value: one example of a relation that meets it.
* `applyMany` applies a closure to 17 arguments, above `closureMaxArgs`, where the emitter calls
  `lean_apply_m` on an argument array: the line check rejects it, so it stays in the phase S,
  outside any route of `lean_apply_n`.
* Three examples: the line check takes `let y := f a; return y` (`Closing.lineValueCheck` takes
  the application of a bound closure to between 1 and `closureMaxArgs` bound arguments), and
  rejects it at 17 arguments and when `f` is not bound.
* `runWorld` (`x : BaseIO Nat`, returned as is) applies the closure `x` to the world token, a void
  parameter that the C function does not take: the claim
  `EndToEnd.ModuleEntryClosureCountedRefinesWith` relates the C arguments to the non-void entries
  of the arguments (`nonvoidEntries`), so it is certified, and an example states that claim at the
  empty call relation. One example; the claim has this form for every program.
* `optRun`, the shape of `optApply` at a closure `f : Nat → BaseIO Nat`, has the claim
  `EndToEnd.ModuleEntryClosureOwnedUnkeptRefines`, which also relates the C arguments to the
  non-void entries of the arguments, so it is certified. One example; the claim has this form for
  every program.
* `entryCountedRefines_of_closureApplication`: for every checked program, Clight function,
  declaration, headroom and arity table, a body that starts with a closure application meets
  `EndToEnd.EntryCountedRefines`, because its source model (`Source.Model.prims`, whose
  `applyClosure` is empty) has no run through the application. This covers all programs. The counted
  route therefore states the claim at closure applications that have runs
  (`MatchedApplyClosure call`, under the premises `callees`, `reads` and `results` on the calls
  of `call`); a claim at `EntryCountedRefines` would hold of every C function.
-/

namespace CertiLean.Tactic.ClosureParameterTests

/-- A closure parameter applied to one argument. -/
def applyParam (f : Nat → Nat) (a : Nat) : Nat := f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyParam

/-- A closure parameter applied to two arguments. -/
def applyTwo (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwo

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
  CertiLean.EndToEnd in
/-- The premises of `applyParam.certified.refines` hold at the empty call relation, where the
conclusion has no source run through the application. At a code map that points every function
to the block of its emitted C function (`pointers`), the claim keeps the closure blocks;
`ModuleEntryClosureCountedRefinesAt.toWith` drops them at the return. -/
example {code : Name → Value}
    (pointers :
      ∀ {f : Name} {info : CertiLean.EmitC.Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (applyParam.certified.ready.callee applyParam.certified.program
              (ClosureApplicationRuntimeLayer.extend applyParam.certified.program
                (dispatcher applyParam.certified.program))).directContext
            CertiLean.EmitC.LP64ClightContext.context f info)
        block,
        (clightModel applyParam.certified.program
              (ClosureApplicationRuntimeLayer.extend applyParam.certified.program
                (dispatcher applyParam.certified.program))).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ModuleEntryClosureCountedRefinesWith applyParam.certified.program
      (ClosureApplicationRuntimeLayer.extend applyParam.certified.program
        (dispatcher applyParam.certified.program))
      dispatcherIds (GlobalInfo.ofDecls [applyParam.certified.declaration]) []
      applyParam.certified.function applyParam.certified.declaration applyParam.certified.code code 0
      (MatchedApplyClosure fun _ _ _ _ _ => False) :=
  (applyParam.certified.refines (fun _ _ _ _ _ empty => empty.elim)
    (fun _ _ _ _ _ empty => empty.elim) (fun empty => empty.elim) pointers).1.2.toWith

/-- A `BaseIO` action run on the world token: the closure `x` applied at a void parameter. -/
def runWorld (x : BaseIO Nat) : BaseIO Nat := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean runWorld

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
  CertiLean.EndToEnd in
/-- The claim of `runWorld`, whose world parameter is void, at the empty call relation. At a code
map that points every function to the block of its emitted C function (`pointers`), the claim
keeps the closure blocks; `ModuleEntryClosureCountedRefinesAt.toWith` drops them at the return. -/
example {code : Name → Value}
    (pointers :
      ∀ {f : Name} {info : CertiLean.EmitC.Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (runWorld.certified.ready.callee runWorld.certified.program
              (ClosureApplicationRuntimeLayer.extend runWorld.certified.program
                (dispatcher runWorld.certified.program))).directContext
            CertiLean.EmitC.LP64ClightContext.context f info)
        block,
        (clightModel runWorld.certified.program
              (ClosureApplicationRuntimeLayer.extend runWorld.certified.program
                (dispatcher runWorld.certified.program))).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ModuleEntryClosureCountedRefinesWith runWorld.certified.program
      (ClosureApplicationRuntimeLayer.extend runWorld.certified.program
        (dispatcher runWorld.certified.program))
      dispatcherIds (GlobalInfo.ofDecls [runWorld.certified.declaration]) []
      runWorld.certified.function runWorld.certified.declaration runWorld.certified.code code 0
      (MatchedApplyClosure fun _ _ _ _ _ => False) :=
  (runWorld.certified.refines (fun _ _ _ _ _ empty => empty.elim)
    (fun _ _ _ _ _ empty => empty.elim) (fun empty => empty.elim) pointers).1.2.toWith

/-- A `cases` on a borrowed `Option` whose arms apply a `BaseIO` closure, at a void parameter. -/
def optRun (x : @& Option Nat) (f : Nat → BaseIO Nat) : BaseIO Nat :=
  match x with
  | none => f 0
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optRun

/-- Two closure parameters, the second applied to the result of the first. -/
def applyBoth (f g : Nat → Nat) (a : Nat) : Nat := g (f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyBoth

/-- A closure parameter applied to 16 arguments, `closureMaxArgs` (`lean_apply_16`). -/
def applySixteen (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat) (a b c d e g h i j k l m n o p q : Nat) : Nat :=
  f a b c d e g h i j k l m n o p q

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applySixteen

/-- A closure parameter applied to an erased type argument and a variable (`f ◾ a`). -/
def applyErased (f : (α : Type) → α → α) (a : Nat) : Nat := f Nat a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyErased

/-- A constructor of the result of a closure application. -/
def applySome (f : Nat → Nat) (a : Nat) : Option Nat := some (f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applySome

/-- A closure application whose result is an instance of `Lean.Order.CCPO`, a class whose fields
are a relation and proofs, all erased, so the result has the impure type `tagged`. -/
@[instance_reducible] def applyTagged (inst : (α : Type) → Lean.Order.CCPO (Option α)) :
    Lean.Order.CCPO (Option Nat) :=
  inst Nat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTagged

/-- A closure application whose byte result is unboxed after it. -/
def applyByte (f : Nat → UInt8) (a : Nat) : UInt8 := f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean applyByte

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms applyByte.certified.refines_placed

/-- A closure application whose `UInt16` result is unboxed after it. -/
def applyHalf (f : Nat → UInt16) (a : Nat) : UInt16 := f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyHalf

/-- A branch on the unboxed `Bool` result of a closure application to a borrowed argument. -/
def applyThenPick (p : Nat → Bool) (a : @& Nat) : Nat := if p a then 1 else 2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenPick

/-- The `Bool` result of one closure application passed to a second closure. -/
def applyBoolThen (p : Nat → Bool) (q : Bool → Bool) (a : @& Nat) : Bool := q (p a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyBoolThen

/-- A closure application whose `UInt64` result is unboxed after it, by `lean_unbox_uint64`. -/
def applyWord (f : Nat → UInt64) (a : Nat) : UInt64 := f a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyWord (witness hole): let _x.3 := f.1 a.2; the residual CertiLean.Tactic.ClosureParameterTests.applyWord.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ applyWord.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady applyWord.certified.input.programCertificate applyWord.certified.program (EndToEnd.dispatcher applyWord.certified.program) EndToEnd.dispatcherIds [applyWord.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [applyWord.certified.declaration])) applyWord.certified.input.functions (applyWord.certified.ready.callee applyWord.certified.program (EndToEnd.dispatcher applyWord.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyWord

/-- A boxed `UInt8` literal passed to a closure application. -/
def applyLitArg (f : UInt8 → Nat) : Nat := f 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyLitArg

/-- A structure of one field with a derived `DecidableEq`: the instance projects the two fields,
applies the instance parameter to them and unboxes the `Bool` result. -/
structure Lower (α : Type) where
  lower : α
deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqLower

/-- A decision on an `Ordering` result: a literal and the unbox after the application, then a call
of `instDecidableEqOrdering`. -/
def applyThenCompare (cmp : Nat → Nat → Ordering) (a b : Nat) :
    Decidable (cmp a b = .lt) := inferInstance

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyThenCompare (witness value (hole), without node checks): let _x.7 := instDecidableEqOrdering _uniq.6 _uniq.5; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean applyThenCompare

/-- A boxed `UInt64` literal, a closed constant that `lean_unbox_uint64` would read, passed to a
closure application. -/
def applyWordArg (f : UInt64 → Nat) : Nat := f 5

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyWordArg (witness read (rc (hole)), without node checks): let _x.5 := f.3 _uniq.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyWordArg

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyWordArg
example := fun value typed => (applyWordArg.certified.refines value typed :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := false, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _)

/-- `lean_uint8_dec_eq` on the unboxed byte result of a closure application and a parameter. -/
def applyEqVar (f : Nat → UInt8) (a : Nat) (b : UInt8) : Bool := f a == b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyEqVar

/-- `lean_uint8_add` on the unboxed byte result of a closure application and a parameter. -/
def applyAddVar (f : Nat → UInt8) (a : Nat) (b : UInt8) : UInt8 := f a + b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAddVar

/-- `lean_uint8_dec_eq` on the unboxed byte result of a closure application and a literal. -/
def applyEqSeven (f : Nat → UInt8) (a : Nat) : Bool := f a == 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyEqSeven

/-- `Nat.add` on the result of a closure application, which has no header row of the line route. -/
def applyNatAdd (f : Nat → Nat) (a : Nat) : Nat := f a + a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyNatAdd (witness hole, without node checks): let _x.4 := Nat.add _uniq.3 a.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyNatAdd

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNatAdd
example := (applyNatAdd.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _)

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
    _ _ _ _ _ _ _ _ _ _ _ _)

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
    _ _ _ _ _ _ _ _ _ _ _ _)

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
    _ _ _ _ _ _ _ _ _ _ _ _ false true)

/-- A closure parameter applied to 17 arguments, past `closureMaxArgs`. -/
def applyMany (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat) (a : Nat) : Nat :=
  f a a a a a a a a a a a a a a a a a

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let _x.3 := f.1 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 is not an erased value, a small natural literal or a scalar literal
  line: let _x.3 := f.1 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2: a closure application to 17 arguments, which the line route takes only to between 1 and 16
-/
#guard_msgs (drop warning, all) in
certilean applyMany

/-- Two closure parameters applied in the callee `composeAt._redArg` that the compiler makes of
the body by dropping the erased type parameters (`reduceArity`): the body of `composeAt` is a call
of it, one `ClosureBodyReadyOn.ofCheckCall`. -/
def composeAt {α β γ : Type} (g : β → γ) (f : α → β) (x : α) : γ := g (f x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean composeAt

/-- `p (f x)` at type parameters, the shape of `instDecidablePredComp`: the callee
`compBoolAt._redArg` applies both closures and unboxes the `Bool` result, a
`ClosureBodyReadyOn.unbox` step of the inline-closure header; the body, a call of the callee, is
evaluated with that header (`Counted.takesClosureCall`), so it is certified. -/
def compBoolAt {α β : Type} (p : β → Bool) (f : α → β) (x : α) : Bool := p (f x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean compBoolAt

/-- `g (f x)` at type parameters with a `UInt8` result, unboxed in the callee: certified the same
way. -/
def compByteAt {α β : Type} (g : β → UInt8) (f : α → β) (x : α) : UInt8 := g (f x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean compByteAt

/-- `g <$> a` at type parameters: the callee `mapRevAt._redArg` projects `map` out of the
`Functor` instance and releases the instance before the application; the caller passes the
instance it owns to that call, which the owned-call route of the closure claim takes, so it is
certified. -/
def mapRevAt {F : Type → Type} [Functor F] {α β : Type} (a : F α) (g : α → β) : F β := g <$> a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mapRevAt

/-- The callee `applyAtSucc._redArg` calls `Nat.add` after the application. -/
def applyAtSucc {α : Type} (f : α → Nat) (x : α) : Nat := f x + 1

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyAtSucc (witness hole, without node checks): let _x.9 := CertiLean.Tactic.ClosureParameterTests.applyAtSucc._redArg f.7 x.8; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyAtSucc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAtSucc
example := (applyAtSucc.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _)

/-- The callee `applyAtWordSucc._redArg` unboxes the `UInt64` result of the application, which
the counted route reads from the scalar area of the box. -/
def applyAtWordSucc {α : Type} (f : α → UInt64) (x : α) : UInt64 := f x + 1

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyAtWordSucc (witness hole): let _x.10 := CertiLean.Tactic.ClosureParameterTests.applyAtWordSucc._redArg f.8 x.9; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLean.Tactic.ClosureParameterTests.applyAtWordSucc.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ applyAtWordSucc.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady applyAtWordSucc.certified.input.programCertificate applyAtWordSucc.certified.program (EndToEnd.dispatcher applyAtWordSucc.certified.program) EndToEnd.dispatcherIds [applyAtWordSucc.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [applyAtWordSucc.certified.declaration])) (applyAtWordSucc.certified.input.linkedFunctions applyAtWordSucc.certified.links) (applyAtWordSucc.certified.ready.callee applyAtWordSucc.certified.program (EndToEnd.dispatcher applyAtWordSucc.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyAtWordSucc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAtWordSucc

/-- `Alternative.orElse a b` at a type parameter, the shape of `instOrElseOfAlternative`: the
callee `orElseAt._redArg` projects `orElse` out of the instance and releases the instance before
the application, so the call is certified the same way as `mapRevAt`. -/
def orElseAt {f : Type → Type} [Alternative f] {α : Type} (a : f α) (b : Unit → f α) : f α :=
  Alternative.orElse a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orElseAt

/-- `pure default` at a type parameter, the shape of `instInhabitedOfMonad`: certified the same
way. -/
def pureDefaultAt {m : Type → Type} [Monad m] {α : Type} [Inhabited α] : m α := pure default

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pureDefaultAt

/-- The callee `forallBoolAt._redArg` boxes a literal, applies the instance to it (after an
increment of the instance), unboxes the result, then releases the instance in one arm of the
`cases` on the result and applies it again in the other: its owned run takes the scalar steps and
the application (`ClosureOwnedBodyReady.unbox`, `scalarLiteral`, `box` and `apply`), so the call
is certified under the premise `ApplicationsKeepReady`. -/
def forallBoolAt (p : Bool → Prop) [DecidablePred p] : Decidable (∀ b, p b) :=
  decidable_of_iff (p false ∧ p true) (by
    constructor
    · intro ⟨h₁, h₂⟩ b; cases b <;> assumption
    · intro h; exact ⟨h _, h _⟩)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean forallBoolAt

/-- `DecidableEq (α × β)` at type parameters, the shape of `instDecidableEqProd`: the callee
`decEqProdAt._redArg` takes the components of both pairs (projections and increments), releases
the pairs, applies the first instance without an increment, then releases the second instance and
the second components in one arm of the `cases` on the result and applies the second instance to
them in the other. The owned parameters of the callee are the ones that its owned head releases
and the ones that its applications consume (the first instance), so the call is certified under
the premise `ApplicationsKeepReady`. -/
def decEqProdAt {α β : Type} [DecidableEq α] [DecidableEq β] (a b : α × β) :
    Decidable (a = b) :=
  match a, b with
  | (a, b), (a', b') =>
    if h : a = a' then
      if h' : b = b' then isTrue (by subst h; subst h'; rfl)
      else isFalse (fun e => h' (Prod.mk.inj e).2)
    else isFalse (fun e => h (Prod.mk.inj e).1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean decEqProdAt

/-- `Prod.lexLt` at type parameters, the shape of `Prod.lexLtDec`: the callee `lexLtDecAt._redArg`
takes the components of both pairs, applies the instance of `<` to the first ones, releases what
is left in the arm where it holds, and in the other arm applies the instance of `=` to them and
then, in a `cases` block inside that arm, releases the second components and the last instance in
one arm and applies the last instance to them in the other. Its owned head ends with `cases`
blocks at two depths, so the call is certified under the premise `ApplicationsKeepReady`. -/
def lexLtDecAt {α β : Type} [LT α] [LT β] [DecidableEq α]
    [(a b : α) → Decidable (a < b)] [(a b : β) → Decidable (a < b)] :
    (s t : α × β) → Decidable (Prod.lexLt s t) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lexLtDecAt

/-- `∀ o : Ordering, p o`, the shape of `Ordering.instDecidableForallOfDecidablePred`: the callee
`ordForallAt._redArg` applies the instance, and in an arm of the `cases` on the result increments
it again before the next application. The owned head runs at room `0`, where the increment
needs no room (`ClosureOwnedBodyReady.increment`), so the call is certified under the premise
`ApplicationsKeepReady`. -/
def ordForallAt (p : Ordering → Prop) [DecidablePred p] : Decidable (∀ o : Ordering, p o) :=
  decidable_of_decidable_of_iff Ordering.«forall».symm

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordForallAt

-- The callees of `mapRevAt`, `forallBoolAt` and `ordForallAt` are certified at the pointed closure
-- relation of each callee, so their claims are `ModuleEntryClosureOwnedRootsRefines`: the
-- closure heap relation holds at the initial memory of the program, and every certified call
-- keeps it.
open Lean Meta in
run_meta do
  for name in [``mapRevAt, ``forallBoolAt, ``ordForallAt] do
    let info ← getConstInfo (name ++ `certified ++ `refines)
    forallTelescope info.type fun _ body => do
      unless body.getAppFn.constName? ==
          some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines do
        throwError "{name}: unexpected claim {body}"

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The calls of a closure on one boxed scalar (a `Bool`, an `Ordering`) that returns the boxed
scalar `test word`: from every state back to the same state. -/
def wordCall (test : Nat → Nat) (_function : Lean.Name)
    (arguments : List CertiLean.Runtime.Value) (state returnState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  returnState = state ∧ ∃ word, arguments = [.tagged word] ∧ result = .tagged (test word)

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The calls of `wordCall test` are tagged-word calls. -/
theorem wordCall_tagged (test : Nat → Nat) : TaggedWordCalls (wordCall test) := by
  rintro _ _ _ _ _ ⟨rfl, word, rfl, rfl⟩
  exact ⟨rfl, by simp, _, rfl⟩

/-- The closure of the function `p` of arity 1 with no fixed argument, at address 0 of the empty
state, with count 1. -/
def wordClosure : CertiLean.Runtime.State × CertiLean.Runtime.Value :=
  CertiLean.Runtime.State.empty.allocateClosure `p 1 []

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- **An exclusive application.** Applying the closure of `wordClosure`, whose count is 1, to the
boxed `true` is an exclusive application of `wordCall test`, with the boxed `test 1`. -/
theorem wordApplication (test : Nat → Nat) :
    MatchedApplyClosure (wordCall test) wordClosure.2 [.tagged 1] wordClosure.1
      (wordClosure.1.eraseObject 0) (.tagged (test 1)) :=
  .inl ⟨0, _, `p, [], rfl, CertiLean.Runtime.State.allocateClosure_lookup _ _ _ _, rfl, rfl,
    by decide, by decide, rfl, 1, rfl, rfl⟩

/-- The closure of `wordClosure` with count 2. -/
abbrev sharedWordClosure : CertiLean.Runtime.HeapObject :=
  (CertiLean.Runtime.HeapObject.initialClosure `p 1 []).withReferences (.singleThreaded 2)

/-- The state of `wordClosure` with the closure count raised to 2. -/
abbrev sharedWordState : CertiLean.Runtime.State :=
  { wordClosure.1 with heap := wordClosure.1.heap.insert 0 sharedWordClosure }

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- **A shared application.** Applying the closure of `sharedWordState` to the boxed `true` is a
shared application of `wordCall test`: the release takes the count of the closure back to 1, and the
call from there leaves it in the heap. -/
theorem sharedWordApplication (test : Nat → Nat) :
    MatchedApplyClosure (wordCall test) (.heap 0) [.tagged 1] sharedWordState
      (sharedWordState.replaceObject 0 (sharedWordClosure.withReferences (.singleThreaded 1)))
      (.tagged (test 1)) := by
  have lookup : sharedWordState.heap 0 = some sharedWordClosure :=
    CertiLean.Runtime.Heap.insert_self wordClosure.1.heap 0 sharedWordClosure
  refine .inr ⟨⟨0, sharedWordClosure, `p, [], sharedWordState, _, rfl, lookup,
    ?_, rfl, by decide, by decide, .nil _, .tail (.nonfinal lookup rfl) (.refl _ _),
    ⟨rfl, 1, rfl, rfl⟩⟩, ?_⟩
  · intro equal
    injection equal with equal
    omega
  · intro address object closure_eq found
    cases closure_eq
    cases lookup.symm.trans found
    rfl

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime in
/-- **The claim of `forallBoolAt` at applications that run.** At the calls `wordCall test` of a
closure on a boxed `Bool` (`wordApplication` and `sharedWordApplication` are applications of
them), `MatchedApplyClosure.keepsReady` discharges the premise `ApplicationsKeepReady`, and the
claim takes only the callee premise `CalleesRun`. -/
example (test : Nat → Nat) (code : Name → Value) :=
  fun callees => forallBoolAt.certified.refines (call := wordCall test) (code := code) callees
    (fun _ _ _ _ _ called _ => by rw [called.1])
    (fun called => by obtain ⟨-, -, -, rfl⟩ := called; trivial)
    (MatchedApplyClosure.keepsReady (wordCall_tagged test).keepsReady)

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime in
/-- **The claim of `ordForallAt` at applications that run.** At the calls `wordCall test` of a
closure on a boxed `Ordering`, `MatchedApplyClosure.keepsReady` discharges the premise
`ApplicationsKeepReady`. -/
example (test : Nat → Nat) (code : Name → Value) :=
  fun callees => ordForallAt.certified.refines (call := wordCall test) (code := code) callees
    (fun _ _ _ _ _ called _ => by rw [called.1])
    (fun called => by obtain ⟨-, -, -, rfl⟩ := called; trivial)
    (MatchedApplyClosure.keepsReady (wordCall_tagged test).keepsReady)

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- At the calls `wordCall test`, `MatchedApplyClosure.keepsReadyBig` gives the premise
`ApplicationsKeepReadyBig` of a closure application whose values also hold big numbers. -/
example (test : Nat → Nat) :
    CertiLean.Runtime.ApplicationsKeepReadyBig (MatchedApplyClosure (wordCall test)) :=
  MatchedApplyClosure.keepsReadyBig (wordCall_tagged test).keepsReadyOn

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The calls of a closure that consume their arguments: they release the arguments and return the
boxed scalar `test n` at `n` arguments. -/
def releaseCall (test : Nat → Nat) (_function : Lean.Name)
    (arguments : List CertiLean.Runtime.Value) (state returnState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  CertiLean.Runtime.SynchronousRelease arguments state [] returnState ∧
    result = .tagged (test arguments.length)

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The calls of `releaseCall test` are releasing calls. -/
theorem releaseCall_releasing (test : Nat → Nat) : ReleasingWordCalls (releaseCall test) := by
  rintro _ _ _ _ _ ⟨release, rfl⟩
  exact ⟨release, _, rfl⟩

/-- The closure of the function `q` of arity 1 with no fixed argument, with count 1: the fixed
argument of `heldClosure`. -/
abbrev heldObject : CertiLean.Runtime.HeapObject :=
  CertiLean.Runtime.HeapObject.initialClosure `q 1 []

/-- The closure of the function `p` of arity 2 with the fixed argument at address 0, with
count 2. -/
abbrev heldClosure : CertiLean.Runtime.HeapObject :=
  (CertiLean.Runtime.HeapObject.initialClosure `p 2 [.heap 0]).withReferences
    (.singleThreaded 2)

/-- The state with `heldObject` at address 0 and `heldClosure` at address 1. -/
abbrev heldState : CertiLean.Runtime.State :=
  { CertiLean.Runtime.State.empty with
    heap := (CertiLean.Runtime.Heap.empty.insert 0 heldObject).insert 1 heldClosure, next := 2 }

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- **A shared application that releases an object.** Applying the closure of `heldState` to the
boxed `true` is a shared application of `releaseCall test`: the fixed argument goes to count 2, the
count of the closure goes back to 1, and the call releases the fixed argument back to count 1. -/
theorem heldApplication (test : Nat → Nat) :
    ∃ finalState, MatchedApplyClosure (releaseCall test) (.heap 1) [.tagged 1] heldState
      finalState (.tagged (test 2)) ∧ finalState.heap 0 = heldState.heap 0 := by
  have objectLookup : heldState.heap 0 = some heldObject := rfl
  have closureLookup : heldState.heap 1 = some heldClosure := rfl
  have bumpedLookup : (heldState.replaceObject 0 (heldObject.withReferences
      (heldObject.header.references.increment 1))).heap 1 = some heldClosure := rfl
  have releasedLookup : ((heldState.replaceObject 0 (heldObject.withReferences
      (heldObject.header.references.increment 1))).replaceObject 1
      (heldClosure.withReferences (.singleThreaded 1))).heap 0 =
      some (heldObject.withReferences (heldObject.header.references.increment 1)) := rfl
  refine ⟨_, .inr ⟨⟨1, heldClosure, `p, [.heap 0], _, _, rfl, closureLookup, ?_, rfl,
    by decide, by decide, .cons (.heap objectLookup) (.nil _),
    .tail (.nonfinal bumpedLookup rfl) (.refl _ _),
    ⟨.tail (.nonfinal releasedLookup rfl) (.tail (.tagged 1 [] _) (.refl _ _)), rfl⟩⟩, ?_⟩, ?_⟩
  · intro equal
    injection equal with equal
    omega
  · intro address object closure_eq found
    cases closure_eq
    cases closureLookup.symm.trans found
    rfl
  · rfl

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime in
/-- **The claim of `ordForallAt` at applications that release objects.** At the calls
`releaseCall test`, which consume their arguments (`heldApplication` is an application of them
that increments an object and releases it), `MatchedApplyClosure.keepsReady` at
`ReleasingWordCalls` discharges the premise `ApplicationsKeepReady`. The callee premise
`callees` stays open:
the program of `ordForallAt` holds no generated function for the closure to name. -/
example (test : Nat → Nat) (code : Name → Value) :=
  fun callees => ordForallAt.certified.refines (call := releaseCall test) (code := code) callees
    (fun _ _ _ _ _ called fvarId => called.1.preserves_read fvarId)
    (fun called => by obtain ⟨-, rfl⟩ := called; trivial)
    (MatchedApplyClosure.keepsReady (releaseCall_releasing test).keepsReady)

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- **Applications of releasing calls keep what they do not reach.** At the calls
`releaseCall test`, which have the shared application `heldApplication`,
`MatchedApplyClosure.keepsUnreached` at `ReleasingWordCalls.keepsUnreached` gives
`ApplicationsKeepUnreached`: every application keeps the objects that its closure, its arguments
and the rest of the frame do not reach, and its result and the frame still do not reach them. -/
example (test : Nat → Nat) : ApplicationsKeepUnreached (MatchedApplyClosure (releaseCall test)) :=
  MatchedApplyClosure.keepsUnreached (releaseCall_releasing test).keepsUnreached

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- **Applications of calls that return constructor values.** At the calls `wordCall fun _ => 1`,
which return the boxed `1` (`wordApplication` and `sharedWordApplication` are applications of
calls of this form), `MatchedApplyClosure.returnsConstructors` gives
`ApplicationsReturnConstructors`: every application returns a constructor value. -/
example : ApplicationsReturnConstructors (MatchedApplyClosure (wordCall fun _ => 1)) :=
  MatchedApplyClosure.returnsConstructors fun _ _ _ _ _ called => by
    obtain ⟨-, -, -, rfl⟩ := called
    exact .tagged 1 (by decide)

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms wordCall_tagged wordApplication sharedWordApplication releaseCall_releasing
  heldApplication

open Lean Lean.Compiler.LCNF in
/-- The line check takes `let y := f a; return y`. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`f⟩, ⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩)) = true := rfl

open Lean Lean.Compiler.LCNF in
/-- The line check rejects the application of `f` to 17 arguments, past `closureMaxArgs`. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`f⟩, ⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ (Array.replicate 17 (.fvar ⟨`a⟩))⟩
      (.return ⟨`y⟩)) = false := rfl

open Lean Lean.Compiler.LCNF in
/-- The line check rejects the application of a variable bound by no `let` or parameter. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩)) = false := rfl

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete in
/-- A body that starts with a closure application meets `EntryCountedRefines` at every checked
program and Clight function: the source model has no run through the application. -/
theorem entryCountedRefines_of_closureApplication (program : CheckedProgram)
    (function : CertiLean.CompCert.V318.Clight.Function) (declaration : Decl .impure)
    (headroom : Nat) (globals : GlobalInfo) {decl : LetDecl .impure} {next : Code .impure}
    {closure : FVarId} {arguments : Array (Arg .impure)}
    (value_eq : decl.value = .fvar closure arguments) :
    CertiLean.EndToEnd.EntryCountedRefines program function declaration (.let decl next)
      headroom globals := by
  intro _ _ _ _ _ _ _ execution
  obtain ⟨_, _, step, _⟩ := (CertiLean.Exec.let_iff _ _ _ _ _ _).mp execution
  rw [value_eq] at step
  obtain ⟨_, _, _, _, apply⟩ := CertiLean.Runtime.evalLet_closureApply_data step
  exact apply.elim

/--
info: 'CertiLean.Tactic.ClosureParameterTests.entryCountedRefines_of_closureApplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (drop warning, all) in
#print axioms entryCountedRefines_of_closureApplication

end CertiLean.Tactic.ClosureParameterTests
