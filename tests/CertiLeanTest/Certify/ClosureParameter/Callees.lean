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
# Applications of a closure parameter in a callee

The bodies of `ClosureParameter` that pass the closure to a callee, which applies it, and call
relations at which the premises of their claims hold.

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
-/

namespace CertiLean.Tactic.ClosureParameterTests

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
open CertiLean.CompCert.V318.Concrete.Runtime in
example := (applyAtSucc.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := Contract.registry ++ Contract.NatArith.family.entries))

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

end CertiLean.Tactic.ClosureParameterTests
