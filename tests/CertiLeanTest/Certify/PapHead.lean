/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import Std.Do.PostCond
import CertiLeanTest.Certify.EarlierDecision

/-!
# Releases before partial applications at the inline-closure header

An instance whose class has one field that is a function, with `@[always_inline]`, compiles at
the inline-closure header to a body that takes its `Monad` instance apart, releases it, and
returns partial applications of its lifted lambdas. The Lean 4.35 compiler gives `liftA`, a copy
of `ExceptT.instMonadLiftExcept`, the body
`let x_4 := proj[0] x_3; inc x_4; dec x_3; let x_5 := proj[1] x_4; inc x_5; dec x_4;
let x_6 := pap liftA._redArg._lam_0 x_5; return x_6`, where `x_3` is the instance. The counted
route reads the head up to the partial applications (`Counted.papHead?`): the projections,
increments and releases go to `ClosureOwnedBodyReady`, on the released instance of a constructor
type, the partial applications to `ClosureBodyReadyOn.pap`, all at the pointed closure relation of
its generated callee, and the claim is `EndToEnd.ModuleEntryClosureOwnedRootsRefines`: from the
initial memory of the program, whose closure blocks the body returns. `finallyA` and `finallyS`,
copies of `ExceptT.finally` and `StateT.tryFinally`, keep a second field of the instance and an
owned parameter for the last of two partial applications, the first of which it captures; their
claim is the same.

Without `@[always_inline]` the compiler splits such an instance into a reduceArity wrapper
`let x_4 := g._redArg x_3; return x_4` and the callee `g._redArg` with that body. The counted
route certifies the wrapper with the call node with pointers at the pointed closure relation
(`ClosureOwnedBodyReady.ofCheckCallWith` at `ClosureOwnedBodyReady.papCallNodeTaggedAt` with no
tagged parameter): `optionForM`, a
copy of `Option.instForMOfMonad` that partially applies `Option.forM` of another module, `liftB`,
`liftA` without `@[always_inline]`, and `optionForIn'`, a copy of
`Option.instForIn'InferInstanceMembershipOfMonad` whose callee's second partial application
captures the first, are certified at `EndToEnd.ModuleEntryClosureOwnedRootsRefines`; `altS`, whose
callee calls a function before a case block, stays rejected.

A body may also be one `cases` block whose arms each release before partial applications or before a
return (`Counted.papCases?`): `spAnd` and `spNot`, copies of `Std.Do.SPred.and` and
`Std.Do.SPred.not`, are certified at `EndToEnd.ModuleEntryClosureOwnedRootsRefines`. A reduceArity
wrapper whose callee is one such `cases` block on an object parameter is certified with the call
node `ClosureOwnedBodyReady.papCallNodeCases`, which reads the constructor tag of the discriminant
off the callee's own run: `spPure`, `spExists` and `spForall`, copies of `Std.Do.SPred.pure`,
`Std.Do.SPred.exists` and `Std.Do.SPred.forall`, are certified at
`EndToEnd.ModuleEntryClosureOwnedRootsRefines`, with the node
`ClosureOwnedBodyReady.papCallNodeCasesAt`; `spTwo`, whose callee has a second `cases` block in an
arm, is outside these nodes, and the counted route certifies it. The same node certifies a wrapper
whose callee is one `cases` block on an object parameter whose arms release and apply closures, with
no partial application: `liftE` and `sumElim`, copies of `liftExcept` and `Sum.elim`, and `orElseL`
and `orElseS`, whose callees' arms project no field, the first a copy of `Except.orElseLazy`, are
certified at `EndToEnd.ModuleEntryClosureOwnedRootsRefines`, with the node
`ClosureOwnedBodyReady.papCallNodeCasesAt` at the pointed closure relation. A wrapper whose callee
inspects several object parameters on every path, in nested `cases` blocks after releases
(`PathsCases.pathsTree?`), is certified with the call node
`ClosureOwnedBodyReady.papCallNodeTaggedAt` at the pointed closure relation, the tags of the
arguments from `CasesOnPathsWith.keptFacts_of_closedCall`: `optBeq4`, of the shape of the derived
`BEq (Option α)` with all four pairs of constructors, and `instDecidableEqSumD.decEq`, the derived
`DecidableEq` of a copy of `Sum`, are certified at `EndToEnd.ModuleEntryClosureOwnedRootsRefines`;
`optBeq`, whose callee's inner `cases` blocks have a `default` alternative, so that the other option
is not inspected on every path, is certified at `EndToEnd.ClosureWrapperRefines`. A reduceArity
wrapper whose callee partially applies among its closure applications, or in an arm of its `cases`
block (`Counted.papsApply`), the shape of a `bind` after the instance is taken apart, is certified:
`forMC`, of the shape of `List.forM`, `applyThenPap`, whose partial application comes after an
application, `mapThen`, `x >>= fun a => pure (f a)` at a monad parameter, at
`EndToEnd.ModuleEntryClosureOwnedRootsRefines`, and `applyLoop`, of the shape of `WellFounded.fixC`,
whose lambda calls the callee again and which keeps no parameter, at
`EndToEnd.ModuleEntryClosureOwnedUnkeptRefines`; `papThenSucc`, whose callee adds to the result of
its application, is outside these nodes, and the counted route certifies it. These are examples of
one general step for every body of these shapes, not proofs about these functions.

The premise that the closure route keeps at partial applications is the claim's binder `pointers`
(`Counted.namedPremise`), the code pointers of the partially applied functions: the last test
checks it in each claim that takes partial applications.
-/

namespace CertiLean.Tactic.PapHeadTests

universe u v w

/-- A copy of `ExceptT.instMonadLiftExcept`. -/
@[always_inline]
instance liftA {m : Type u → Type v} {ε : Type u} [Monad m] : MonadLift (Except ε) (ExceptT ε m) :=
  ⟨fun e => ExceptT.mk <| pure e⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean liftA

/-- A copy of `ExceptT.finally`. -/
@[always_inline]
instance finallyA {m : Type u → Type v} {ε : Type u} [MonadFinally m] [Monad m] :
    MonadFinally (ExceptT ε m) where
  tryFinally' := fun x h => ExceptT.mk do
    let r ← tryFinally' x fun e? => match e? with
        | some (.ok a) => h (some a)
        | _            => h none
    match r with
    | (.ok a,    .ok b)    => pure (.ok (a, b))
    | (_,        .error e) => pure (.error e)
    | (.error e, _)        => pure (.error e)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finallyA

/-- A copy of `StateT.tryFinally`. -/
@[always_inline]
instance finallyS {m : Type u → Type v} {σ : Type u} [MonadFinally m] [Monad m] :
    MonadFinally (StateT σ m) where
  tryFinally' := fun x h s => do
    let ((a, _), (b, s'')) ← tryFinally' (x s) fun
      | some (a, s') => h (some a) s'
      | none         => h none s
    pure ((a, b), s'')

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finallyS

/-- A copy of `Option.instForMOfMonad`: the wrapper of a callee that partially applies a function
of another module. -/
instance optionForM {m : Type u → Type v} {α : Type w} [Monad m] : ForM m (Option α) α :=
  ⟨Option.forM⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optionForM

/-- `liftA` without `@[always_inline]`: the wrapper of a callee that partially applies its own
lifted lambda. -/
instance liftB {m : Type u → Type v} {ε : Type u} [Monad m] : MonadLift (Except ε) (ExceptT ε m) :=
  ⟨fun e => ExceptT.mk <| pure e⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean liftB

/-- A copy of `Option.instForIn'InferInstanceMembershipOfMonad`: the wrapper of a callee whose
second partial application of its own lifted lambdas captures the first. -/
instance optionForIn' {m : Type u → Type v} {α : Type w} [Monad m] :
    ForIn' m (Option α) α inferInstance where
  forIn' x init f :=
    match x with
    | none => return init
    | some a => do
      match ← f a rfl init with
      | .done r | .yield r => return r

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optionForIn'

open Std.Do in
/-- A copy of `Std.Do.SPred.and`: one `cases` block on the state types, whose arm `σ :: tail`
partially applies a lifted lambda to `P`, `Q` and `tail`. -/
def spAnd {σs : List (Type u)} (P Q : SPred σs) : SPred σs := match σs with
  | [] => ⟨P.down ∧ Q.down⟩
  | σ :: _ => fun (s : σ) => spAnd (P s) (Q s)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spAnd

open Std.Do in
/-- A copy of `Std.Do.SPred.not`: the same shape with one predicate. -/
def spNot {σs : List (Type u)} (P : SPred σs) : SPred σs := match σs with
  | [] => ⟨¬ P.down⟩
  | σ :: _ => fun (s : σ) => spNot (P s)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spNot

open Std.Do in
/-- A copy of `Std.Do.SPred.pure`: the compiler splits it into a reduceArity wrapper and the callee
`spPure._redArg`, one `cases` block on the state types. -/
def spPure {σs : List (Type u)} (P : Prop) : SPred σs := match σs with
  | [] => ULift.up P
  | _ :: _ => fun _ => spPure P

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spPure

open Std.Do in
/-- A copy of `Std.Do.SPred.exists`: the arm `List.nil` of the callee `spExists._redArg` releases
the predicate before it returns, the arm `List.cons` partially applies a lambda to it. -/
def spExists {α : Sort u} {σs : List (Type v)} (P : α → SPred σs) : SPred σs := match σs with
  | [] => ⟨∃ a, (P a).down⟩
  | σ :: _ => fun (s : σ) => spExists (fun a => P a s)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spExists

open Std.Do in
/-- A copy of `Std.Do.SPred.forall`: its callee's lambda partially applies the lambda that the
compiler shares with `spExists`. -/
def spForall {α : Sort u} {σs : List (Type v)} (P : α → SPred σs) : SPred σs := match σs with
  | [] => ⟨∀ a, (P a).down⟩
  | σ :: _ => fun (s : σ) => spForall (fun a => P a s)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spForall

/-- A copy of `liftExcept`: the callee `liftE._redArg` is one `cases` block on the `Except` value,
whose arms take the `throw` or `pure` field of an instance and apply it. -/
def liftE {ε : Type u} {m : Type v → Type w} {α : Type v} [MonadExceptOf ε m] [Pure m] :
    Except ε α → m α
  | Except.ok a    => pure a
  | Except.error e => throw e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean liftE

/-- A copy of `Sum.elim`: the callee `sumElim._redArg` is one `cases` block on the sum, whose arms
release the other function and apply one. -/
def sumElim {α β γ : Type u} (f : α → γ) (g : β → γ) : α ⊕ β → γ :=
  fun x => Sum.casesOn x f g

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumElim

/-- A copy of `Except.orElseLazy`: the callee `orElseL._redArg` is one `cases` block on the
borrowed `Except` value, whose arm `error` boxes the unit and applies the closure to it and whose arm
`ok` releases the closure and returns the value; no arm projects a field. -/
def orElseL {ε α : Type u} (x : Except ε α) (y : Unit → Except ε α) : Except ε α :=
  match x with
  | .ok a => .ok a
  | .error _ => y ()

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orElseL

/-- The arm `error` of the callee's `cases` block applies the closure to the owned discriminant
itself, and the arm `ok` releases the closure and returns the discriminant. -/
def orElseS {ε α : Type u} (x : Except ε α) (y : Except ε α → Except ε α) : Except ε α :=
  match x with
  | .ok a => .ok a
  | .error _ => y x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orElseS

/-- Of the shape of the derived `BEq (Option α)`: the arms of the callee's `cases` block on the
first option hold `cases` blocks on the other one with a `default` alternative, so the callee does
not inspect the other option on every path. The helper proof checks these arms separately. -/
def optBeq {α : Type u} [BEq α] : Option α → Option α → Bool
  | none, none => true
  | some a, some b => a == b
  | _, _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optBeq

/-- `optBeq` with all four pairs of constructors: the inner `cases` blocks of the callee name
both constructors of `Option` and have no `default` alternative, so the callee inspects both
options on every path, and the wrapper is certified with
`ClosureOwnedBodyReady.papCallNodePaths`. -/
def optBeq4 {α : Type u} [BEq α] : Option α → Option α → Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some a, some b => a == b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optBeq4

/-- A copy of `Sum` with a derived `DecidableEq`: the callee `instDecidableEqSumD.decEq._redArg`
has a `cases` block on the first value whose arms release the other comparison and hold a second
`cases` block, with both constructors and no `default` alternative, on the second one, so the
wrapper is certified with `ClosureOwnedBodyReady.papCallNodePaths`. -/
inductive SumD (α β : Type u) where
  | inl (a : α)
  | inr (b : β)
  deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqSumD.decEq

open Std.Do in
/-- `spPure` on two list cells: the callee `spTwo._redArg` has a second `cases` block in an arm,
which `Counted.papCases?` does not read, so the earlier routes reject the wrapper; the counted
route, one of the last passes, certifies it. No body applies a closure, so the claim assumes nothing
about the runs of closures. -/
def spTwo {σs : List (Type u)} (P : Prop) : SPred σs := match σs with
  | [] => ULift.up P
  | [_] => fun _ => spTwo (σs := []) P
  | _ :: _ :: _ => fun _ => spTwo P

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.PapHeadTests.spTwo (witness hole): let _x.25 := CertiLean.Tactic.PapHeadTests.spTwo._redArg σs.23; the residual CertiLean.Tactic.PapHeadTests.spTwo.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ spTwo.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady spTwo.certified.input.programCertificate spTwo.certified.program (EndToEnd.dispatcher spTwo.certified.program) EndToEnd.dispatcherIds [spTwo.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [spTwo.certified.declaration])) spTwo.certified.input.functions (spTwo.certified.ready.callee spTwo.certified.program (EndToEnd.dispatcher spTwo.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes spTwo

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spTwo
example := (spTwo.certified.refines :
  CertiLean.EndToEnd.HeaderRouteBuiltModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- The instance of `StateRefT'.instAlternativeOfMonad` restated: its callee calls that instance
and branches before its partial applications, so its head does not release before partial
applications, and the wrapper stays rejected. -/
instance altS {ω σ : Type} {m : Type → Type} [Monad m] [Alternative m] :
    Alternative (StateRefT' ω σ m) :=
  inferInstanceAs (Alternative (ReaderT (ST.Ref ω σ) m))

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.PapHeadTests.altS (witness hole, without node checks): let _x.54 := CertiLean.Tactic.PapHeadTests.altS._redArg inst.52 inst.53; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean altS

/-- `x >>= fun a => pure (f a)` at a monad parameter: the callee `mapThen._redArg` projects
`bind` and `pure` out of the instance, releases it, partially applies its lambda and applies
`bind`, a pap callee of the owned call (`Counted.papsApply`), so the wrapper is certified. -/
def mapThen {m : Type → Type} [Monad m] (f : Nat → Nat) (x : m Nat) : m Nat :=
  x >>= fun a => pure (f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mapThen

/-- The shape of `WellFounded.fixC`: the callee `applyLoop._redArg` partially applies its lambda,
which calls the callee again, and passes it to the closure parameter; the wrapper is certified. -/
partial def applyLoop {α : Type} [Inhabited α] (f : α → (α → α) → α) (x : α) : α :=
  f x fun y => applyLoop f y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyLoop

/-- A pap callee that adds to the result of its closure application: the callee
`papThenSucc._redArg` calls `Nat.add` after the application, which the closure steps do not take,
so the earlier routes reject the wrapper; the counted route, one of the last passes, certifies it
with its callee and the lambda. The claim assumes of the closures that come from the arguments that
their calls are runs of C functions, at each nesting depth (`EndToEnd.RouteForeignClosuresAt`). -/
def papThenSucc {α : Type} [Inhabited α] (f : Nat → (Nat → Nat) → Nat) (k x : Nat) : Nat :=
  f x (fun y => y + k) + 1

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.PapHeadTests.papThenSucc (witness hole, without node checks): let _x.19 := CertiLean.Tactic.PapHeadTests.papThenSucc._redArg f.16 k.17 x.18; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes papThenSucc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean papThenSucc
example := (papThenSucc.certified.refines :
  CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))

/-- The shape of `List.forM`: the callee `forMC._redArg` is one `cases` block on the list whose
`cons` arm partially applies the recursive lambda, applies `f` to the head and applies `bind` to
both, a pap callee (`Counted.papsApply`), so the wrapper is certified. -/
def forMC {α : Type} {m : Type → Type} [Monad m] (f : α → m PUnit) : List α → m PUnit
  | [] => pure ()
  | a :: as => do f a; forMC f as

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean forMC

/-- A partial application after a closure application: the callee `applyThenPap._redArg` applies
`f`, then partially applies its lambda and applies `bind`, a pap callee (`Counted.papsApply`), so
the wrapper is certified. -/
def applyThenPap {m : Type → Type} [Monad m] (f : Nat → m Nat) (g : Nat → Nat) (x : Nat) :
    m Nat :=
  f x >>= fun a => pure (g a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenPap

-- The claims of the bodies with an owned head at the header, with or without partial
-- applications in a call: `ModuleEntryClosureOwnedRootsRefines`.
open Lean Meta in
run_meta do
  let claims := [``liftA, ``finallyA, ``finallyS, ``spAnd, ``spNot, ``liftE, ``sumElim, ``orElseL,
      ``orElseS, ``optBeq4, ``instDecidableEqSumD.decEq, ``optionForM, ``liftB, ``optionForIn',
      ``spPure, ``spExists, ``spForall, ``mapThen].map
      (·, ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines)
  let mut unexpected := #[]
  for (name, claim) in claims do
    let info ← getConstInfo (name ++ `certified ++ `refines)
    let head ← forallTelescope info.type fun _ body => pure body.getAppFn.constName?
    unless head == some claim do unexpected := unexpected.push (name, head)
  unless unexpected.isEmpty do throwError "unexpected claims {unexpected}"

-- The claim of `applyLoop`, which keeps no parameter: `ModuleEntryClosureOwnedUnkeptRefines`.
open Lean Meta in
run_meta do
  let info ← getConstInfo (``applyLoop ++ `certified ++ `refines)
  let head ← forallTelescope info.type fun _ body => pure body.getAppFn.constName?
  unless head == some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines do
    throwError "unexpected claim of applyLoop: {head}"

-- The premise `pointers` of each claim with partial applications is over the functions
-- `f ∈ paps`.
open Lean Meta in
run_meta do
  let overPaps (name : Name) (premise : Expr) : MetaM Unit := do
    let .forallE _ (.const ``Name []) (.forallE _ membership _ _) .implicit ← inferType premise
      | throwError "{name}: the premise {premise} is not over the functions of `paps`"
    unless membership.isAppOf ``Membership.mem do
      throwError "{name}: the premise {premise} is not over the functions of `paps`"
  for claim in [``EndToEnd.Closing.Input.CalleeEntryReady.entryClosurePapRefines,
      ``EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines,
      ``EndToEnd.Closing.Input.CalleeEntryReady.entryClosureCalleesRefines,
      ``EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines] do
    forallTelescope (← getConstInfo claim).type fun premises _ => do
      overPaps claim (← Certify.Counted.namedPremise premises `pointers)

end CertiLean.Tactic.PapHeadTests
