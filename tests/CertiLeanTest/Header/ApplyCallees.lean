/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.Application
import CertiLean.Simulation.Dispatcher
import CertiLean.Passes.Boxing.Calls
import CertiLeanTest.Closure.AppliedPass
import CertiLeanTest.Header.NatAddSmall
import CertiLeanTest.Certify.EarlierDecision

/-!
# Closure callees that run: `lean_nat_add` and a generated function on small naturals

Two satisfiability instances of `CalleesRun`, the callee premise of `countedApplicationsRefine` and,
at `extra := []`, of `exists_sharedCallWith` and `exists_exclusiveCallWith`, at the checked program
`testProgram` of `NatAddSmall` and the runtime `natAddRuntime` (`lean_is_scalar` over the interface
without external calls), and at the dispatcher of every program whose callee table holds the
generated function of `natId` (`NatIdTable`), the generated program `natId.certified.input.program`
among them:

* `natAddCall`: the source calls of `Nat.add` on two tagged naturals whose sum is below `2 ^ 63`,
  from every state back to the same state, with the tagged sum.
* `natAdd_symbol` and `natAdd_findFunction`: `lean_nat_add` has a symbol in `testProgram`, and the
  pointer to its block finds the Clight1 `lean_nat_add`.
* `natAdd_calleesRun`: for every projection identifiers and every code map that sends `Nat.add`
  to that pointer, `CalleesRun` holds for `natAddCall` (by `CalleesRun.of_computes` and
  `NatAddSmall.natAdd_computes`).
* `natAdd_applicationsRefine`: so `countedApplicationsRefine` gives `CountedApplicationsRefine`
  of `MatchedApplyClosure natAddCall` at headroom 0 in
  `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`.
* `natAddApplication`: that class is not empty: applying the closure `pap Nat.add 3` at address 0,
  whose count is 1, to the tagged `5` is an exclusive application in it, with result the tagged `8`.
* `natAddSharedApplication`: the same closure with count 2, applied to the tagged `5`, is a shared
  application in it: its count goes back to 1 and the object stays in the heap.
* `NatIdTable program`: the condition on the callee table of a program: distinct definition names,
  `lean_inc` from the LP64 header and `natIdFunction`, the function that `certilean` lowers
  for `natId`, the identity on `Nat` (`lean_inc(x_1); return x_1;`); `natIdTable`: the generated
  program `natId.certified.input.program` satisfies it.
* In every program with `NatIdTable`: `NatIdTable.computes`, `natIdFunction` computes every odd
  word to itself at the dispatcher; `NatIdTable.symbol`, it has a symbol whose pointer finds it;
  `NatIdTable.calleesRun`, for every projection identifiers and every code map that sends `natId`
  to that pointer, `CalleesRun` holds at the dispatcher for `natIdCall`, the source calls of
  `natId` on a tagged natural below `2 ^ 63` (by `CalleesRun.of_computes`);
  `NatIdTable.codeMap`, such a code map exists; `NatIdTable.applicationsRefine`, the counted
  refinement of the matched applications at headroom 0.
* `natId_calleesRun`: the instance at `natId.certified.input.program`.

Two programs (`testProgram` with the hand-written Clight1 `lean_nat_add`, and the generated
program of `natId`) with one callee each. `CalleesRun.of_computes` and `countedApplicationsRefine`
hold for every program; the `NatIdTable` results hold for every program whose callee table holds
the one generated function `natIdFunction`.

A wrapper that applies a closure and then calls generated functions of its module:

* `natId` is not inlined, and `natPair` (the pair of `natId x` and `x`) calls it.
* `applyThenPair` applies its closure parameter, then calls `natPair` on the result:
  `certilean` certifies it on the counted route with the module of the body, whose program
  holds the generated functions of `natPair` and `natId`.
* `applyThenId` applies its closure parameter, then calls `natId`, which borrows its parameter, so
  the body releases the result of the application after the call: the earlier routes reject it, the
  counted route (`Tactic.Certify.CountedRoute`) certifies it.
* `appliedTo` applies its closure parameter, and `pairApplied` calls it, then `natPair` on the
  result, and adds two `UInt8` parameters (`lean_uint8_add` of the header): `certilean`
  certifies it on the counted route with `natPair` and `natId` as members and `appliedTo` as the
  callee whose body applies a closure, at the function map of `appliedTo`, with the claim
  `ModuleEntryClosureCountedReachedRefines` (from every memory reached from the initial memory by
  emitted closure placements, whose closure blocks it returns).
* `pairThenApply` calls `natPair`, then applies its closure parameter: the module route with closure
  applications certifies it.

Natural literals before a closure application:
* `applyAtZero` applies its closure parameter to a parameter and the literal `0`, the shape of
  `repr` (the instance applied to the value and the precedence `0`): `certilean` certifies it
  on the counted route, with the literal as a `ClosureBodyReadyOn.natural` step.
* `precReprZero` is the same body at the declaration shape of `repr`: an `abbrev` over a one-field
  class, with an erased type parameter, whose instance is the closure: certified.
* `applyWide` applies its closure parameter to the literal `2 ^ 32`, past the natural literals of
  the closure route: `certilean` certifies it on the counted route, which reads the call of
  `lean_uint64_to_nat` for the literal.

Boxes before a closure application:
* `applyBoxedByte` applies its closure parameter to the box of a `UInt8` parameter:
  `certilean` certifies it on the counted route, with the box as a `ClosureBodyReadyOn.box`
  step.

Constructors before a closure application:
* `applyPaired` applies its closure parameter to a pair, a constructor before the application:
  `certilean` certifies it on the counted route, with the pair as a
  `ClosureBodyReadyOn.constructor` step.
* `curried` is `Function.curry`, declared as in its library module, the pair of two parameters
  before the application: certified.
* `applyNatByte` applies its closure parameter to a structure with a scalar field, which the code
  stores after the constructor (`sset`): `certilean` certifies it on the counted route, with
  the store as a `ClosureBodyReadyOn.scalarSet` step.
* `applyNatWordByte` applies its closure parameter to a structure with a `USize` field and a
  `UInt8` field, stored by a `uset` and an `sset` after the constructor: the line route takes both
  stores, and the body validator has no case for the closure application, so the earlier routes
  reject it; the counted route certifies it.

Increments before a closure application:
* `applyTwice` applies its closure parameter to a parameter twice, so the code increments it
  before the application: `certilean` certifies it on the counted route, with the increment
  as a `ClosureBodyReadyOn.increment` step.
* `applyNatByteTwice` applies its closure parameter to a structure with a scalar field and to the
  object field: an increment, a constructor and a store before the application, certified.

Projections before an application:
* `applyFst` applies its closure parameter to the first component of a borrowed pair parameter, a
  projection and its increment before the application: `certilean` evaluates it with the
  inline-closure header and certifies it on the counted route, with the projection as a
  `ClosureBodyReadyOn.projection` step at the generated-main projection identifiers.
* `applyFirst` applies its closure parameter to the first component of an owned pair parameter: a
  projection, its increment and the decrement of the pair before the application. The closure
  route reads the decrement as a release of an owned constructor-typed parameter, so
  `certilean` certifies it with the claim `ModuleEntryClosureOwnedRootsRefines` (from every
  memory reached from the initial memory by emitted closure placements, whose closure blocks it
  returns), whose two added premises on the pair hold on a
  real entry state (`applyFirst_entryReady`); its third, on the arguments of the parameters that a
  head `cases` reads, selects none here.
* `applyFirstPair` reuses the pair by a reset instead: the earlier routes reject it, the counted
  route certifies it.

Boxed scalars before a closure application:
* `applyNone` applies its closure parameter to `none`, a constructor without fields that lowers to
  `lean_box(0)`: `certilean` certifies it, with the constructor as a
  `ClosureBodyReadyOn.boxedScalar` step.
* `discardCopy` is `Functor.discard`, declared as in its library module: the instance's
  `mapConst` is projected and incremented, the instance released, and `PUnit.unit` boxed before
  the application: certified.
* `mapUnit` is the same body without `inline`: the compiler moves it into `mapUnit._redArg`,
  which releases the instance the caller passes it; the body is one call of that callee, which
  the owned-call route of the closure claim takes: certified.

Partial applications before a closure application:
* `papThen` applies its closure parameter to the partial application `addTo a`, `papTwo` to two
  partial applications and `papNatAdd` to a partial application of `Nat.add`: `certilean`
  certifies each, with the partial applications as `ClosureBodyReadyOn.pap` steps.
* `papThenId` calls `natId` on the result of the application: the earlier routes reject it, the
  counted route certifies it.
* `papBox` boxes a parameter before the partial application, and `refGet` (`ST.Ref.get`) applies
  an instance to erased arguments and a partial application of erased arguments: certified.
* `exceptBind` (`ExceptT.bind`) projects and increments a field of the instance before the
  partial application: certified at the inline-closure header, with the projection as a
  `ClosureBodyReadyOn.projection` step and the partial application as a `ClosureBodyReadyOn.pap`
  step.
* `exceptMap` (`ExceptT.map`) releases the instance after the projections and before the partial
  application: certified at the inline-closure header, with the releases as
  `ClosureOwnedBodyReady.decrement` steps before the partial application. `stateBind`
  (`StateT.bind`) and `readerBind` (`ReaderT.bind`) release the instance in the same place and are
  certified too.
* `exceptMapPair` pairs `exceptMap` with its argument: the pair is built through a reset join
  point, which the validator route does not take; the counted route certifies it.
* `guardIf` (`guard`) releases its instance in both arms of a `Decidable` branch, after projecting
  the field that the arm applies: certified at the inline-closure header, with the branch as a
  `ClosureOwnedBodyReady.scalarIf` step. Its two instance parameters share one binder
  name.
* `controlLift` (`controlAt`) and `coeLift` (`coeM`) release instances of two instance parameters
  of one name before their applications: certified.
* `guardTwice` branches again in an arm: the earlier routes reject it, the counted route certifies
  it.
-/

namespace CertiLeanTest.Header.ApplyCallees

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLeanTest.Header.NatAddSmall
open CertiLean.EmitC.NatAddClight (clight1NatAddFunction)

/-- The runtime of the instance: `lean_is_scalar` over the interface without external calls. -/
abbrev natAddRuntime : Interface := IsScalarRuntimeLayer.extend Interface.empty

/-- The Clight1 `lean_nat_add` of `testProgram`. -/
abbrev natAddFunction : Clight.Function :=
  clight1NatAddFunction (InlineHeaderClight.objectPointerType headerIds) ids

/-- The source calls of `Nat.add` on the tagged `a` and `b` with `a + b < 2 ^ 63`: from every state
back to the same state, with the tagged `a + b`. -/
def natAddCall (name : Name) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  name = ``Nat.add ∧ finalState = state ∧
    ∃ a b, a + b < 2 ^ 63 ∧ arguments = [.tagged a, .tagged b] ∧ result = .tagged (a + b)

private theorem definitionNamesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

private theorem natAdd_mem :
    (natAddId, Clight.GlobDef.function (.internal natAddFunction)) ∈
      testProgram.input.definitions :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- `lean_nat_add` has a symbol in `testProgram`. -/
theorem natAdd_symbol :
    ∃ functionBlock,
      (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock := by
  obtain ⟨resolvedBlock, resolvedSymbol, -⟩ :=
    Global.ofDefinitions_member_resolution testProgram.input.publicNames
      testProgram.input.definitions definitionNamesNodup natAddId _ natAdd_mem
  exact ⟨resolvedBlock, resolvedSymbol⟩

/-- The pointer to the block of the symbol of `lean_nat_add` finds the Clight1 `lean_nat_add`. -/
theorem natAdd_findFunction {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock) :
    (clightModel testProgram natAddRuntime).findFunction (.pointer functionBlock Offset.zero) =
      some (.internal natAddFunction) := by
  obtain ⟨resolvedBlock, resolvedSymbol, definition⟩ :=
    Global.ofDefinitions_member_resolution testProgram.input.publicNames
      testProgram.input.definitions definitionNamesNodup natAddId _ natAdd_mem
  have block_eq : resolvedBlock = functionBlock :=
    Option.some.inj (resolvedSymbol.symm.trans symbol)
  subst block_eq
  have definition' :
      (Global.ofProgram testProgram.input).findDefinition resolvedBlock =
        some (.function (.internal natAddFunction)) := definition
  show (Global.ofProgram testProgram.input).findFunction (.pointer resolvedBlock Offset.zero) = _
  simp [Global.Environment.findFunction, Global.Environment.findFunctionPointer, definition']

/-- **The satisfiability instance of `CalleesRun`.** For every projection identifiers and every
code map `code` that sends `Nat.add` to the pointer to the block of `lean_nat_add`, every source
call of `natAddCall` is the counted run at headroom 0 of the Clight1 `lean_nat_add`, whose type is
the callee type of `lean_apply_2`. -/
theorem natAdd_calleesRun (projectionIds : ProjectionHeaderClight.Identifiers)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero) :
    CalleesRun testProgram natAddRuntime projectionIds code natAddCall := by
  refine CalleesRun.of_computes (fun _ _ _ _ _ _ _ => rfl) ?_
  rintro name arguments state finalState result ⟨rfl, rfl, a, b, small, rfl, rfl⟩
  have bound : CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 = 2 ^ 63 := by
    decide
  refine ⟨rfl, natAddFunction, by rw [codePointer]; exact natAdd_findFunction symbol, ?_, ?_⟩
  · show ClightSemantics.functionType natAddFunction =
      ClosureApplicationRuntimeLayer.calleeFunctionType 2
    first | rfl | decide
  intro allocation argumentValues related
  cases related with
  | cons first rest =>
    cases rest with
    | cons second rest =>
      cases rest with
      | nil =>
        obtain ⟨firstRepresentation, -⟩ := first
        obtain ⟨secondRepresentation, -⟩ := second
        cases firstRepresentation
        cases secondRepresentation
        exact ⟨_, natAdd_computes Interface.empty small,
          fun _ => ⟨.tagged _ (by rw [bound]; exact small), trivial⟩⟩

/-- **`countedApplicationsRefine` at a real callee.** For the same code maps, the matched
saturating applications of closures of `Nat.add` refine to the external call of `lean_apply_n`
in `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`, at headroom 0. -/
theorem natAdd_applicationsRefine (projectionIds : ProjectionHeaderClight.Identifiers)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero) :
    CountedApplicationsRefine (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime)
      projectionIds code (MatchedApplyClosure natAddCall) 0 :=
  countedApplicationsRefine (natAdd_calleesRun projectionIds symbol codePointer)
    (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl)

/-- The source state holding the closure `pap Nat.add 3` at address 0, with count 1, and the
closure value. -/
def closureAllocation : CertiLean.Runtime.State × CertiLean.Runtime.Value :=
  CertiLean.Runtime.State.empty.allocateClosure ``Nat.add 2 [.tagged 3]

/-- **The matched class is not empty.** Applying the closure `pap Nat.add 3` to the tagged `5` is
an exclusive saturating application of `natAddCall`, which erases the closure and calls
`Nat.add`, with result the tagged `8`. -/
theorem natAddApplication :
    MatchedApplyClosure natAddCall closureAllocation.2 [.tagged 5] closureAllocation.1
      (closureAllocation.1.eraseObject 0) (.tagged 8) :=
  .inl ⟨0, _, ``Nat.add, [.tagged 3], rfl,
    CertiLean.Runtime.State.allocateClosure_lookup _ _ _ _, rfl, rfl, by decide, by decide,
    rfl, rfl, 3, 5, by decide, rfl, rfl⟩

/-- The closure `pap Nat.add 3` at address 0 with count 2. -/
abbrev sharedClosure : CertiLean.Runtime.HeapObject :=
  (CertiLean.Runtime.HeapObject.initialClosure ``Nat.add 2 [.tagged 3]).withReferences
    (.singleThreaded 2)

/-- The source state of `closureAllocation` with the closure count raised to 2. -/
abbrev sharedState : CertiLean.Runtime.State :=
  { closureAllocation.1 with heap := closureAllocation.1.heap.insert 0 sharedClosure }

/-- **The shared branch of the matched class is not empty.** Applying the closure of `sharedState`
to the tagged `5` is a shared saturating application of `natAddCall`, with result the tagged `8`:
the release before the call takes the count of the closure back to 1. -/
theorem natAddSharedApplication :
    MatchedApplyClosure natAddCall (.heap 0) [.tagged 5] sharedState
      (sharedState.replaceObject 0 (sharedClosure.withReferences (.singleThreaded 1)))
      (.tagged 8) := by
  have lookup : sharedState.heap 0 = some sharedClosure :=
    CertiLean.Runtime.Heap.insert_self closureAllocation.1.heap 0 sharedClosure
  refine .inr ⟨⟨0, sharedClosure, ``Nat.add, [.tagged 3], sharedState, _, rfl, lookup,
    ?_, rfl, by decide, by decide, .cons (.taggedChecked 3 1 _) (.nil _),
    .tail (.nonfinal lookup rfl) (.refl _ _), ⟨rfl, rfl, 3, 5, by decide, rfl, rfl⟩⟩, ?_⟩
  · intro equal
    injection equal with equal
    omega
  · intro address object closure_eq found
    cases closure_eq
    cases lookup.symm.trans found
    rfl

/-! ## A generated callee: `natId` -/

/-- The identity on `Nat`, the generated callee of `natId_calleesRun`. It is not inlined, so the
bodies of `natPair` and `applyThenId` call it. -/
@[noinline] def natId (x : Nat) : Nat := x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natId

/-- The pair of `natId x` and `x`: a generated function that calls `natId` and owns its parameter,
which the constructor stores. -/
@[noinline] def natPair (x : Nat) : Nat × Nat := (natId x, x)

/-- The closure parameter `f` applied to `a`, then `natPair` on the result: a body with a closure
application and a call of a generated function after it
(`let _x.1 := f a; let _x.2 := natPair _x.1; return _x.2`). Its program holds the generated
functions of `natPair` and `natId`. -/
def applyThenPair (f : Nat → Nat) (a : Nat) : Nat × Nat := natPair (f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenPair

/-- The closure parameter `f` applied to `a`, then `natId` on the result. `natId` borrows its
parameter, so the body releases the result of the application after the call
(`let _x.1 := f a; let _x.2 := natId _x.1; dec _x.1; return _x.2`, a `dec` that is not
persistent). The closure route reads no release of a local after the application, so
`certilean` rejects it with the hole of the body validator at the application. -/
def applyThenId (f : Nat → Nat) (a : Nat) : Nat := natId (f a)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Header.ApplyCallees.applyThenId (witness hole): let _x.4 := f.2 a.3; the residual
CertiLeanTest.Header.ApplyCallees.applyThenId.certified.residual is open: ∀ (hole :
Compiler.LCNF.Code Compiler.LCNF.Purity.impure), hole ∈ applyThenId.certified.holes → CalleeBodyReady
applyThenId.certified.input.programCertificate applyThenId.certified.program (dispatcher
applyThenId.certified.program) dispatcherIds [applyThenId.certified.declaration]
(CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls
[applyThenId.certified.declaration])) applyThenId.certified.input.functions
(applyThenId.certified.ready.callee applyThenId.certified.program (dispatcher
applyThenId.certified.program)) hole
-/
#guard_msgs in
certilean_before_passes applyThenId

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenId
example := (applyThenId.certified.refines :
  HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- The closure parameter `f` applied to `a`: a generated function whose body is one closure
application (`let _x.1 := f a; return _x.1`). It is not inlined, so the body of `pairApplied`
calls it. -/
@[noinline] def appliedTo (f : Nat → Nat) (a : Nat) : Nat := f a

/-- The pair of `natPair (appliedTo f a)` and `b + c`: a body that calls `appliedTo`, whose body
applies a closure, then the generated `natPair`, and the primitive `UInt8.add`, which the header
links to `lean_uint8_add`. Its program holds the generated functions of `appliedTo`, `natPair`
and `natId`. -/
def pairApplied (f : Nat → Nat) (a : Nat) (b c : UInt8) : (Nat × Nat) × UInt8 :=
  (natPair (appliedTo f a), b + c)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairApplied

-- The claim of `pairApplied` is `ModuleEntryClosureCountedReachedRefines`: the body and the body of
-- its callee `appliedTo` are certified with no last index, so the closure heap relation holds at
-- every memory reached from the initial memory by closure placements and comes back at the end.
open Meta in
run_meta do
  let info ← getConstInfo ``pairApplied.certified.refines
  forallTelescope info.type fun _ body =>
    unless body.getAppFn.constName? == some ``ModuleEntryClosureCountedReachedRefines do
      throwError "pairApplied: unexpected claim {body}"

/-- The pair of `natPair a` and `f a`: the closure application comes after the call of a member that
applies no closure, so the older closure routes do not take the body. The certificate is that of the
module route with closure applications (`Counted.certifyApplied`), which `certilean_applied` runs
alone. -/
def pairThenApply (f : Nat → Nat) (a : Nat) : (Nat × Nat) × Nat := (natPair a, f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_applied pairThenApply

/-! ## Natural literals before an application -/

/-- The closure parameter `f` applied to `a` and the literal `0`, the shape of `repr`, which
applies the instance to the value and the precedence `0`: a natural literal before the application
(`let _x.3 := 0; let _x.4 := f a _x.3; return _x.4`). The closure route reads the literal as a
`ClosureBodyReadyOn.natural` step, so `certilean` certifies it. -/
def applyAtZero (f : Nat → Nat → Nat) (a : Nat) : Nat := f a 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAtZero

/-- A one-field class, as `Repr` is: an instance is its field, a closure. -/
class PrecRepr (α : Type) where
  /-- The closure applied to a value and a precedence. -/
  reprPrec : α → Nat → Nat

/-- `PrecRepr.reprPrec` at the precedence `0`, declared as `repr` is (an `abbrev` over a one-field
class): the body takes the erased type, the instance and the value, and applies the instance to the
value and the literal `0`. `certilean` certifies it. -/
abbrev precReprZero {α : Type} [inst : PrecRepr α] (a : α) : Nat := inst.reprPrec a 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean precReprZero

/-- The closure parameter `f` applied to the literal `2 ^ 32`, which is not below `UInt32.size`: Lean
writes it as a call of `lean_uint64_to_nat`. The closure route does not read it and the counted route
does, so `certilean` certifies it. -/
def applyWide (f : Nat → Nat) : Nat := f 4294967296

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyWide

/-! ## Boxes before an application -/

/-- The closure parameter `f` applied to the box of the `UInt8` parameter `x`
(`let _x.3 := box x; let _x.4 := f _x.3; return _x.4`). The closure route reads the box as a
`ClosureBodyReadyOn.box` step, so `certilean` certifies it. -/
def applyBoxedByte (f : UInt8 → Nat) (x : UInt8) : Nat := f x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyBoxedByte

/-! ## Constructors before an application -/

/-- The closure parameter `f` applied to the pair of `a` and `0`: the literal `0` and the
constructor `Prod.mk` before the application. The closure route reads the literal as a
`ClosureBodyReadyOn.natural` step and the pair as a `ClosureBodyReadyOn.constructor` step, so
`certilean` certifies it. -/
def applyPaired (f : Nat × Nat → Nat) (a : Nat) : Nat := f (a, 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyPaired

/-- `Function.curry`, declared as in its library module: the constructor `Prod.mk` of the two
parameters `a` and `b` before the application of the closure parameter `f`. `certilean`
certifies it, with the pair as a `ClosureBodyReadyOn.constructor` step. -/
@[inline] def curried : (α × β → φ) → α → β → φ := fun f a b => f (a, b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean curried

/-- A structure with an object field and a scalar field. -/
structure NatByte where
  /-- The object field. -/
  natural : Nat
  /-- The scalar field, which the code stores after the constructor. -/
  byte : UInt8

/-- The closure parameter `f` applied to the structure of `a` and `b`: the code stores the scalar
field `b` after the constructor (`sset`). The closure route reads the store as a
`ClosureBodyReadyOn.scalarSet` step, so `certilean` certifies it. -/
def applyNatByte (f : NatByte → Nat) (a : Nat) (b : UInt8) : Nat := f ⟨a, b⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNatByte

/-- A structure with an object field, a `USize` field and a scalar field. -/
structure NatWordByte where
  /-- The object field. -/
  natural : Nat
  /-- The `USize` field, which the code stores after the constructor. -/
  word : USize
  /-- The scalar field, which the code stores after the constructor. -/
  byte : UInt8

/-- The closure parameter `f` applied to the structure of `a`, `w` and `b`: the code stores `w`
(`uset`) and `b` (`sset`) after the constructor. The line route takes both stores; the body
validator has no case for the closure application `f.1 _uniq.5`, so `certilean` rejects the
body. -/
def applyNatWordByte (f : NatWordByte → Nat) (a : Nat) (w : USize) (b : UInt8) : Nat :=
  f ⟨a, w, b⟩

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Header.ApplyCallees.applyNatWordByte (witness setters (hole), without node checks):
let _x.6 := f.1 _uniq.5; the search has no case for this node, and the search with node checks
leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs in
certilean_before_passes applyNatWordByte

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNatWordByte
example := (applyNatWordByte.certified.refines :
  HeaderRouteClosuresModuleCallRefines
    { drops := false, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-! ## Increments before an application -/

/-- The closure parameter `f` applied to `a` twice: the application consumes both arguments, so
the code increments `a` before it. The closure route reads the increment as a
`ClosureBodyReadyOn.increment` step, so `certilean` certifies it. -/
def applyTwice (f : Nat → Nat → Nat) (a : Nat) : Nat := f a a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwice

/-- The closure parameter `f` applied to the structure of `a` and `b` and to `a`: the code
increments `a`, builds the structure and stores `b` (`sset`) before the application. The closure
route reads the three as `ClosureBodyReadyOn.increment`, `ClosureBodyReadyOn.constructor` and
`ClosureBodyReadyOn.scalarSet` steps, so `certilean` certifies it. -/
def applyNatByteTwice (f : NatByte → Nat → Nat) (a : Nat) (b : UInt8) : Nat := f ⟨a, b⟩ a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNatByteTwice

/-- The closure parameter `p` applied to `a`, then a branch on the `Bool` result, the shape of
`Option.guard`: the code increments `a` before the application and unboxes the result after it
(`inc a; let _x.3 := p a; let _x.4 := unbox _x.3; cases _x.4 ...`), and the arm `false` releases
`a`. The closure route reads that release as the step of the arm, so the branch is part of the
owned head (`ClosureOwnedBodyReady.scalarIf` and `ClosureOwnedBodyReady.decrement`), and `a`,
which the application consumes, is owned whatever its type: certified. -/
def applyThenBranch (p : Nat → Bool) (a : Nat) : Option Nat := if p a then some a else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenBranch

/-! ## Projections before an application -/

/-- The closure parameter `f` applied to the first component of the borrowed pair `p`: the
projection `p.1` and its increment come before the application. `certilean` evaluates the
body with the inline-closure header, where the closure route reads the projection as a
`ClosureBodyReadyOn.projection` step, so it certifies the body. -/
def applyFst (f : Nat → Nat) (p : @& (Nat × Nat)) : Nat := f p.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyFst

/-- The claim of `applyFst` is stated at the program and runtime of the inline-closure header. -/
example : applyFst.certified.input.inlineClosure = true := applyFst.certified.inline_closure

/-- The closure parameter `f` applied to the first component of the owned pair `p`: the
projection `p.1`, its increment and the decrement of `p` come before the application. The closure
route reads the decrement as a release of the owned constructor-typed parameter `p`, so
`certilean` certifies the body. -/
def applyFirst (f : Nat → Nat) (p : Nat × Nat) : Nat := f p.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyFirst

-- The claim of `applyFirst` is `ModuleEntryClosureOwnedRootsRefines`: the refinement whose entry
-- keeps the released parameter `p`, from every memory reached from the initial memory by closure
-- placements back to a memory with the closure blocks.
open Meta in
run_meta do
  let info ← getConstInfo ``applyFirst.certified.refines
  forallTelescope info.type fun _ body =>
    unless body.getAppFn.constName? == some ``ModuleEntryClosureOwnedRootsRefines do
      throwError "applyFirst: unexpected claim {body}"

/-- The entry state of `applyFirst` used below: the heap image of one pair of two boxed scalars,
object `.heap 0` of count 1. -/
def applyFirstState : CertiLean.Runtime.State :=
  HeapImage.source [⟨0, [.tagged 0, .tagged 0], [], []⟩]

/-- The two premises that the owned closure claim adds hold on a real state: the pair
`.heap 0` is `ArgumentsReady` and every count is in its range. -/
theorem applyFirst_entryReady :
    CertiLean.Runtime.ArgumentsReady [.heap 0] applyFirstState ∧ CountsFit 0 applyFirstState := by
  refine ⟨HeapImage.argumentsReady ?_ rfl rfl ?_ ?_, ?_⟩
  · simp [HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, CertiLean.Runtime.smallNatBound, CertiLean.RuntimeLimits.lean64]
  · intro address member
    simp at member
    simp [member]
  · intro address
    by_cases zero : address = 0
    · subst zero
      simp [HeapImage.fieldRefs, ImageValue.source]
    · simp [HeapImage.fieldRefs, ImageValue.source, Ne.symm zero]
  · intro address object lookup
    simp only [applyFirstState, HeapImage.source, HeapImage.sourceFrom,
      CertiLean.Runtime.State.allocate, CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.insert,
      CertiLean.Runtime.Heap.empty] at lookup
    split at lookup
    · cases lookup
      show 1 + 0 < 2 ^ 31
      decide
    · cases lookup

-- At the arguments `[closure, .heap 0]` and `applyFirstState`, the premises of the claim of
-- `applyFirst` (its kept arguments and its room), inside the reached claim that its claim at
-- roots extends, are the two facts of `applyFirst_entryReady`.
open Meta in
run_meta do
  let info ← getConstInfo ``applyFirst.certified.refines
  forallTelescope info.type fun _ body => do
    let some roots ← unfoldDefinition? body | throwError "applyFirst: the claim does not unfold"
    let some reached ← unfoldDefinition? roots.appFn!.appArg!
      | throwError "applyFirst: no reached claim"
    let some initial ← unfoldDefinition? reached.appFn!.appArg!
      | throwError "applyFirst: no initial claim"
    let some claim ← unfoldDefinition? initial.appArg! | throwError "applyFirst: no refinement"
    let arguments ← mkListLit (mkConst ``CertiLean.Runtime.Value)
      [← mkAppM ``CertiLean.Runtime.Value.scalar #[← mkAppM ``CertiLean.Runtime.Scalar.uint8
        #[toExpr (1 : UInt8)]], ← mkAppM ``CertiLean.Runtime.Value.heap #[toExpr (0 : Nat)]]
    let claim ← instantiateForall claim #[arguments, mkConst ``applyFirstState]
    let some (ready, fits) := (← inferType (mkConst ``applyFirst_entryReady)).and?
      | throwError "applyFirst: unexpected instance"
    forallTelescope claim fun premises _ => do
      unless ← isDefEq (← inferType premises[3]!) ready do
        throwError "applyFirst: the kept arguments differ"
      unless ← isDefEq (← inferType premises[4]!) fits do
        throwError "applyFirst: the room differs"

/-- The closure `f` applied to the first component of `p` inside a new pair: `p` is not released
by a decrement but reused by a reset, whose join point the closure route does not read, so
`certilean` still rejects the body. -/
def applyFirstPair (f : Nat → Nat) (p : Nat × Nat) : Nat × Nat := (f p.1, p.2)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: join point resetjp.5 is not a let, a cases block on a byte or a return
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or
unreachable
-/
#guard_msgs (whitespace := lax) in
certilean_before_passes applyFirstPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyFirstPair
example := (applyFirstPair.certified.refines :
  HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- The closure `f` applied to `none`, a constructor without fields that lowers to `lean_box(0)`:
`certilean` certifies the body, with the constructor as a `ClosureBodyReadyOn.boxedScalar`
step. -/
def applyNone (f : Option Nat → Nat) : Nat := f none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNone

-- The body theorem of `applyNone` says it takes the constructor `none` by
-- `ClosureBodyReadyOn.boxedScalar`.
run_meta do
  let some doc ← findDocString? (← getEnv) ``applyNone.certified.body_ready
    | throwError "applyNone: the body theorem has no docstring"
  unless (doc.splitOn "one `ClosureBodyReadyOn.boxedScalar` per boxed scalar").length == 2 do
    throwError "applyNone: the body theorem names no boxedScalar step"

/-- The closure `f` applied in both arms of an `if` on a `Bool`, which lowers to a C `if` on a
byte: `certilean` certifies the body, with the block as a `ClosureBodyReadyOn.scalarIf` step
whose arms apply `f`. -/
def applyEither (b : Bool) (f : Nat → Nat) (a : @& Nat) : Nat := if b then f a else f 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyEither

-- The body theorem of `applyEither` says it takes the block by `ClosureBodyReadyOn.scalarIf`.
run_meta do
  let some doc ← findDocString? (← getEnv) ``applyEither.certified.body_ready
    | throwError "applyEither: the body theorem has no docstring"
  unless (doc.splitOn "one `ClosureBodyReadyOn.scalarIf`").length == 2 do
    throwError "applyEither: the body theorem names no scalarIf step"

/-- The closure `f` applied in both arms of a `match` on an owned `Option`: the `some` arm reads
the field of the object and releases it by `lean_dec_ref_known` before its application, and the
block dispatches on the object's tag (`ClosureCasesReadyWith.objectCases`, with the release as
`ClosureOwnedBodyReady.decrementKnown`), so `certilean` certifies the body. -/
def applyOption (o : Option Nat) (f : Nat → Nat) : Nat :=
  match o with
  | none => f 0
  | some a => f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
certilean applyOption

universe u v in
/-- `Functor.discard` as its library module declares it: the release of the instance and the
boxed `PUnit.unit` come before the application of its `mapConst`, so `certilean` certifies
the body. -/
@[always_inline, inline] def discardCopy {f : Type u → Type v} {α : Type u} [Functor f]
    (x : f α) : f PUnit :=
  Functor.mapConst PUnit.unit x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean discardCopy

/-- The same body without `inline`: the compiler moves it into `mapUnit._redArg`, which releases
the instance the caller passes it, and the call is certified by the owned-call route. -/
def mapUnit {f : Type → Type} [Functor f] (x : f Nat) : f PUnit := Functor.mapConst PUnit.unit x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mapUnit

/-! ## Partial applications before an application -/

/-- The sum of two naturals, the function that the bodies below partially apply. -/
def addTo (a b : Nat) : Nat := a + b

/-- The closure parameter `f` applied to the partial application `addTo a`
(`let _f.1 := pap papThen._lam_0._boxed a; let _x.2 := f _f.1; return _x.2`). The closure route
reads the partial application as a `ClosureBodyReadyOn.pap` step, so `certilean` certifies
it. -/
def papThen (f : (Nat → Nat) → Nat) (a : Nat) : Nat := f (addTo a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean papThen

/-- Two partial applications before one application of the closure parameter `f`: certified. -/
def papTwo (f : (Nat → Nat) → (Nat → Nat) → Nat) (a b : Nat) : Nat := f (addTo a) (addTo b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean papTwo

/-- The partial application of the library function `Nat.add` (`pap Nat.add._boxed a`) before
the application: certified. -/
def papNatAdd (f : (Nat → Nat) → Nat) (a : Nat) : Nat := f (Nat.add a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean papNatAdd

/-- A partial application and the application, then a call of `natId` and the release of the
result of the application after it: the closure route reads no call after the application, so
`certilean` still rejects it. -/
def papThenId (f : (Nat → Nat) → Nat) (a : Nat) : Nat := natId (f (addTo a))

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Header.ApplyCallees.papThenId (witness hole, without node checks): let _x.12 :=
CertiLeanTest.Header.ApplyCallees.natId _uniq.11; the search has no case for this node, and
the search with node checks leaves a hole at it or above it, so certify stops before the kernel
evaluation
-/
#guard_msgs (whitespace := lax) in
certilean_before_passes papThenId

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean papThenId
example := (papThenId.certified.refines :
  HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))

/-- The box of a `UInt8` parameter before the partial application of the closure that reads it
(`let _x.1 := box b; let _f.2 := pap papBox._lam_0._boxed _x.1; let _x.3 := f _f.2`): a `let` of
the line route before the partial application. `certilean` certifies it. -/
def papBox (f : (UInt8 → Nat) → Nat) (b : UInt8) : Nat := f (fun c => (b + c).toNat)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean papBox

/-- `ST.Ref.get`, declared as in its library module: the partial application of the boxed
`ST.Prim.Ref.get` to two erased arguments and the reference, then the lift instance applied to an
erased argument and that closure (`let _x.2 := pap ST.Prim.Ref.get._boxed ◾ ◾ r;
let _x.3 := inst.1 ◾ _x.2`). `certilean` certifies it. -/
@[inline] def refGet {σ : Type} {m : Type → Type} [MonadLiftT (ST σ) m] {α : Type}
    (r : ST.Ref σ α) : m α :=
  liftM <| ST.Prim.Ref.get r

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean refGet

/-- The continuation of `ExceptT.bind`, declared as in its library module. -/
def bindCont {ε : Type} {m : Type → Type} {α β : Type} [Monad m] (f : α → ExceptT ε m β) :
    Except ε α → m (Except ε β)
  | Except.ok a => f a
  | Except.error e => pure (Except.error e)

/-- `ExceptT.bind`, declared as in its library module: the bind of the instance is projected and
incremented before the partial application of `bindCont` and its application, which the closure
route takes at the inline-closure header. -/
@[always_inline, inline] def exceptBind {ε : Type} {m : Type → Type} {α β : Type} [Monad m]
    (ma : ExceptT ε m α) (f : α → ExceptT ε m β) : ExceptT ε m β :=
  ExceptT.mk <| ma.run >>= bindCont f

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean exceptBind

/-- `ExceptT.map`, declared as in its library module: the instance and its applicative field are
released after their fields are projected, before the partial application, which the closure route
takes at the inline-closure header on the owned instance. `certilean` certifies it. -/
@[always_inline, inline] def exceptMap {ε : Type} {m : Type → Type} {α β : Type} [Monad m]
    (f : α → β) (x : ExceptT ε m α) : ExceptT ε m β :=
  ExceptT.mk <| x >>= fun a => match a with
    | (Except.ok a) => pure <| Except.ok (f a)
    | (Except.error e) => pure <| Except.error e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean exceptMap

/-- `StateT.bind`, declared as in its library module: the instance is released after its bind
field is projected, before the partial application. `certilean` certifies it. -/
@[always_inline, inline] def stateBind {σ : Type} {m : Type → Type} {α β : Type} [Monad m]
    (x : StateT σ m α) (f : α → StateT σ m β) : StateT σ m β :=
  fun s => do let (a, s) ← x s; f a s

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stateBind

/-- `ReaderT.bind`, declared as in its library module: the instance is released after its bind
field is projected, before the partial application. `certilean` certifies it. -/
@[always_inline, inline] def readerBind {ρ : Type} {m : Type → Type} {α β : Type} [Monad m]
    (x : ReaderT ρ m α) (f : α → ReaderT ρ m β) : ReaderT ρ m β :=
  fun r => do let a ← x r; f a r

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readerBind

/-- `exceptMap` paired with its argument: the releases and the partial application are those of
`exceptMap`, but the pair is built through a reset join point, which the validator route does not
take. The counted route certifies it. -/
@[always_inline, inline] def exceptMapPair {ε : Type} {m : Type → Type} {α β : Type} [Monad m]
    (f : α → β) (x : ExceptT ε m α) : ExceptT ε m β × ExceptT ε m α :=
  (ExceptT.mk <| x >>= fun a => match a with
    | (Except.ok a) => pure <| Except.ok (f a)
    | (Except.error e) => pure <| Except.error e, x)

/-- certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: join point resetjp. -/
#guard_msgs (drop warning, all, whitespace := lax, substring := true) in
certilean_before_passes exceptMapPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean exceptMapPair
example := (exceptMapPair.certified.refines :
  HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

universe u v w

/-- `guard`, declared as in its library module: each arm of the `Decidable` branch projects a field
of the instance, releases the instance and applies the field. `certilean` certifies it. -/
@[always_inline, inline] def guardIf {f : Type → Type v} [Alternative f] (p : Prop) [Decidable p] :
    f Unit :=
  if p then pure () else failure

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guardIf

/-- `controlAt`, declared as in its library module: the instances are released after their fields
are projected, before the applications. `certilean` certifies it. -/
@[always_inline, inline]
def controlLift (m : Type u → Type v) {n : Type u → Type w} [MonadControlT m n] [Bind n]
    {α : Type u} (f : ({β : Type u} → n β → m (stM m n β)) → m (stM m n α)) : n α :=
  liftWith f >>= restoreM

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean controlLift

/-- `coeM`, declared as in its library module: the instances are released before the partial
application and the bind. `certilean` certifies it. -/
abbrev coeLift {m : Type u → Type v} {α β : Type u} [∀ a, CoeT α a β] [Monad m] (x : m α) : m β := do
  let a ← x
  pure (CoeT.coe a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean coeLift

/-- `guardIf` with a second branch in an arm: the closure route reads no branch inside an arm.
The counted route certifies it. -/
@[always_inline, inline] def guardTwice {f : Type → Type v} [Alternative f] (p q : Prop)
    [Decidable p] [Decidable q] : f Unit :=
  if p then (if q then pure () else failure) else failure

/-- certilean: G (residual): callee: the body validator leaves 3 holes in the body of -/
#guard_msgs (drop warning, all, whitespace := lax, substring := true) in
certilean_before_passes guardTwice

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guardTwice
example := (guardTwice.certified.refines :
  HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

open Meta Elab Term CertiLean.Tactic.Certify in
/-- The name of the generated declaration `f` and its evaluation at the LP64 configuration of
`f.certified.input`, recomputed from the recording `f.certified.record`. -/
def loweredOf (f : Ident) : TermElabM (Name × FunctionEvaluation) := do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let inline ← Calls.inlineInput (f ++ `certified ++ `input)
  let recording ← evalRecording (f ++ `certified ++ `record)
  match evaluate (Config.lp64With inline) recording with
  | .error _ => throwError "{f} does not evaluate"
  | .ok evaluation =>
    let some definition := evaluation.definitions.find? (·.declaration.name == f)
      | throwError "{f} has no lowered definition"
    return (f, definition)

open Meta Elab Term CertiLean.Tactic.Certify in
/-- `lowered_function% f`: the literal Clight function that `certilean f` lowers for `f`. -/
elab "lowered_function% " f:ident : term => do
  return Calls.quote (← loweredOf f).2.lowered.function

open Meta Elab Term CertiLean.Tactic.Certify in
/-- `lowered_identifier% f`: the literal Clight identifier of the function lowered for `f`. -/
elab "lowered_identifier% " f:ident : term => do
  return Calls.quote (LP64ClightContext.sourceIdentifier (← loweredOf f).2.definition.name)

/-- `lowered_member% f`: the lowered function of `f`, at its identifier, is a definition of
`f.certified.input.program`; `lowered_member% f in g`: of `g.certified.input.program`, the program of
a body that calls `f` (`Closing.Input.lowered_mem`). -/
syntax "lowered_member% " ident (" in " ident)? : term

open Meta Elab Term CertiLean.Tactic.Certify in
elab_rules : term
  | `(lowered_member% $f $[in $g]?) => do
    let (f, evaluation) ← loweredOf f
    let program ← match g with
      | some g => realizeGlobalConstNoOverloadWithInfo g
      | none => pure f
    Calls.loweredMember (Lean.mkConst (program ++ `certified ++ `input))
      (LP64ClightContext.sourceIdentifier evaluation.definition.name)
      (.function (.internal evaluation.lowered.function))

open Meta Elab Term CertiLean.Tactic.Certify in
/-- `header_member% f "name" definition`: `definition`, at the identifier of `name`, is a
definition of `f.certified.input.program` from the LP64 header (`Closing.Input.header_mem`, whose
lookup and filter premises the kernel checks by `rfl`). -/
elab "header_member% " f:ident name:str definition:term:max : term => do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let definitionE ← instantiateMVars (← elabTerm definition (some (Lean.mkConst ``Clight.GlobDef)))
  let input := Lean.mkConst (f ++ `certified ++ `input)
  return mkAppN (Lean.mkConst ``Closing.Input.header_mem)
    #[input, Calls.quote (LP64ClightContext.sourceIdentifier name.getString), definitionE,
      ← mkEqRefl (Lean.mkConst ``Bool.false),
      ← mkEqRefl (mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``Clight.GlobDef)
        definitionE), ← mkEqRefl (Lean.mkConst ``Bool.false)]

open Meta Elab Term CertiLean.Tactic.Certify in
/-- `by_value% f`: the parameters of the function lowered for `f` are passed by value. -/
elab "by_value% " f:ident : term => do
  Calls.byValueParametersProof (← loweredOf f).2.lowered.function.parameters

/-- The external definition of `lean_inc` in the LP64 header. -/
abbrev leanIncDefinition : Clight.GlobDef :=
  .function (.external (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context] .void
    Clight.defaultCallingConvention)

/-- The Clight function that `certilean natId` lowers for `natId`. -/
def natIdFunction : Clight.Function := lowered_function% natId

/-- The Clight identifier of `natIdFunction`. -/
def natIdIdentifier : Clight.Ident := lowered_identifier% natId

/-- The source calls of `natId` on the tagged `a` with `a < 2 ^ 63`: from every state back to the
same state, with the tagged `a`. -/
def natIdCall (name : Name) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  name = ``natId ∧ finalState = state ∧
    ∃ a, a < 2 ^ 63 ∧ arguments = [.tagged a] ∧ result = .tagged a

example (state : CertiLean.Runtime.State) :
    natIdCall ``natId [.tagged 5] state state (.tagged 5) :=
  ⟨rfl, rfl, 5, by decide, rfl, rfl⟩

/-- The condition on the callee table of a program under which `natIdFunction` runs as a counted
callee (`NatIdTable.calleesRun`): the definition names of `program` are distinct, and its
definitions hold `lean_inc` from the LP64 header and `natIdFunction` at `natIdIdentifier`. -/
structure NatIdTable (program : CheckedProgram) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  leanInc : (LP64ClightContext.sourceIdentifier "lean_inc", leanIncDefinition) ∈
    program.input.definitions
  member : (natIdIdentifier, Clight.GlobDef.function (.internal natIdFunction)) ∈
    program.input.definitions

set_option maxRecDepth 65536 in
/-- The generated program of `natId` satisfies `NatIdTable` (`Closing.Input.header_mem` and
`Closing.Input.lowered_mem`). -/
theorem natIdTable : NatIdTable natId.certified.input.program :=
  ⟨natId.certified.input.programCertificate.definitionNamesNodup,
    header_member% natId "lean_inc" leanIncDefinition, lowered_member% natId⟩

set_option maxRecDepth 65536 in
/-- **The generated `natId` computes.** In every program with `NatIdTable`, on every odd word,
`natIdFunction` returns the same word at the dispatcher: its `lean_inc` is the tagged rule
`RefCountRuntimeLayer.Call.taggedInc` of the dispatcher, which keeps the memory. -/
theorem NatIdTable.computes {program : CheckedProgram} (table : NatIdTable program)
    {word : UInt64} (odd : word % 2 = 1) :
    Computes program (dispatcher program) natIdFunction [.long word] (.long word) :=
  computes_of_callsReturn_reader
    (var := declaredParameterValue? natIdFunction.parameters [.long word])
    (nodup_of_natNodupCheck_map Clight.Positive.toNat rfl) (by_value% natId) rfl
    ⟨fun _ => rfl, trivial⟩ (fun h => member_of_declaredParameterValue? h)
    (fun _ => .label (.sequence (.sequence (.next (.external
      ⟨table.namesNodup, table.leanInc, by decide⟩
      (fun _ => rfl)
      (fun memory => ⟨_, memory, .refl memory,
        (DataRuntimeIncludes.refCount (dataRuntimeIncludes_dispatcher _)).call (.taggedInc odd)⟩)
      (.next (.sequence (.next (.tail fun _ => rfl)))))))))

/-- In every program with `NatIdTable`, `natIdFunction` has a symbol at the dispatcher, and at
every runtime the pointer to its block finds it. -/
theorem NatIdTable.symbol {program : CheckedProgram} (table : NatIdTable program) :
    ∃ block, (clightModel program (dispatcher program)).findSymbol natIdIdentifier = some block ∧
      ∀ base : Interface, (clightModel program base).findFunction (.pointer block Offset.zero) =
        some (.internal natIdFunction) :=
  exists_codeBlock_of_member table.namesNodup table.member _

/-- **`CalleesRun` at a generated callee.** In every program with `NatIdTable`, for every
projection identifiers and every code map `code` that sends `natId` to the pointer to the block of
`natIdFunction`, every source call of `natIdCall` is the counted run at headroom 0, at the
dispatcher, of the generated `natIdFunction`, whose type is the callee type of `lean_apply_1`. -/
theorem NatIdTable.calleesRun {program : CheckedProgram} (table : NatIdTable program)
    (projectionIds : ProjectionHeaderClight.Identifiers) {code : Name → Value} {block : Block}
    (symbol : (clightModel program (dispatcher program)).findSymbol natIdIdentifier = some block)
    (codePointer : code ``natId = .pointer block Offset.zero) :
    CalleesRun program (dispatcher program) projectionIds code natIdCall := by
  refine CalleesRun.of_computes (fun _ _ _ _ _ _ _ => rfl) ?_
  rintro name arguments state finalState result ⟨rfl, rfl, a, small, rfl, rfl⟩
  obtain ⟨found, symbol', find⟩ := table.symbol
  cases symbol.symm.trans symbol'
  have bound : CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 = 2 ^ 63 := by
    decide
  refine ⟨rfl, natIdFunction, by rw [codePointer]; exact find _, ?_, ?_⟩
  · show ClightSemantics.functionType natIdFunction =
      ClosureApplicationRuntimeLayer.calleeFunctionType 1
    first | rfl | decide
  intro allocation argumentValues related
  cases related with
  | cons first rest =>
    cases rest with
    | nil =>
      obtain ⟨firstRepresentation, -⟩ := first
      cases firstRepresentation
      exact ⟨_, table.computes (IsScalarRuntimeLayer.taggedWord_odd a),
        fun _ => ⟨.tagged _ (by rw [bound]; exact small), trivial⟩⟩

/-- In every program with `NatIdTable`, the code map that sends every name to the pointer to the
block of `natIdFunction` satisfies `CalleesRun` for `natIdCall` at the dispatcher, at every
projection identifiers. -/
theorem NatIdTable.codeMap {program : CheckedProgram} (table : NatIdTable program) :
    ∃ code : Name → Value, ∀ projectionIds : ProjectionHeaderClight.Identifiers,
      CalleesRun program (dispatcher program) projectionIds code natIdCall := by
  obtain ⟨block, symbol, -⟩ := table.symbol
  exact ⟨fun _ => .pointer block Offset.zero, fun projectionIds =>
    table.calleesRun projectionIds symbol rfl⟩

/-- **`countedApplicationsRefine` at a generated callee.** In every program with `NatIdTable`, for
the code maps of `NatIdTable.calleesRun`, the matched saturating applications of closures of
`natId` refine to the external call of `lean_apply_n` in
`ClosureApplicationRuntimeLayer.extend program (dispatcher program)`, at headroom 0. -/
theorem NatIdTable.applicationsRefine {program : CheckedProgram} (table : NatIdTable program)
    (projectionIds : ProjectionHeaderClight.Identifiers) {code : Name → Value} {block : Block}
    (symbol : (clightModel program (dispatcher program)).findSymbol natIdIdentifier = some block)
    (codePointer : code ``natId = .pointer block Offset.zero) :
    CountedApplicationsRefine (ClosureApplicationRuntimeLayer.extend program (dispatcher program))
      projectionIds code (MatchedApplyClosure natIdCall) 0 :=
  countedApplicationsRefine (table.calleesRun projectionIds symbol codePointer)
    (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl)

/-- **The instance at the generated program of `natId`.** Some code map satisfies `CalleesRun`
for `natIdCall` at the dispatcher of `natId.certified.input.program`, at every projection
identifiers (`NatIdTable.codeMap` at `natIdTable`). -/
theorem natId_calleesRun :
    ∃ code : Name → Value, ∀ projectionIds : ProjectionHeaderClight.Identifiers,
      CalleesRun natId.certified.input.program (dispatcher natId.certified.input.program)
        projectionIds code natIdCall :=
  natIdTable.codeMap

/-- info: #assert_axioms: checked 13, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natAdd_symbol natAdd_findFunction natAdd_calleesRun natAdd_applicationsRefine
  natAddApplication natAddSharedApplication natIdTable NatIdTable.computes NatIdTable.symbol
  NatIdTable.calleesRun NatIdTable.codeMap NatIdTable.applicationsRefine natId_calleesRun

end CertiLeanTest.Header.ApplyCallees
