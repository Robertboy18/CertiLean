/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanCertify.Extern
import CertiLeanTest.Certify.ArrayCall
import CertiLeanTest.Certify.ConstantRead
import CertiLeanTest.Certify.ContractCounted
import CertiLeanTest.Certify.ContractTail
import CertiLeanTest.Certify.Ground
import CertiLeanTest.Certify.IntArith
import CertiLeanTest.Certify.MemberArguments
import CertiLeanTest.Certify.NatArith
import CertiLeanTest.Certify.OnceRead
import CertiLeanTest.Certify.OwnedBigDrops
import CertiLeanTest.Certify.ScalarReads
import CertiLeanTest.Heap.CoveredGroundRead
import CertiLeanTest.Heap.CoveredResetScalar

/-!
# Tests of the claims that certify reports

certify states the premises and the runtime scope of the claim of a certified function from the
head of the statement of its principal theorem (`CertiLeanCertify.claimForm?`, read by
`claimPremises` and `claimScope`), and lists a function of the ground route at the initial memory of the program by
that head too (`claimInitial`), not by the absence of premises. These checks run the functions of
the report on the theorems of the test modules `Certify.ConstantRead`, `Certify.Ground`,
`Certify.ArrayCall`, `Certify.OnceRead`, `Certify.ScalarReads`, `Certify.ContractCounted`,
`Certify.IntArith`, `Certify.NatArith`, `Certify.ContractTail`, `Certify.OwnedBigDrops`,
`Certify.MemberArguments`, `Heap.CoveredGroundRead` and `Heap.CoveredResetScalar`:
* `bigWordAgain` and `windowsAgain`, reads of the scalar constants `bigWord` (`UInt64`) and
  `System.Platform.isWindows` (`Bool`, IR type `UInt8`), are claimed at `StaticCallRefinesAt`:
  the premise is `StaticValues.PlacedAt caller` (the global of each static holds a value of the IR
  type of the signature of its name), the runtime scope `EndToEnd.dispatcher`, and neither is a
  claim at the initial memory;
* `smallCountAgain`, a read of a `Nat` constant, keeps `StaticValues.Placed caller`;
* `pickPairInitial`, the claim of `pickPair` at `GroundInitialRefines`, has no premise and is a
  claim at the initial memory, with the runtime scope `EndToEnd.dispatcher at the initial memory`;
  the claim of `pickPair` itself, `GroundConstructorInitialRuns`, is not in that class (it is
  listed by its own head);
* `ArrayCall.single`, the literal `#[a]` on the array route, is claimed at `ArrayCallRefines`: the
  premises are the array tie and, in a program that defines a `String` extern, the string tie, and
  the runtime scope says that the claim covers in-place pushes only. Distinct from the premise, `arrayDomains` gives the domains of the
  source steps of the `Array` calls: `Array.push` steps only on an array object with the
  single-threaded count one and `size < capacity`, and `Array.mkEmpty` only at a capacity whose
  object size fits. `Nat.add`, outside the table of the array route, has no array domain;
* the recording of `OnceRead.onceLong`, which leaves the chains of the closed terms it reads out,
  is cut (`Recording.isCut`): the bridge phase compares it with the adapted text, and certify
  reports its comparison as adapted; that of `OnceRead.onceScalar` is not, and is compared with
  `emitCForDecls` exactly;
* `UInt16.xor`, an `@[extern]` function with a header row, is certified by the header route
  (`headerVerdict?`, the function of certify's report), before the record and bridge phases: its
  comparison is `BridgeComparison.header` whether or not a recording is cut, and its JSON has the
  field `"bridge": "header"`, so a certified function of the header route is never reported as
  compared with `emitCForDecls`;
* `ScalarReads.shouldFlatten`, `sizeOr`, `ofAccuracy` and `toCode`, claimed at
  `ScalarShapedCallRefines`, state `ParametersShaped entry`, `ParametersClaimed entry` and
  `ScalarHeapReady caller` at the runtime of their statement;
* `addBigWordSucc`, claimed at `Closing.WarmModuleCallRefinesAt` under `Closing.TablesWarm`, states
  the two parts of that predicate, `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller`;
* `ContractCounted.least`, `dropLeft` and `clampInt`, claimed at `CountedContractCallRefines`, state
  `CountsReady entry` and the scope of the assumed big-number contracts;
* `ContractTail.allLt5`, a body with a self call in tail position after a comparison of the
  contract registry, claimed at `HeaderContractShapedCallRefines`, states `ParametersShaped entry`,
  `CountsReady caller` and `MpzTied caller` and the scope of the assumed
  big-number contracts at the generated-main data runtime; its typed claim
  `allLt5.certified.typed` (`HeaderContractTypedCallRefines`), at the type table whose one type has
  the layouts of all the constructors of `List` with the theorem that they cover its tags
  (`tableComplete`), states only `CountsReady caller` and `MpzTied caller`; `allLt5AtNil`, the
  typed claim at a type table whose one type has the layout of `List.nil` alone, states
  `ParametersOfTypes entry`;
* `IntArith.addOf` (`IntArithCallRefines`), `IntArith.width` (`HeaderIntArithCallRefines`) and
  `OnceRead.onceKeysThenMul` (`IntArithOnceCallRefines`) have the scopes of the `Int` arithmetic
  contracts, the last with `OnceStatics.Warm caller`;
* `NatArith.shlOf` and `NatArith.powOf` (`NatCallRefines`), calls of the exported `Nat` runtime
  functions of `Nat.shiftLeft` and `Nat.pow`, have no premise and the scope of the contracts of
  the exported `Nat` runtime functions under the MPZ tie;
* `CoveredGroundRead.nameIf`, a read of the ground static `names` on the covered read route, is
  claimed, for every map `value` of values of the statics, at an existential over a counted
  signature that ends in `CoveredEntryRefinesWarmFrom` under `Closing.TablesWarm`: it states its
  typing hypothesis (each once cell of the call table has a value of its IR type),
  `ImageUnshared entry` and the two parts of `Closing.TablesWarm`, `StaticValues.PlacedAt caller`
  and `OnceStatics.Warm caller`, with the scope of the inline-closure header from new image
  objects after the objects of a caller state (`coveredFromScope`), in the plain and the JSON
  report;
* `CoveredGroundRead.greetIf`, an owned read of the ground static `greeting` on the covered read
  route, is claimed at an existential over a counted signature that ends in `ReadCallRefines true`
  under `Closing.TablesWarm`: it states its typing hypothesis, `Persistent statics entry`, the
  source invariants of the entry state (`Invariant.Entry`, `ChildrenPresent`, `CascadeHeap`,
  `ArgumentsAllocated`, `ParametersTyped`, `CountsReady`) and the two parts of
  `Closing.TablesWarm`, with the scope of the inline-closure header from every caller source state
  where the owned arguments have the ownership invariant, in the plain and the JSON report;
* `CoveredResetScalar.setText`, a body that reads a scalar field of its structure parameter before
  the reset block of that parameter, is claimed at `CoveredScalarJoinsEntryRefines`: it states
  `ImageUnshared entry`, `TaggedBelow32 entry`, `ObjectShape.Holds layoutsOf entry` and
  `ScalarHeapReady entry`, a claim at level (1) under these premises, and its scope says that the
  heap image holds no constructor cell at the parameter, in the plain and the JSON report;
* `OwnedBigDrops.keepOrCons.certified.owned_big`, the owned-big claim from the room `1` for one
  increment (`OwnedBigCallRefinesFromAtPrims 1 0`), is a claim at level (1) under premises: it
  states `OwnedLocalsReady entry`, `DropsBig entry`, `CountsReady 1 caller` and `MpzTied caller`
  and the scope of the assumed big-number contracts; the owned-big claim at the room `0`,
  `OwnedBigDrops.dropCall.certified.owned_big` (`OwnedBigCallRefinesAtPrims`), keeps its class and
  is not classified;
* `MemberArguments.Status.bothOk`, certified on the shaped route of the module at
  `ShapedModuleCallRefines`, states `ParametersShaped entry`; its typed claim
  `Status.bothOk.certified.typed` (`TypedModuleCallRefines`), at the type context that gives its
  parameters the layouts of all the constructors of `Status` with the theorems that they cover the
  tags of `Status` (`typeContextComplete`), has no premise; `bothOkAtOk`, the typed claim at a type
  context that gives every local the layout of `Status.ok` alone, states
  `ParametersRepresent entry`;
* a statement whose head certify does not decode, `Nat.add_comm`, is reported as unclassified (the
  line `  claim: unclassified (...)` and the field `"claim": "unclassified"`), never as a claim
  without premises, and `unclassifiedClaims`, the principal theorems `f.certified.refines` and
  `f.certified.refines_initial_closed` of this module's environment that certify does not decode, is
  empty.

`reportOf` gives the lines of the plain report under a certified function and its JSON fields of the
claim (`claimLines`, `claimFields`), as certify prints them: those of `bigWordAgain` and
`windowsAgain` state the premise `StaticValues.PlacedAt caller` and the scope
`EndToEnd.dispatcher`; that of `onceLong` has the line `  bridge: adapted (...)` and the field
`"bridge": "adapted"`, and that of `onceScalar` neither; both state the premise
`OnceStatics.Warm caller`. `headerBridgeOf` runs the header route of certify on a function and
gives the comparison that the report states for its verdict (`BridgeComparison.ofVerdict?`).

The checks are `#guard_msgs` of `#eval`s, evaluated when this module is elaborated.
-/

namespace CertiLeanTest.Certify.ClaimReport

open Lean CertiLeanCertify CertiLean.Tactic

/-- The claim of `pickPair` at the initial memory with an uncounted object at the address of each
static, without its constructor objects and its run. -/
theorem pickPairInitial :
    CertiLean.EndToEnd.GroundInitialRefines GroundTests.pickPair.certified.program
      GroundTests.pickPair.certified.statics GroundTests.pickPair.certified.function
      GroundTests.pickPair.certified.declaration GroundTests.pickPair.certified.code :=
  GroundTests.pickPair_refines.groundConstructorInitialRefines.groundInitialRefines

/-- The premises, the runtime scope and the class at the initial memory of the claim `refines`,
as the report states them. -/
def claimText (refines : Name) : CoreM String := do
  let env ← getEnv
  let premises := match claimPremises env refines with
    | some premises => toString premises
    | none => "unclassified"
  return s!"{premises} | {claimScope env refines} | initial {claimInitial env refines}"

/--
info: "#[StaticValues.PlacedAt caller] | EndToEnd.dispatcher | initial false"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.bigWordAgain.certified.refines

/--
info: "#[StaticValues.PlacedAt caller] | EndToEnd.dispatcher | initial false"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.windowsAgain.certified.refines

/--
info: "#[StaticValues.Placed caller] | EndToEnd.dispatcher | initial false"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.smallCountAgain.certified.refines

/--
info: "#[] | EndToEnd.dispatcher at the initial memory | initial true"
-/
#guard_msgs in
#eval claimText ``pickPairInitial

/--
info: "#[] | EndToEnd.dispatcher at the initial memory | initial false"
-/
#guard_msgs in
#eval claimText ``GroundTests.pickPair.certified.refines

/--
info: "#[ArrayCall.ArrayTie caller, StringCall.StringTie caller if ArrayCall.StringsDefined program, ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayCall.single.certified.refines

/--
info: #["Array.mkEmpty: arguments = [t, CertiLean.Runtime.Value.tagged c] ∧ CertiLean.Source.Model.CapacityFits c (ArrayOp.Step)",
  "Array.push: arguments = [t, CertiLean.Runtime.Value.heap a, v] ∧ state.heap a = some o ∧ o.header.references = CertiLean.Runtime.RefCount.singleThreaded 1 ∧ o.payload = CertiLean.Runtime.Payload.array n c elements ∧ n < c ∧ v.IsObject (ArrayOp.Step)"]
-/
#guard_msgs in
#eval arrayDomains #[``Array.push, ``Array.mkEmpty, ``Nat.add]

/-! The conditions nested under a later existential of a step are domains too: `String.Pos.Raw.get'`
steps only at a position that is not the end (the proposition of its proof binder), and
`String.Pos.Raw.next'` only where the next position is below the bound, with that binder kept. -/

/--
info: #["String.Pos.Raw.next': arguments = [CertiLean.Runtime.Value.heap a, CertiLean.Runtime.Value.tagged n, p] ∧ state.heap a = some o ∧ o.payload = CertiLean.Runtime.Payload.string size capacity length bytes ∧ CertiLean.Runtime.stringRuntimeBytes text = bytes ∧ String.Pos.Raw.IsValid text { byteIdx := n } ∧ ¬String.Pos.Raw.atEnd text { byteIdx := n } = true ∧ ∃ ne,\n  (String.Pos.Raw.next' text { byteIdx := n } ne).byteIdx <\n    CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 (ArrayOp.Step)",
  "String.Pos.Raw.get': arguments = [CertiLean.Runtime.Value.heap a, CertiLean.Runtime.Value.tagged n, p] ∧ state.heap a = some o ∧ o.payload = CertiLean.Runtime.Payload.string size capacity length bytes ∧ CertiLean.Runtime.stringRuntimeBytes text = bytes ∧ n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧ String.Pos.Raw.IsValid text { byteIdx := n } ∧ ¬String.Pos.Raw.atEnd text { byteIdx := n } = true (ArrayOp.Step)"]
-/
#guard_msgs in
#eval arrayDomains #[``String.Pos.Raw.next', ``String.Pos.Raw.get']

/-- Whether the recording `f.certified.record` of `f` leaves closed-term chains out. -/
def cutOf (f : Name) : CoreM Bool :=
  return (← CertiLean.Tactic.Certify.evalRecording (f ++ `certified ++ `record)).isCut

/-- info: (true, false) -/
#guard_msgs in
#eval return (← cutOf `OnceRead.onceLong, ← cutOf `OnceRead.onceScalar)

/-- The lines of the plain report under the certified function whose refinement theorem is
`refines`, with the domains `domains` and the bridge comparison adapted when `adapted`, exact
otherwise (`claimLines`), and its JSON fields `level1Scope` and those of `claimFields`, as certify
prints them. -/
def reportOf (refines : Name) (domains : Array String := #[]) (adapted := false) :
    CoreM (Array String × String) := do
  let bridge? := some (if adapted then BridgeComparison.adapted else .exact)
  let env ← getEnv
  let premises := (claimPremises env refines).getD #[]
  let classified := (claimPremises env refines).isSome
  return (claimLines premises domains bridge? classified, (Json.mkObj <|
    ("level1Scope", toJson (claimScope env refines)) ::
      claimFields premises domains bridge? classified).compress)

/--
info: (#["  premise: StaticValues.PlacedAt caller"],
  "{\"level1Scope\":\"EndToEnd.dispatcher\",\"premises\":[\"StaticValues.PlacedAt caller\"]}")
-/
#guard_msgs in
#eval reportOf ``ConstantReadTests.bigWordAgain.certified.refines

/--
info: (#["  premise: StaticValues.PlacedAt caller"],
  "{\"level1Scope\":\"EndToEnd.dispatcher\",\"premises\":[\"StaticValues.PlacedAt caller\"]}")
-/
#guard_msgs in
#eval reportOf ``ConstantReadTests.windowsAgain.certified.refines

/--
info: (#["  premise: OnceStatics.Warm caller"],
  "{\"level1Scope\":\"EndToEnd.dispatcher\",\"premises\":[\"OnceStatics.Warm caller\"]}")
-/
#guard_msgs in
#eval do reportOf ``OnceRead.onceScalar.certified.refines (adapted := ← cutOf `OnceRead.onceScalar)

/--
info: (#["  premise: OnceStatics.Warm caller",
    "  bridge: adapted (compared with Lean's emitter on its sections alone, with the declarations of the closed terms whose chains the recording leaves out turned into their once cells, slots and initializer prototypes, not with emitCForDecls)"],
  "{\"bridge\":\"adapted\",\"level1Scope\":\"EndToEnd.dispatcher\",\"premises\":[\"OnceStatics.Warm caller\"]}")
-/
#guard_msgs in
#eval do reportOf ``OnceRead.onceLong.certified.refines (adapted := ← cutOf `OnceRead.onceLong)

/-- The verdict of certify's header route for `f` in this module's environment, as the module's
and the certifying one (`headerVerdict?`): its fragment, the bridge comparison that the report
states for it with the recording not cut and cut (`BridgeComparison.ofVerdict?`), and the JSON
fields of `claimFields` at the first. -/
def headerBridgeOf (f : Name) : CoreM String := do
  let env ← getEnv
  let context : Context := { fileName := "ClaimReport", fileMap := default, options := {} }
  let some (verdict, _) ← headerVerdict? context env (some env) f | return "no header verdict"
  let fragment := match verdict with
    | .certified certified => certified.fragment
    | .rejected rejection => s!"rejected: {rejection.reason}"
  let bridge? := BridgeComparison.ofVerdict? verdict false
  return s!"{fragment} | {repr bridge?} | {repr (BridgeComparison.ofVerdict? verdict true)} | \
    {(Json.mkObj (claimFields #[] #[] bridge? true)).compress}"

/--
info: "header | some (CertiLeanCertify.BridgeComparison.header) | some (CertiLeanCertify.BridgeComparison.header) | {\"bridge\":\"header\"}"
-/
#guard_msgs in
#eval headerBridgeOf ``UInt16.xor

/-! The claims of the routes whose premises an earlier decoder left out. -/

/--
info: "#[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.shouldFlatten.certified.refines

/--
info: "#[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.sizeOr.certified.refines

/--
info: "#[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.ofAccuracy.certified.refines

/--
info: "#[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.toCode.certified.refines

/--
info: "#[StaticValues.PlacedAt caller, OnceStatics.Warm caller] | EndToEnd.dispatcher | initial false"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.addBigWordSucc.certified.refines

/--
info: "#[CountsReady entry] | EndToEnd.dispatcher with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``ContractCountedTests.least.certified.refines

/--
info: "#[CountsReady entry] | EndToEnd.dispatcher with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``ContractCountedTests.dropLeft.certified.refines

/--
info: "#[CountsReady entry] | EndToEnd.dispatcher with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``ContractCountedTests.clampInt.certified.refines

/--
info: "#[ParametersShaped entry, CountsReady caller, MpzTied caller] | generated-main data runtime with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractTail.allLt5.certified.refines

/--
info: "#[CountsReady caller, MpzTied caller] | generated-main data runtime with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractTail.allLt5.certified.typed

/-- The type table whose one type has the layout of `List.nil` alone, the constructor of tag `0`
without fields. -/
def nilTable : CertiLean.Simulation.Concrete.Heap.TypeTable := [[(⟨0, 0, 0, 0⟩, [])]]

/-- The typed claim of `ContractTail.allLt5` at `nilTable`, with the type `0` for every local: its
premise `ParametersOfTypes nilTable` says that the argument is the empty list, more than its
typing. -/
def allLt5AtNil :=
  CertiLean.EndToEnd.HeaderContractShapedCallRefines.typed nilTable (fun _ => some 0)
    (by decide +kernel) CertiLeanTest.Certify.ContractTail.allLt5.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady caller, MpzTied caller] | generated-main data runtime with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``allLt5AtNil

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.IntArith.addOf.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts and the Int arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.IntArith.width.certified.refines

/--
info: "#[] | EndToEnd.natCallRuntime with the assumed big-number contracts and the contracts of the exported Nat runtime functions, under the MPZ tie at every ghost of the route | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.NatArith.shlOf.certified.refines

/--
info: "#[] | EndToEnd.natCallRuntime with the assumed big-number contracts and the contracts of the exported Nat runtime functions, under the MPZ tie at every ghost of the route | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.NatArith.powOf.certified.refines

/--
info: "#[OnceStatics.Warm caller] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``OnceRead.onceKeysThenMul.certified.refines

/--
info: (#["  premise: ParametersShaped entry", "  premise: ParametersClaimed entry", "  premise: ScalarHeapReady caller"],
  "{\"level1Scope\":\"runtime CertiLean.EndToEnd.Closing.Input.headerRuntime\",\"premises\":[\"ParametersShaped entry\",\"ParametersClaimed entry\",\"ScalarHeapReady caller\"]}")
-/
#guard_msgs in
#eval reportOf ``CertiLeanTest.Certify.ScalarReads.shouldFlatten.certified.refines

/--
info: (#["  premise: CountsReady entry"],
  "{\"level1Scope\":\"EndToEnd.dispatcher with the assumed big-number contracts\",\"premises\":[\"CountsReady entry\"]}")
-/
#guard_msgs in
#eval reportOf ``ContractCountedTests.least.certified.refines

/-! The claim of the covered read route states its typing hypothesis, `ImageUnshared entry` and
the parts of `Closing.TablesWarm`. -/

/--
info: "#[∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1, ImageUnshared entry, StaticValues.PlacedAt caller, OnceStatics.Warm caller] | the inline-closure header from callers whose arguments a heap image places after the uncounted objects of a caller state (new constructor objects with no size_t field and no scalar byte; the caller's objects may have scalar fields) and whose owned arguments are ImageUnshared: no image object shared between them or with the fields of the heap image, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredGroundRead.nameIf.certified.refines

/--
info: (#["  premise: ∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1", "  premise: ImageUnshared entry",
    "  premise: StaticValues.PlacedAt caller", "  premise: OnceStatics.Warm caller"],
  "{\"level1Scope\":\"the inline-closure header from callers whose arguments a heap image places after the uncounted objects of a caller state (new constructor objects with no size_t field and no scalar byte; the caller's objects may have scalar fields) and whose owned arguments are ImageUnshared: no image object shared between them or with the fields of the heap image, one thread\",\"premises\":[\"∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1\",\"ImageUnshared entry\",\"StaticValues.PlacedAt caller\",\"OnceStatics.Warm caller\"]}")
-/
#guard_msgs in
#eval reportOf ``CertiLeanTest.Heap.CoveredGroundRead.nameIf.certified.refines

/-! A statement whose head certify does not classify is reported as unclassified, not as a claim
without premises. -/

/--
info: (#["  claim: unclassified (certify does not read the premises of this statement; they are those of the theorem, and the report lists none)"],
  "{\"claim\":\"unclassified\",\"level1Scope\":\"unclassified statement Eq\"}")
-/
#guard_msgs in
#eval reportOf ``Nat.add_comm

/-- The principal theorems `f.certified.refines` and `f.certified.refines_initial_closed` of the
environment, and the typed claims `f.certified.typed` of the shaped route (the principal theorems of
their functions), whose claim certify does not classify (`claimForm?`), sorted. -/
def unclassifiedClaims : CoreM (Array Name) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name info =>
    match name with
    | .str (.str _ "certified") "refines" | .str (.str _ "certified") "refines_initial_closed"
    | .str (.str _ "certified") "typed" =>
        if (claimForm? env info.type).isSome then names else names.push name
    | _ => names
  return names.qsort Name.lt

/-! The claim `ReadCallRefines true` of the owned reads of the covered read route (`greetIf`)
states its typing hypothesis, the persistence of the statics, the source invariants at the entry
state and the parts of `Closing.TablesWarm`. -/

/--
info: "#[∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1, Persistent statics entry, Invariant.Entry entry, ChildrenPresent entry, CascadeHeap entry, ArgumentsAllocated entry, ParametersTyped entry, CountsReady entry, StaticValues.PlacedAt caller, OnceStatics.Warm caller] | the inline-closure header from every caller source state where the owned arguments and a frame have the ownership invariant Entry, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredGroundRead.greetIf.certified.refines

/--
info: (#["  premise: ∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1", "  premise: Persistent statics entry",
    "  premise: Invariant.Entry entry", "  premise: ChildrenPresent entry", "  premise: CascadeHeap entry",
    "  premise: ArgumentsAllocated entry", "  premise: ParametersTyped entry", "  premise: CountsReady entry",
    "  premise: StaticValues.PlacedAt caller", "  premise: OnceStatics.Warm caller"],
  "{\"level1Scope\":\"the inline-closure header from every caller source state where the owned arguments and a frame have the ownership invariant Entry, one thread\",\"premises\":[\"∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1\",\"Persistent statics entry\",\"Invariant.Entry entry\",\"ChildrenPresent entry\",\"CascadeHeap entry\",\"ArgumentsAllocated entry\",\"ParametersTyped entry\",\"CountsReady entry\",\"StaticValues.PlacedAt caller\",\"OnceStatics.Warm caller\"]}")
-/
#guard_msgs in
#eval reportOf ``CertiLeanTest.Heap.CoveredGroundRead.greetIf.certified.refines

/-! The claim of the covered join route at a scalar field read before the reset block states
`ScalarHeapReady entry` beside the premises of the covered join claim. -/

/--
info: (#["  premise: ImageUnshared entry", "  premise: TaggedBelow32 entry", "  premise: ObjectShape.Holds layoutsOf entry",
    "  premise: ScalarHeapReady entry"],
  "{\"level1Scope\":\"the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread; at _uniq.1 the heap image holds no constructor cell that Lean allocates (every layout with a field has a scalar area there): the claim covers no call on a constructor object there\",\"premises\":[\"ImageUnshared entry\",\"TaggedBelow32 entry\",\"ObjectShape.Holds layoutsOf entry\",\"ScalarHeapReady entry\"]}")
-/
#guard_msgs (whitespace := lax) in
#eval reportOf ``CertiLeanTest.Heap.CoveredResetScalar.setText.certified.refines

/-! The owned-big claim from a positive room states the room as the premise `CountsReady 1` of the
caller world, beside the premises at its entry; the owned-big claim at the room `0` is not
classified. -/

/--
info: "#[OwnedLocalsReady entry, DropsBig entry, CountsReady 1 caller, MpzTied caller] | EndToEnd.dispatcher with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.OwnedBigDrops.keepOrCons.certified.owned_big

/--
info: "unclassified | unclassified statement CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigCallRefinesAtPrims | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.OwnedBigDrops.dropCall.certified.owned_big

/-! The typed claim of the shaped route has no premise at the type context that certify builds,
whose layouts are those of all the constructors of the parameter types; the shaped claim keeps the
parameter shapes, and a typed claim at another type context states `ParametersRepresent`. -/

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.typed

/--
info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.refines

/-- The type context that gives every local the layout of `Status.ok` alone, the constructor of
tag `0` without fields. -/
def okTypes : CertiLean.Simulation.Concrete.Heap.TypeContext := fun _ => some [⟨0, 0, 0, 0⟩]

/-- The typed claim of `Status.bothOk` at `okTypes`: its premise `ParametersRepresent okTypes`
says that both arguments are `Status.ok`, more than their typing. -/
def bothOkAtOk :=
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines.typed okTypes (by decide +kernel)
    CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.refines

/--
info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``bothOkAtOk

/-! Every claim of the test modules that this module imports, and of the library, is
classified. -/

/-- info: #[] -/
#guard_msgs in
#eval unclassifiedClaims

end CertiLeanTest.Certify.ClaimReport
