/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanCertify.Extern
import CertiLeanTest.Certify.ArrayCall
import CertiLeanTest.Certify.ArrayCall.Counted
import CertiLeanTest.Certify.ArrayCall.OwnedReads
import CertiLeanTest.Certify.ArrayCall.Updates
import CertiLeanTest.Certify.ByteArrayRoute
import CertiLeanTest.Certify.ConstantRead
import CertiLeanTest.Certify.ContractCounted
import CertiLeanTest.Certify.ContractTail
import CertiLeanTest.Certify.Ground
import CertiLeanTest.Certify.IntArith
import CertiLeanTest.Certify.JoinContract
import CertiLeanTest.Certify.MemberArguments
import CertiLeanTest.Certify.NatArith
import CertiLeanTest.Certify.NatArith.External
import CertiLeanTest.Certify.NatArith.Mixed
import CertiLeanTest.Certify.OnceCounted
import CertiLeanTest.Certify.OnceRead
import CertiLeanTest.Certify.OnceRead.Integers
import CertiLeanTest.Certify.OnceRead.Tactics
import CertiLeanTest.Certify.OwnedBigDrops
import CertiLeanTest.Certify.ScalarPrefix
import CertiLeanTest.Certify.ScalarReads
import CertiLeanTest.Certify.ShapedTable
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
`Certify.IntArith`, `Certify.NatArith`, `Certify.OnceCounted`, `Certify.ContractTail`, `Certify.JoinContract`,
`Certify.OwnedBigDrops`, `Certify.MemberArguments`, `Certify.ByteArrayRoute`,
`Heap.CoveredGroundRead` and
`Heap.CoveredResetScalar`:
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
* `ArrayCall.single`, the literal `#[a]` on the array route, is claimed at `ArrayCallRefines`, and
  certify adds that claim from the memories reached from the initial memory
  (`ArrayCallRefines.reachedRuns`), which the report states: no premise there, and from any other
  memory the counts and the array tie and, in a program that defines a `String` or `Thunk` extern,
  the string and thunk ties; the runtime scope says that the claim covers in-place pushes only. Distinct from the premise, `arrayDomains` gives the domains of the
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
  `ScalarShapedCallRefines`, state `ParametersShaped entry` and `ScalarHeapReady caller` at the
  runtime of their statement, and no `ParametersClaimed entry`: their claim context is the empty one,
  which every argument list meets; `ScalarPrefixTests.AccessRight.flags`, claimed at the empty shape
  context too, states `ScalarHeapReady caller` alone;
* `addBigWordSucc`, claimed at `Closing.WarmModuleCallRefinesAt` under `Closing.TablesWarm`, states
  the first part of that predicate, `StaticValues.PlacedAt caller`, and not the second,
  `OnceStatics.Warm caller`: its table of once cells has no cell, and every memory makes it warm
  (`OnceStatics.warm_nil`);
* `ContractCounted.least`, `dropLeft` and `clampInt`, claimed at `CountedContractCallRefines`, state
  `CountsReady entry` and the scope of the assumed big-number contracts;
* `ContractTail.allLt5`, a body with a self call in tail position after a comparison of the
  contract registry, claimed at `HeaderContractShapedCallRefines`, states `ParametersShaped entry`
  and the scope of the assumed big-number contracts at the generated-main data runtime, from every
  memory reached from the initial memory (its reached claim has no premise on the counts or the tie
  of the caller), and `CountsReady entry` from any other memory; its typed claim
  `allLt5.certified.typed` (`HeaderContractTypedCallRefines`), at the type table whose one type has
  the layouts of all the constructors of `List` with the theorem that they cover its tags,
  states `ParametersOfTypes entry` in the same scope, which is the stated assumption
  `ArgumentsRepresent` at the types of the parameters: the report reads that claim under the
  assumption (`typed_reached_assumed`) and lists no premise on the arguments; `allLt5AtNil`, the
  typed claim at a type table whose one type has the layout of `List.nil` alone, and
  `allLt5AtEmpty`, the typed claim at the empty type table, at which the premise holds of no
  argument, keep the premise: certify states no claim under the assumption at a table it did not
  compute;
* `JoinContractTests.bump`, a join body that calls `Nat.add`, claimed at
  `HeaderNatArithShapedCallRefines`, states the premises of `allLt5.certified.refines` and the scope
  of the assumed big-number contracts and the Nat arithmetic contracts at the generated-main data
  runtime;
* `JoinContractTests.pickW` and `satW`, wrappers over a join body of the Nat arithmetic and of the
  contract registry, claimed at `HeaderNatArithShapedModuleCallRefines` and
  `HeaderContractShapedModuleCallRefines`, state the premises and the scopes of the claims of `bump`
  and `allLt5`: the report reads their claims from every reached memory (`refines_reached`), with
  the counts at any other memory; beside the one of `pickW`, whose parameters are scalars, it lists
  the corollary from the initial memory of the program and the empty source heap
  (`refines_reached_initial`, `claimReachedInitial?`), never in its place;
* `IntArith.addOf` (`IntArithCallRefines`), `IntArith.width` (`HeaderIntArithCallRefines`) and
  `OnceRead.onceKeysThenMul` (`IntArithOnceCallRefines`) have the scopes of the `Int` arithmetic
  contracts, the last with `OnceStatics.Warm caller`;
* `NatArith.shlOf` and `NatArith.powOf` (`NatCallRefines`), calls of the exported `Nat` runtime
  functions of `Nat.shiftLeft` and `Nat.pow`, have no premise and the scope of the contracts of
  the exported `Nat` runtime functions under the MPZ tie;
* `ByteArrayRoute.byteAt` and `ByteArrayRoute.byteCount` (`ByteArrayCallRefines`), calls of
  `ByteArray.get` and `ByteArray.size`, have the byte array tie as their premise and the scope of the contracts of
  `lean_byte_array_size`, `lean_byte_array_fget`, `lean_byte_array_uget`, `lean_string_validate_utf8`, `lean_sarray_dec_eq`
  and `lean_byte_array_dec_lt` under the MPZ tie and the byte array tie;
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
  under `Closing.TablesWarm`, and from the memories reached from an initial world with statics at
  one that ends in `ReadCallReached true` (`refines_reached`, the claim the report reads): it
  states its typing hypothesis, `Persistent statics entry`, the source invariants of the entry
  state (`Invariant.Entry`, `ChildrenPresent`, `CascadeHeap`, `ArgumentsAllocated`,
  `ParametersTyped`; `CountsReady` only at the other memories) and the two parts of
  `Closing.TablesWarm`, with the scope of the inline-closure header from every caller source state
  where the owned arguments have the ownership invariant, then the reached memories, in the plain
  and the JSON report;
* `CoveredResetScalar.setText`, a body that reads a scalar field of its structure parameter before
  the reset block of that parameter, is claimed at `CoveredScalarJoinsEntryRefines`: it states
  `ImageUnshared entry`, `TaggedBelow32 entry` and `ObjectShape.Holds layoutsOf entry`, a claim
  by compiler IR → C refinement under these premises whose conclusion also relates the scalar fields of the source
  heap to the placed memory (`ScalarHeapReady`), at `coveredScope`, in the plain and the JSON
  report;
* `OwnedBigDrops.keepOrCons.certified.owned_big`, the owned-big claim from the room `1` for one
  increment (`OwnedBigCallRefinesFromAtPrims 1 0`), is a claim by compiler IR → C refinement under premises: it
  states `OwnedLocalsReady entry`, `DropsBig entry`, `CountsReady 1 caller` and `MpzTied caller`
  and the scope of the assumed big-number contracts; the owned-big claim at the room `0`,
  `OwnedBigDrops.dropCall.certified.owned_big` (`OwnedBigCallRefinesAtPrims`), keeps its class and
  is not classified;
* `MemberArguments.Status.bothOk`, certified on the shaped route of the module at
  `ShapedModuleCallRefines`, states `ParametersShaped entry`; its typed claim
  `Status.bothOk.certified.typed` (`TypedModuleCallRefines`), at the type context that gives its
  parameters the layouts of all the constructors of `Status` with the theorems that they cover the
  tags of `Status`, states `ParametersRepresent entry`, which the report reads under the
  assumption (`typed_assumed`), with no premise on the arguments; `bothOkAtOk`, the typed claim at
  a type context that gives every local the layout of `Status.ok` alone, and `bothOkAtNullary`, at
  the layouts of the two constructors of `Status` without fields, keep the premise;
* `ShapedTableTests.andAt`, a self tail call down a list of flags, certified on the counted shaped
  route at `CountedShapedCallRefines`, states `ParametersShaped entry` and `CountsReady entry`; its
  typed claim `andAt.certified.typed` (`CountedTableTypedCallRefines`), at the type table whose one
  type has the layouts of all the constructors of `List`, states `ParametersOfTypes entry` and
  `CountsReady entry`, and the report reads its claim at reached memories under the assumption,
  with no premise on the arguments; the typed claims of `andAt` at tables or type indices that do
  not give the values of `List Bool` keep both premises, with the theorems of the form certify
  proves for a complete table:
  `andAtNil` at `nilTable`, `andAtEmpty` at the empty table, `andAtOutside` at the type index `1`
  past the end of `andAt.certified.table` (no layout, so no argument), and `andAtExtraChild` at a
  table that also asks the head of a cons cell to be a list (which excludes `[true]`);
  `ShapedTableTests.andAll`, a wrapper of `andAt` certified on the shaped route of the module at
  `ShapedModuleCallRefines`, states `ParametersShaped entry`; its typed claim `andAll.certified.typed`
  (`TableTypedModuleCallRefines`) states `ParametersOfTypes entry`, read under the assumption
  (`typed_assumed`);
* a statement whose head certify does not decode, `Nat.add_comm`, is reported as unclassified (the
  line `  claim: unclassified (...)` and the field `"claim": "unclassified"`), never as a claim
  without premises, and `unclassifiedClaims`, the principal theorems `f.certified.refines`,
  `f.certified.refines_initial_closed` and `f.certified.refines_initial_nested` of this module's
  environment that certify does not decode, is empty.

`reportOf` gives the lines of the plain report under a certified function and its JSON fields of the
claim (`claimLines`, `claimFields`), as certify prints them: those of `bigWordAgain` and
`windowsAgain` state the premise `StaticValues.PlacedAt caller` and the scope
`EndToEnd.dispatcher`; that of `onceLong` has the line `  bridge: adapted (...)` and the field
`"bridge": "adapted"`, and that of `onceScalar` neither; both state the premise
`OnceStatics.Warm caller`. `headerBridgeOf` runs the header route of certify on a function and
gives the comparison that the report states for its verdict (`BridgeComparison.ofVerdict?`).

Each pin of a claim also lists the assumptions of the principal claim and of the claim the report
reads for it (`claimAssumptions`): `ArgumentsRepresent` at the claims read under the assumption,
none at the others, so that a report that drops the assumption fails the pin.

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
and the assumptions of `refines` and of the claim the report reads for it (`claimAssumptions`,
`claimTheorem`). Pass `generated?` to restrict the accompanying claims available for selection. -/
def claimText (refines : Name) (generated? : Option (Array Name) := none) : CoreM String := do
  let env ← getEnv
  let premises := match claimPremises env refines generated? with
    | some premises => toString premises
    | none => "unclassified"
  return s!"{premises} | {claimScope env refines generated?} | initial {claimInitial env refines} | \
    assumptions {claimAssumptions env [refines, claimTheorem env refines generated?]}"

/-- The theorem the report classifies for the claim `refines` (`claimTheorem`) and, beside it, the
claim from the initial memory of the program (`claimReachedInitial?`) with its premises and its
scope, as the report states them. -/
def selectedText (refines : Name) : CoreM String := do
  let env ← getEnv
  let initial := match claimReachedInitial? env refines with
    | some (initial, premises, scope) => s!"{initial}: {premises} | {scope}"
    | none => "none"
  return s!"{claimTheorem env refines} | initial-memory claim {initial}"

/--
info: "#[StaticValues.PlacedAt caller] | EndToEnd.dispatcher | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.bigWordAgain.certified.refines

/--
info: "#[StaticValues.PlacedAt caller] | EndToEnd.dispatcher | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.windowsAgain.certified.refines

/--
info: "#[StaticValues.Placed caller] | EndToEnd.dispatcher | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.smallCountAgain.certified.refines

/--
info: "#[] | EndToEnd.dispatcher at the initial memory | initial true | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``pickPairInitial

/--
info: "#[] | EndToEnd.dispatcher at the initial memory | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``GroundTests.pickPair.certified.refines

-- The claim of a constant is about the initial memory of its program, which holds no object of a caller.
run_meta do
  unless claimMemories (← getEnv) ``GroundTests.farewell.certified.groundRefines == .start do
    throwError "unexpected memories"

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ArrayTie caller and StringCall.StringTie caller if ArrayCall.StringsDefined program and ThunkCall.ThunkTie caller if ArrayCall.ThunksDefined program | initial false | assumptions #[]"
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

/-! The conditions of a step that name its result are domains too, under an existential over the
outputs: `Thunk.get` steps only at a forced thunk, whose payload holds the cached value that is
the result, so the domain names the payload `.thunk (some result) closure`, which an unforced
thunk (`thunkGet_unforced`) fails. A disjunction among the conditions is in parentheses
(`Array.pop` steps on an empty array or one whose last element is a scalar). -/

/--
info: #["Array.pop: arguments = [t, CertiLean.Runtime.Value.heap a] ∧ state.heap a = some o ∧ o.header.references = CertiLean.Runtime.RefCount.singleThreaded 1 ∧ o.payload = CertiLean.Runtime.Payload.array n c elements ∧ (n = 0 ∨ ∃ k, elements[n - 1]? = some (CertiLean.Runtime.Value.tagged k)) (ArrayOp.Step)",
  "Thunk.get: arguments = [t, CertiLean.Runtime.Value.heap a] ∧ state.heap a = some o ∧ ∃ after result,\n  o.payload = CertiLean.Runtime.Payload.thunk (some result) closure ∧\n    result.IsObject ∧ CertiLean.Runtime.Increment result 1 true false state after (ArrayOp.Step)"]
-/
#guard_msgs in
#eval arrayDomains #[``Thunk.get, ``Array.pop]

/-- At an unforced thunk (`.thunk none closure`) `Thunk.get` has no source step: its domain fails
there. -/
theorem thunkGet_unforced {t result : CertiLean.Runtime.Value} {a : CertiLean.Runtime.Address}
    {state after : CertiLean.Runtime.State} {o : CertiLean.Runtime.HeapObject}
    {closure : Option CertiLean.Runtime.Value} (found : state.heap a = some o)
    (unforced : o.payload = .thunk none closure) :
    ¬ CertiLean.Source.Model.ArrayOp.Step .thunkGet [t, .heap a] state after result := by
  rintro ⟨_, _, _, _, arguments, found', payload, -⟩
  cases arguments
  rw [found] at found'
  cases found'
  rw [unforced] at payload
  cases payload

/-! A step whose only condition on its result defines it has no condition under `∃ result`: the
domain of `String.length` is that of its inputs, as certify prints it under its callers. -/

/--
info: #["String.length: arguments = [CertiLean.Runtime.Value.heap a] ∧ state.heap a = some o ∧ o.payload = CertiLean.Runtime.Payload.string size capacity length bytes ∧ CertiLean.Runtime.stringRuntimeBytes text = bytes ∧ text.length < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 (ArrayOp.Step)"]
-/
#guard_msgs in
#eval arrayDomains #[``String.length]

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
info: "#[ParametersShaped entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.shouldFlatten.certified.refines

/--
info: "#[ParametersShaped entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.sizeOr.certified.refines

/--
info: "#[ParametersShaped entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.ofAccuracy.certified.refines

/--
info: "#[ParametersShaped entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.toCode.certified.refines

/--
info: "#[ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ScalarPrefixTests.AccessRight.flags.certified.refines

/--
info: "#[StaticValues.PlacedAt caller] | EndToEnd.dispatcher | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ConstantReadTests.addBigWordSucc.certified.refines

/-! The table of once cells of `Closing.TablesWarm` is the map of its list of cells
(`cells.map fun entry => (entry.1, entry.2.2)`); at the list `[]` it has no cell and is warm in
every memory (`OnceStatics.warm_nil`), so the predicate is its first part, the premise that the
report states for `addBigWordSucc`. -/

example : ∀ (members : List CertiLean.EndToEnd.Closing.Input) input pointers value reserved
    allocation memory,
    (∀ member ∈ members,
      (CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.mk pointers value).PlacedAt
        member.directContext input reserved allocation memory) →
    CertiLean.EndToEnd.Closing.TablesWarm members input pointers [] value reserved allocation
      memory :=
  fun _ input _ value reserved allocation memory placed =>
    ⟨placed, CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.warm_nil input value reserved
      allocation memory⟩

/-! A counted claim over once cells and no ground statics (`twiceBig`) states no
`StaticValues.PlacedAt caller`: its table of statics has no entries, and every memory places it
(`StaticValues.placed_nil`). With ground statics (`tripleBig`) the premise stays. Both report
their claim from the memories reached from an initial world with statics
(`f.certified.refines_reached`, `WarmCountedRefines.staticReached`), with no `CountsReady entry`
there. -/

example : ∀ (context : CertiLean.EmitC.Direct.Context) input value reserved allocation memory,
    (CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.mk [] value).PlacedAt context input
      reserved allocation memory :=
  fun _ input value reserved allocation memory =>
    CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.placed_nil input value reserved
      allocation memory

/--
info: "#[OnceStatics.Warm caller] | EndToEnd.dispatcher, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.OnceCountedTests.twiceBig.certified.refines

/--
info: "#[StaticValues.PlacedAt caller, OnceStatics.Warm caller] | EndToEnd.dispatcher, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.OnceCountedTests.tripleBig.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ContractCountedTests.least.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ContractCountedTests.dropLeft.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ContractCountedTests.clampInt.certified.refines

/--
info: "#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractTail.allLt5.certified.refines

/--
info: "#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.JoinContractTests.bump.certified.refines

/--
info: "#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.JoinContractTests.pickW.certified.refines

/--
info: "CertiLean.Tactic.JoinContractTests.pickW.certified.refines_reached | initial-memory claim CertiLean.Tactic.JoinContractTests.pickW.certified.refines_reached_initial: #[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts, from the initial memory and the empty source heap; in a model that permits every outcome of each number contract"
-/
#guard_msgs in
#eval selectedText ``CertiLean.Tactic.JoinContractTests.pickW.certified.refines

/--
info: "CertiLean.Tactic.JoinContractTests.bump.certified.refines_reached | initial-memory claim none"
-/
#guard_msgs in
#eval selectedText ``CertiLean.Tactic.JoinContractTests.bump.certified.refines

/--
info: "#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.JoinContractTests.satW.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractTail.allLt5.certified.typed

/-- The type table whose one type has the layout of `List.nil` alone, the constructor of tag `0`
without fields. -/
def nilTable : CertiLean.Simulation.Concrete.Heap.TypeTable := [[(⟨0, 0, 0, 0⟩, [])]]

-- The reporter inspects the head constant. Keep these statement patterns
-- expanded when varying the argument types and constructor layouts.
open CertiLeanTest.Certify.ContractTail.allLt5.certified in
local notation "LtClaim(" t ")" =>
    CertiLean.EndToEnd.HeaderContractTypedCallRefines program t (fun _ => some 0)
      function declaration code

open CertiLean.Tactic.ShapedTableTests.andAt.certified in
local notation "AndClaim(" t ", " i ")" =>
    CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedCallRefines
      (input.headerProgram inline_closure) (input.headerRuntime inline_closure)
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      CertiLean.Source.Model.prims t (fun _ => some i) function declaration code

/-- The typed claim of `ContractTail.allLt5` at `nilTable`, with the type `0` for every local: its
premise `ParametersOfTypes nilTable` says that the argument is the empty list, more than its
typing. -/
theorem allLt5AtNil : LtClaim(nilTable) :=
  CertiLean.EndToEnd.HeaderContractShapedCallRefines.typed nilTable (fun _ => some 0)
    (by decide +kernel) CertiLeanTest.Certify.ContractTail.allLt5.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady caller, MpzTied caller] | generated-main data runtime with the assumed big-number contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``allLt5AtNil

/--
info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ShapedTableTests.andAt.certified.refines

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``ShapedTableTests.andAt.certified.typed

/--
info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``ShapedTableTests.andAll.certified.refines

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``ShapedTableTests.andAll.certified.typed

/-- The typed claim of `ShapedTableTests.andAt` at `nilTable`, with the type `0` for every local:
its premise `ParametersOfTypes nilTable` says that the argument is the empty list, more than its
typing. -/
theorem andAtNil : AndClaim(nilTable, 0) :=
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.tableTyped nilTable
    (fun _ => some 0) (by decide +kernel) ShapedTableTests.andAt.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``andAtNil

/-- The empty type table: no layout is a member of the entries of any of its types, so
`ParametersOfTypes` at a type of it holds of no argument. Its namespace has no theorem
`table_constructors_<i>`, as for a table with no type. -/
def EmptyTable.table : CertiLean.Simulation.Concrete.Heap.TypeTable := []

/-- The typed claim of `ContractTail.allLt5` at the empty table, with the type `0` for every
local: the cover check holds over the zero entries of the type, and the premise
`ParametersOfTypes EmptyTable.table` holds of no argument. -/
theorem allLt5AtEmpty : LtClaim(EmptyTable.table) :=
  CertiLean.EndToEnd.HeaderContractShapedCallRefines.typed EmptyTable.table (fun _ => some 0)
    (by decide +kernel) CertiLeanTest.Certify.ContractTail.allLt5.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady caller, MpzTied caller] | generated-main data runtime with the assumed big-number contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``allLt5AtEmpty

/-- The typed claim of `ShapedTableTests.andAt` at the empty table. -/
theorem andAtEmpty : AndClaim(EmptyTable.table, 0) :=
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.tableTyped EmptyTable.table
    (fun _ => some 0) (by decide +kernel) ShapedTableTests.andAt.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``andAtEmpty

/-- The typed claim of `ShapedTableTests.andAt` at its own table `andAt.certified.table`, with the
theorem `andAt.certified.table_constructors_1`, but with the type index `1`, past the end of the
table, for every local: the type `1` has no layout, so its premise holds of no argument. -/
theorem andAtOutside : AndClaim(ShapedTableTests.andAt.certified.table, 1) :=
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.tableTyped
    ShapedTableTests.andAt.certified.table (fun _ => some 1) (by decide +kernel)
    ShapedTableTests.andAt.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``andAtOutside

/-- A table whose one type has the layouts of both constructors of `List`, with an extra child
requirement: the object field `0` of a cons cell (its head) must be a value of the type `0` again,
a list. A `Bool` head `true` is the tagged payload `1`, which no layout of the type without fields
has, so the list `[true]` is not a value of the type. -/
def ExtraChild.table : CertiLean.Simulation.Concrete.Heap.TypeTable :=
  [[(⟨0, 0, 0, 0⟩, []), (⟨1, 2, 0, 0⟩, [(0, 0), (1, 0)])]]

/-- The layouts of `ExtraChild.table` are those of the two constructors of `List`, and they cover
the tags of `List`: the statement certify proves for each type of a table it builds. It says
nothing of the child requirements. -/
theorem ExtraChild.table_constructors_1 :
    open CertiLean.Simulation.Concrete.Heap in
    List.map Prod.fst (TypeTable.entries ExtraChild.table 0) = [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩] ∧
      ∀ {α : Type} (x : List α), x.ctorIdx ∈
        ([⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩] : List ConstructorLayout).map ConstructorLayout.tag := by
  refine ⟨rfl, ?_⟩
  intros
  rename_i value
  cases value <;> exact List.mem_of_elem_eq_true rfl

/-- The typed claim of `ShapedTableTests.andAt` at `ExtraChild.table`, with the type `0` for every
local: its premise excludes the argument `[true]`. -/
theorem andAtExtraChild : AndClaim(ExtraChild.table, 0) :=
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.tableTyped ExtraChild.table
    (fun _ => some 0) (by decide +kernel) ShapedTableTests.andAt.certified.refines

/--
info: "#[ParametersOfTypes entry, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``andAtExtraChild

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.IntArith.addOf.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts and the Int arithmetic contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.IntArith.width.certified.refines

/--
info: "#[] | EndToEnd.natCallRuntime with the assumed big-number contracts and the contracts of the exported Nat runtime functions, under the MPZ tie at every ghost of the route; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.NatArith.shlOf.certified.refines

/--
info: "#[] | EndToEnd.natCallRuntime with the assumed big-number contracts and the contracts of the exported Nat runtime functions, under the MPZ tie at every ghost of the route; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.NatArith.powOf.certified.refines

/--
info: "#[PayloadTie ByteArrayHeld caller (every byte array is at its block)] | EndToEnd.byteArrayCallRuntime with the assumed big-number contracts and the contracts of lean_byte_array_size, lean_sarray_size, lean_byte_array_fget, lean_byte_array_uget, lean_string_validate_utf8, lean_sarray_dec_eq and lean_byte_array_dec_lt, under the MPZ tie at every ghost of the route and the byte array tie | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ByteArrayRoute.byteAt.certified.refines

/--
info: "#[OnceStatics.Warm caller] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``OnceRead.onceKeysThenMul.certified.refines

/--
info: (#["  premise: ParametersShaped entry", "  premise: ScalarHeapReady caller"],
  "{\"level1Scope\":\"runtime CertiLean.EndToEnd.Closing.Input.headerRuntime\",\"premises\":[\"ParametersShaped entry\",\"ScalarHeapReady caller\"]}")
-/
#guard_msgs in
#eval reportOf ``CertiLeanTest.Certify.ScalarReads.shouldFlatten.certified.refines

/--
info: (#[],
  "{\"level1Scope\":\"EndToEnd.dispatcher with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract\"}")
-/
#guard_msgs in
#eval reportOf ``ContractCountedTests.least.certified.refines

/-! The claim of the covered read route states its typing hypothesis, `ImageUnshared entry` and
the parts of `Closing.TablesWarm`. -/

/--
info: "#[∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1, ImageUnshared entry, StaticValues.PlacedAt caller, OnceStatics.Warm caller] | the inline-closure header from callers whose arguments a heap image places after the uncounted objects of a caller state (new constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no image object shared between them or with the fields of the heap image, one thread | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredGroundRead.nameIf.certified.refines

/--
info: (#["  premise: ∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1", "  premise: ImageUnshared entry",
    "  premise: StaticValues.PlacedAt caller", "  premise: OnceStatics.Warm caller"],
  "{\"level1Scope\":\"the inline-closure header from callers whose arguments a heap image places after the uncounted objects of a caller state (new constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no image object shared between them or with the fields of the heap image, one thread\",\"premises\":[\"∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1\",\"ImageUnshared entry\",\"StaticValues.PlacedAt caller\",\"OnceStatics.Warm caller\"]}")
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

/-- The principal theorems `f.certified.refines`, `f.certified.refines_initial_closed`,
`f.certified.refines_initial_nested`, `f.certified.refines_static_closed` and
`f.certified.refines_initial_cells` of the environment, and
the typed claims `f.certified.typed` of
the shaped route (the principal theorems of their functions), whose claim certify does not
classify (`claimForm?`), sorted. -/
def unclassifiedClaims : CoreM (Array Name) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name info =>
    match name with
    | .str (.str _ "certified") "refines" | .str (.str _ "certified") "refines_initial_closed"
    | .str (.str _ "certified") "refines_initial_nested" | .str (.str _ "certified") "typed"
    | .str (.str _ "certified") "refines_static_closed"
    | .str (.str _ "certified") "refines_initial_cells" =>
        if (claimForm? env info.type).isSome then names else names.push name
    | _ => names
  return names.qsort Name.lt

/-! The claim `ReadCallRefines true` of the owned reads of the covered read route (`greetIf`)
states its typing hypothesis, the persistence of the statics, the source invariants at the entry
state and the parts of `Closing.TablesWarm`; the report reads its `refines_reached`
(`ReadCallReached true`, from the memories reached from an initial world with statics), which
states no `CountsReady entry`. -/

/--
info: "#[∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1, Persistent statics entry, Invariant.Entry entry, ChildrenPresent entry, CascadeHeap entry, ArgumentsAllocated entry, ParametersTyped entry, StaticValues.PlacedAt caller, OnceStatics.Warm caller] | the inline-closure header from every caller source state where the owned arguments and a frame have the ownership invariant Entry, one thread, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredGroundRead.greetIf.certified.refines

/--
info: (#["  premise: ∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1", "  premise: Persistent statics entry",
    "  premise: Invariant.Entry entry", "  premise: ChildrenPresent entry", "  premise: CascadeHeap entry",
    "  premise: ArgumentsAllocated entry", "  premise: ParametersTyped entry",
    "  premise: StaticValues.PlacedAt caller", "  premise: OnceStatics.Warm caller"],
  "{\"level1Scope\":\"the inline-closure header from every caller source state where the owned arguments and a frame have the ownership invariant Entry, one thread, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry\",\"premises\":[\"∀ entry ∈ cells _, GeneratedValueType (value entry.1) entry.2.1\",\"Persistent statics entry\",\"Invariant.Entry entry\",\"ChildrenPresent entry\",\"CascadeHeap entry\",\"ArgumentsAllocated entry\",\"ParametersTyped entry\",\"StaticValues.PlacedAt caller\",\"OnceStatics.Warm caller\"]}")
-/
#guard_msgs in
#eval reportOf ``CertiLeanTest.Heap.CoveredGroundRead.greetIf.certified.refines

/-! The claim of the covered join route at a scalar field read before the reset block states the
premises of the covered join claim: its conclusion relates the scalar fields of the source heap to
the placed memory (`ScalarHeapReady`). -/

/--
info: (#["  premise: ImageUnshared entry", "  premise: TaggedBelow32 entry", "  premise: ObjectShape.Holds layoutsOf entry"],
  "{\"level1Scope\":\"the inline-closure header from callers whose arguments a heap image places (constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread\",\"premises\":[\"ImageUnshared entry\",\"TaggedBelow32 entry\",\"ObjectShape.Holds layoutsOf entry\"]}")
-/
#guard_msgs (whitespace := lax) in
#eval reportOf ``CertiLeanTest.Heap.CoveredResetScalar.setText.certified.refines

/-! The owned-big claim from a positive room states the room as the premise `CountsReady 1` of the
caller world, beside the premises at its entry; the owned-big claim at the room `0` is not
classified. -/

/--
info: "#[OwnedLocalsReady entry, DropsBig entry, CountsReady 1 caller, MpzTied caller] | EndToEnd.dispatcher with the assumed big-number contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.OwnedBigDrops.keepOrCons.certified.owned_big

/--
info: "unclassified | unclassified statement CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigCallRefinesAtPrims | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.OwnedBigDrops.dropCall.certified.owned_big

/-! The typed claim of the shaped route states `ParametersRepresent` at every type context; at the
one that certify builds (whose layouts are those of all the constructors of the parameter types)
the report reads it under the assumption, at the others it keeps the premise; the shaped claim
keeps the parameter shapes. -/

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.typed

/--
info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.refines

/-- The type context that gives every local the layout of `Status.ok` alone, the constructor of
tag `0` without fields. -/
def okTypes : CertiLean.Simulation.Concrete.Heap.TypeContext := fun _ => some [⟨0, 0, 0, 0⟩]

open CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified in
local notation "BothClaim(" ctx ")" =>
    CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines
      (input.headerProgram inline_closure) (input.headerRuntime inline_closure)
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      CertiLean.Source.Model.prims ctx
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [callee.CertiLeanTest.Certify.MemberArguments.Status.isOk.input])
      function declaration code

/-- The typed claim of `Status.bothOk` at `okTypes`: its premise `ParametersRepresent okTypes`
says that both arguments are `Status.ok`, more than their typing. -/
theorem bothOkAtOk : BothClaim(okTypes) :=
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines.typed okTypes (by decide +kernel)
    CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.refines

/--
info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``bothOkAtOk

/-- The type context that gives every local the layouts of `Status.ok` and `Status.missing`, the
constructors of `Status` without fields. -/
def nullaryTypes : CertiLean.Simulation.Concrete.Heap.TypeContext :=
  fun _ => some [⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩]

/-- The typed claim of `Status.bothOk` at `nullaryTypes`: its premise
`ParametersRepresent nullaryTypes` says that neither argument is `Status.other`. -/
theorem bothOkAtNullary : BothClaim(nullaryTypes) :=
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines.typed nullaryTypes
    (by decide +kernel) CertiLeanTest.Certify.MemberArguments.Status.bothOk.certified.refines

/--
info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``bothOkAtNullary

/- A universally quantified precondition can be instantiated with `True`.
Keep a fixed predicate, or a predicate that also occurs in the program, out of this rule. -/
open Lean.Meta in
run_meta do
  let name := ``CertiLean.CompCert.V318.Concrete.Runtime.ModuleCallUnder
  let env ← getEnv
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let claim (args : Array Expr) := mkAppN (mkConst name) args
    let some form := claimForm? env (← mkForallFVars xs (claim xs))
      | throwError "the unrestricted call was not recognized"
    unless form.premises.isEmpty do throwError "unexpected argument condition"
    let pre := xs.back!
    let ty ← inferType pre
    let fixed ← forallTelescope ty fun args _ => mkLambdaFVars args (mkConst ``False)
    if (claimForm? env (← mkForallFVars xs.pop (claim (xs.pop.push fixed)))).isSome then
      throwError "a fixed precondition was discarded"
    let program := mkApp (mkLambda `p .default ty xs[0]!) pre
    if (claimForm? env (← mkForallFVars xs (claim (xs.set! 0 program)))).isSome then
      throwError "the program depends on the precondition"

/-! The premises that the report leaves out at an empty context or table (`ParametersShaped
entry`, `ParametersClaimed entry`, `StaticValues.PlacedAt caller`, `OnceStatics.Warm caller`) and at
the flag `counted := false` (`CountsReady caller`) are read at a fixed argument of the head of the
claim. At each such head and argument, `contextPremises` reports the claim with an opaque argument
at every place, where each of these premises is listed, and the claim with the empty context, table
or flag at the argument, where only its premise is left out. The report checks that the binder of
the head there is a context, table or flag (`binderTypeIs`), so an argument added before it lists
the premise in both. -/

/-- The premises of the claim at the head `head` with an opaque constant at each argument, and
then with `empty` at the argument `index`. -/
def contextPremises (head : Name) (index : Nat) (empty : Expr) : CoreM String := do
  let env ← getEnv
  let some info := env.find? head | return s!"{head}: none"
  let rec arity : Expr → Nat
    | .forallE _ _ body _ => arity body + 1
    | _ => 0
  let arguments := Array.replicate (arity info.type) (mkConst `opaque)
  let premises (arguments : Array Expr) :=
    ((claimForm? env (mkAppN (mkConst head) arguments)).map (·.premises)).getD #[]
  return s!"{head.getString!} {index}: {premises arguments} / \
    {premises (arguments.set! index empty)}"

/-- The empty shape context `fun _ => none`. -/
def noShape : Expr :=
  .lam `x (mkConst ``FVarId) (mkApp (mkConst ``Option.none [0]) (mkConst `shape)) .default

/-- The empty claim context `fun _ => []`. -/
def noClaim : Expr :=
  .lam `x (mkConst ``FVarId) (mkApp (mkConst ``List.nil [0]) (mkConst `claim)) .default

/-- The table of statics with no entry. -/
def noStatics : Expr :=
  mkApp2 (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.mk) (mkApp (mkConst ``List.nil [0]) (mkConst `entry))
    (mkConst `value)

/-- The table of once cells with no cell. -/
def noCells : Expr :=
  mkApp2 (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.mk) (mkApp (mkConst ``List.nil [0]) (mkConst `entry))
    (mkConst `value)

/--
info: FieldShapedCallRefines 4: #[ParametersShaped entry, ParametersClaimed entry] / #[ParametersClaimed entry]
FieldShapedCallRefines 5: #[ParametersShaped entry, ParametersClaimed entry] / #[ParametersShaped entry]
CountedShapedCallRefines 4: #[ParametersShaped entry, CountsReady entry] / #[CountsReady entry]
CountedShapedModuleCallRefines 4: #[ParametersShaped entry, CountsReady entry] / #[CountsReady entry]
CountedScalarShapedCallRefines 4: #[ParametersShaped entry, CountsReady entry, ScalarHeapReady caller] / #[CountsReady entry, ScalarHeapReady caller]
CountedScalarShapedModuleCallRefines 4: #[ParametersShaped entry, CountsReady entry, ScalarHeapReady caller] / #[CountsReady entry, ScalarHeapReady caller]
ScalarShapedCallRefines 4: #[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller] / #[ParametersClaimed entry, ScalarHeapReady caller]
ScalarShapedCallRefines 5: #[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller] / #[ParametersShaped entry, ScalarHeapReady caller]
ScalarShapedCallRefinesWith 4: #[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller, CountsReady caller] / #[ParametersClaimed entry, ScalarHeapReady caller, CountsReady caller]
ScalarShapedCallRefinesWith 5: #[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller, CountsReady caller] / #[ParametersShaped entry, ScalarHeapReady caller, CountsReady caller]
ScalarShapedCallRefinesWith 6: #[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller, CountsReady caller] / #[ParametersShaped entry, ParametersClaimed entry, ScalarHeapReady caller]
FieldTypedCallRefines 5: #[ParametersRepresent entry, ParametersClaimed entry] / #[ParametersRepresent entry]
ScalarTypedCallRefinesWith 5: #[ParametersRepresent entry, ParametersClaimed entry, ScalarHeapReady caller, CountsReady caller] / #[ParametersRepresent entry, ScalarHeapReady caller, CountsReady caller]
ScalarTypedCallRefinesWith 6: #[ParametersRepresent entry, ParametersClaimed entry, ScalarHeapReady caller, CountsReady caller] / #[ParametersRepresent entry, ParametersClaimed entry, ScalarHeapReady caller]
HeaderContractShapedCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller] / #[CountsReady caller, MpzTied caller]
HeaderContractScalarShapedCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller, ScalarHeapReady caller] / #[CountsReady caller, MpzTied caller, ScalarHeapReady caller]
HeaderNatArithShapedCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller] / #[CountsReady caller, MpzTied caller]
HeaderNatArithScalarShapedCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller, ScalarHeapReady caller] / #[CountsReady caller, MpzTied caller, ScalarHeapReady caller]
HeaderContractShapedModuleCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller] / #[CountsReady caller, MpzTied caller]
HeaderNatArithShapedModuleCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller] / #[CountsReady caller, MpzTied caller]
HeaderContractWarmShapedCallRefines 2: #[ParametersShaped entry, CountsReady caller, MpzTied caller, StaticValues.PlacedAt caller, OnceStatics.Warm caller] / #[CountsReady caller, MpzTied caller, StaticValues.PlacedAt caller, OnceStatics.Warm caller]
HeaderContractOnceShapedModuleCallRefines 2: #[ParametersShaped entry, CountsReady caller, MpzTied caller, OnceStatics.Warm caller] / #[CountsReady caller, MpzTied caller, OnceStatics.Warm caller]
HeaderContractOnceShapedModuleCallRefines 1: #[ParametersShaped entry, CountsReady caller, MpzTied caller, OnceStatics.Warm caller] / #[ParametersShaped entry, CountsReady caller, MpzTied caller]
StaticsCountedRefines 5: #[StaticValues.PlacedAt caller, OnceStatics.Warm caller, CountedArgumentsReady entry, Persistent statics entry, CountsReady entry] / #[OnceStatics.Warm caller, CountedArgumentsReady entry, Persistent statics entry, CountsReady entry]
StaticsCountedRefines 6: #[StaticValues.PlacedAt caller, OnceStatics.Warm caller, CountedArgumentsReady entry, Persistent statics entry, CountsReady entry] / #[StaticValues.PlacedAt caller, CountedArgumentsReady entry, Persistent statics entry, CountsReady entry]
TaggedStaticsCountedRefines 5: #[StaticValues.PlacedAt caller, OnceStatics.Warm caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry, CountsReady entry] / #[OnceStatics.Warm caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry, CountsReady entry]
TaggedStaticsCountedRefines 6: #[StaticValues.PlacedAt caller, OnceStatics.Warm caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry, CountsReady entry] / #[StaticValues.PlacedAt caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry, CountsReady entry]
-/
#guard_msgs in
#eval show CoreM Unit from do
  for (head, index, empty) in [
      (``CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines, 4, noShape), (``CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines, 5, noClaim),
      (``CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines, 4, noShape),
      (``CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines, 4, noShape),
      (``CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedCallRefines, 4, noShape),
      (``CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedModuleCallRefines, 4, noShape),
      (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines, 4, noShape), (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines, 5, noClaim),
      (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith, 4, noShape),
      (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith, 5, noClaim),
      (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith, 6, mkConst ``Bool.false),
      (``CertiLean.CompCert.V318.Concrete.Runtime.FieldTypedCallRefines, 5, noClaim),
      (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarTypedCallRefinesWith, 5, noClaim),
      (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarTypedCallRefinesWith, 6, mkConst ``Bool.false),
      (``CertiLean.EndToEnd.HeaderContractShapedCallRefines, 1, noShape),
      (``CertiLean.EndToEnd.HeaderContractScalarShapedCallRefines, 1, noShape),
      (``CertiLean.EndToEnd.HeaderNatArithShapedCallRefines, 1, noShape),
      (``CertiLean.EndToEnd.HeaderNatArithScalarShapedCallRefines, 1, noShape),
      (``CertiLean.EndToEnd.HeaderContractShapedModuleCallRefines, 1, noShape),
      (``CertiLean.EndToEnd.HeaderNatArithShapedModuleCallRefines, 1, noShape),
      (``CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines, 2, noShape),
      (``CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines, 2, noShape),
      (``CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines, 1, noCells),
      (``CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines, 5, noStatics), (``CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines, 6, noCells),
      (``CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines, 5, noStatics),
      (``CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines, 6, noCells)] do
    IO.println (← contextPremises head index empty)

/-- The premises of the claim at `Closing.WarmModuleCallRefinesAt` under `Closing.TablesWarm` with
an opaque constant at every argument except the list of once cells `cells`. At `cells = []` the
table of once cells of the predicate is the map of `[]`, with no cell, so the report leaves out
`OnceStatics.Warm caller` (`OnceStatics.warm_nil`). -/
def tablesWarmPremises (cells : Expr) : CoreM (Array String) := do
  let hole := mkConst `opaque
  let warm := mkAppN (mkConst ``CertiLean.EndToEnd.Closing.TablesWarm)
    #[hole, hole, hole, cells, hole]
  let claim := mkAppN (mkConst ``CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt)
    (#[warm] ++ Array.replicate 8 hole)
  return ((claimForm? (← getEnv) claim).map (·.premises)).getD #[]

/-- info: (#["StaticValues.PlacedAt caller", "OnceStatics.Warm caller"], #["StaticValues.PlacedAt caller"]) -/
#guard_msgs in
#eval show CoreM _ from do
  return (← tablesWarmPremises (mkConst `opaque),
    ← tablesWarmPremises (mkApp (mkConst ``List.nil [0]) (mkConst `entry)))

/-! Every claim of the test modules that this module imports, and of the library, is
classified. -/

/-- info: #[] -/
#guard_msgs in
#eval unclassifiedClaims

open Lean.Elab.Command in
set_option maxHeartbeats 800000 in
#guard_msgs (drop info, drop warning, all) in
run_cmd withoutModifyingEnv do
  elabCommand (← `(certilean Fin.succ))
  elabCommand (← `(certilean Std.DHashMap.Raw.Internal.numBuckets))
  let env ← getEnv
  let natClaim := `Fin.succ.certified.refines
  let arrayClaim := `Std.DHashMap.Raw.Internal.numBuckets.certified.refines
  unless claimPremises env natClaim == some #[] && claimScope env natClaim ==
      natArithScope ++ ", at the MPZ ghost tied to the entry world and heap" ++
        "; in a model that permits every outcome of each number contract" do
    throwError "incorrect Nat arithmetic module claim"
  unless claimArray env arrayClaim &&
      claimReport env arrayClaim == (some gatedArrayPremises, headerGatedArrayScope) do
    throwError "incorrect array module caller ties, domains or header runtime"
  -- The claim under the stated assumption is beside that one, and is the one that is reported.
  let assumedClaim := arrayClaim.appendAfter "_assumed"
  unless claimTheorem env arrayClaim == assumedClaim && claimPremises env arrayClaim == some #[] &&
      claimScope env arrayClaim == "generated-main data runtime" ++ argumentsArrayScope &&
      claimAssumptions env [assumedClaim] == #[``CertiLean.EndToEnd.ArgumentObjectsRepresented] do
    throwError "incorrect array module claim under the assumption"

end CertiLeanTest.Certify.ClaimReport
