/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.ClaimReport
import CertiLeanTest.Body.Shaped
import CertiLeanTest.Certify.ArrayGroundValues
import CertiLeanTest.Certify.ArrayModule
import CertiLeanTest.Certify.CasesReads
import CertiLeanTest.Certify.ClosureParameter
import CertiLeanTest.Certify.ContractAlone
import CertiLeanTest.Certify.ContractCallee
import CertiLeanTest.Certify.ContractModule
import CertiLeanTest.Certify.ContractTablesInitial
import CertiLeanTest.Certify.CountedCaller
import CertiLeanTest.Certify.CountedCalls
import CertiLeanTest.Certify.CountedInitial
import CertiLeanTest.Certify.CountedPapScalar
import CertiLeanTest.Certify.CountedProjection
import CertiLeanTest.Certify.CountedRead
import CertiLeanTest.Certify.DropsScalar
import CertiLeanTest.Certify.FieldCases
import CertiLeanTest.Certify.FieldsModule
import CertiLeanTest.Certify.GroundNested
import CertiLeanTest.Certify.HeaderRoute
import CertiLeanTest.Certify.LineModule
import CertiLeanTest.Certify.ModuleWrapper
import CertiLeanTest.Certify.NatArith
import CertiLeanTest.Certify.ObjectCases
import CertiLeanTest.Certify.ObjectCasesCounted
import CertiLeanTest.Certify.OnceInitCalls
import CertiLeanTest.Certify.StringCall
import CertiLeanTest.Certify.WarmModuleInitial
import CertiLeanTest.Certify.Total
import CertiLeanTest.Decide.ContractGhost
import CertiLeanTest.Decide.ContractOnce
import CertiLeanTest.Decide.InstructionRows
import CertiLeanTest.EndToEnd.NamedForms
import CertiLeanTest.Header.ApplyCallees
import CertiLeanTest.Header.ContractHeader
import CertiLeanTest.Header.IntOfNat
import CertiLeanTest.Heap.CoveredCases
import CertiLeanTest.Heap.CoveredJoinsCheck
import CertiLeanTest.Heap.CoveredMembers
import CertiLeanTest.Heap.CoveredResetScalar
import CertiLeanTest.Heap.DecReport
import CertiLeanTest.Heap.OwnedCall.Certify
import CertiLeanTest.Heap.RunModule

/-!
# Every generated claim is classified

certify reads the premises and the runtime scope of the claim of a certified function off the head
of the statement of its principal theorem `f.certified.refines` (`CertiLeanCertify.claimForm?`),
or of the typed claim `f.certified.typed` when the shaped route states one, and reports a statement
whose head it does not decode as unclassified. This module imports, beside the modules of
`Certify.ClaimReport`, the tests of the routes that module does not reach: the single
declarations of the contract module route, the header `Nat` arithmetic and the header contracts, the
closure claims, the statics and argument counted claims, the covered route, the field-shaped and
counted-shaped claims, the once contract claims, the closed initial claims of the once route
(`Certify.OnceInitCalls`), the counted module claims, the array module claims,
the object-tag claims and the claims of the contract route at the reads of the `Array` table
(`Certify.StringCall`), the claims of the array route at ground and scalar statics
(`Certify.CountedRead`) and at string and constructor statics (`Certify.ArrayGroundValues`), and
further tests of
the shaped, total, header, line-module, instruction-row and ghost-contract routes. `claimHeads`
lists the heads of their principal theorems, and `unclassifiedClaims` over all of them is empty:
certify states the premises of each claim. `ownedBigWithoutRoom` over the side claims
`f.certified.owned_big` of the same modules is empty: an owned-big claim that certify classifies
(`OwnedBigCallRefinesFromAtPrims` from a positive room) states the premise `CountsReady` of the
caller world, a claim at level (1) under that premise; the one at the room `0` is not classified.
The claims of the covered route (`OwnedCall.Certify.fieldOfOwned`, `DecReport.dropClosure`), stated
under an existential (`Exists`), state `ImageUnshared entry` and the scope of the inline-closure
header (`coveredScope`); that of `CoveredCases.tailOf`, a body that begins with object `cases`
(`CoveredCasesEntryRefines`), states `TaggedBelow32 entry` too; that of
`CoveredJoinsCheck.listTail`, a body whose object `cases` arm declares a reset block
(`CoveredJoinsEntryRefines`), states `ObjectShape.Holds layoutsOf entry` beside these two; that of
`CoveredResetScalar.setText`, a body that reads a scalar field before its reset block
(`CoveredScalarJoinsEntryRefines`), states `ScalarHeapReady entry` beside these three, a claim at
level (1) under that premise, at the scope that names its claimed local without a cell
(`noCellScope`). The claim of `RunModule.sumSwap`,
a body that begins with object `cases` taken by the object-cases run check
(`TaggedArgumentsCountedRefines`), states `ConstructorsTagged entry` and
`ObjectTagDiscriminant arguments` beside the premises of `ArgumentsCountedRefines`; that of
`CasesReads.bigOr`, a body of object `cases` whose arms read once cells, taken by the same check
beside them (`TaggedStaticsCountedRefines`), states them beside the premises of
`StaticsCountedRefines`. The claim of
`ContractModuleTests.sumTo`, a module with checked drops and the `Nat` arithmetic
(`Closing.Input.CountedDropsNatArithModuleCallRefines`), states
`countedBigArguments caller arguments` (big numbers at the parameters that the body drops or
passes to a call of the module) beside `CountsReady entry`; so does that of
`CountedCallerTests.pairGapZero`, the same at the inline-closure header
(`HeaderCountedDropsNatArithModuleCallRefines`), under `headerNatArithScope`; so does that of
`NatArith.allOnesOf`, a module with checked drops that calls `Nat.pow` of the table of the exported
`Nat` runtime functions (`Closing.Input.CountedDropsNatCallModuleCallRefines`), under
`natArithCallScope`; so does that of `ContractAloneTests.ofNatSub`, a single declaration with
checked drops that calls `Int.ofNat` and `Int.sub`
(`Closing.Input.CountedDropsIntArithModuleCallRefines`), under `intArithScope`; and so does that of
`CountedCallerTests.pickIfLe`, a module with checked drops at that header without the `Nat`
arithmetic (`HeaderCountedDropsModuleCallRefines`), at the generated-main data runtime. The claim of
`FieldsModuleTests.secondZeroLeast`, a module whose body passes a projected field of its borrowed
parameter to a call of the module (`HeaderDeepSetsModuleCallRefines`), states
`DeepParams caller arguments` (big numbers at the parameters of depth 0 in its lists, constructor
objects whose heap fields have the depth one less at the other depths) beside `CountsReady entry`,
at the same runtime; so does
that of `FieldsModuleTests.firstSuccZero`, the same with the `Nat` arithmetic
(`HeaderDeepSetsNatArithModuleCallRefines`), under `headerNatArithScope`. The claim of
`CountedRead.schemePort`, a body of the array route that compares its argument with the strings of
two ground statics, from the initial memory of the program and the initial source state
(`ArrayGroundStringInitialRuns`), has no premise about the caller world (a call refinement from
the world of the initial memory, not the startup of the program), with the scope of the array
route followed by
`, from the initial memory and the initial source state`; so has that of
`ArrayGroundValues.versionOf?`, a body of the array route whose statics are strings and constructor
objects (`ArrayGroundValueInitialRuns`). The claim of `ContractTablesInitial.versionOf?`, a body of
the contract module route whose statics are constructor objects, with no once cell, from the
initial memory and the initial source state (`ContractTablesValueInitialRuns`), has no premise,
with the scope of the contract route followed by
`, from the initial memory and the initial source state`. The claim of
`WarmModuleInitial.callsPairWord`, a call of a function of the module whose body reads a string
static, on the warm module route with no once cell, from the initial memory and the initial source
state (`Closing.WarmModuleValueInitialRuns`), has no premise either, with the scope of the warm
module route (`EndToEnd.dispatcher`) followed by the same words. The claim of
`GroundNested.pickOptions`, a body of the ground route whose statics are constructor objects with
the addresses of other statics as fields, from the initial memory
(`GroundValueConstructorInitialRuns`), has no premise, at `EndToEnd.dispatcher at the initial
memory`. The claim of `GroundNested.readOptions`, a body that returns a ground declaration whose
body reads a closed term, is the ground claim at the initial memory from every caller world that
places the statics (`GroundInitialRefines`), with no premise either. The claim of
`CountedPapScalar.ordFlag`, a body of the counted route whose parameters are scalars, is the counted
claim from the initial memory and the empty source heap (`ScalarEntry`), with no premise, at the
scope `EndToEnd.dispatcher, from the initial memory and the empty source heap`; its claim from every
caller whose memory has the counts, `ordFlag.certified.counted`, states `CountsReady entry`. The
second theorems `refines_initial` of `CountedTests.runExcept` and `callThenInc`, bodies of the
counted route with an object parameter, state the premise `empty source heap at the entry` at the
same scope. The claims of `DropsScalarTests.ordinalOf` and `instBEqSide.beq`, bodies of the
contract route with drops whose parameters are scalars, are the claims of that route from the
initial memory and the empty source heap, with no premise, at the scope of the route followed by
the same words; their claims from every caller, `counted`, keep their premises. The claim of
`ObjectCasesCounted.tailWords`, a body of the counted shaped route, states `ParametersShaped entry`
and `CountsReady entry` (`CountedShapedCallRefines`); its typed claim `tailWords.certified.typed`
(`CountedTypedCallRefines`), at the layouts of every constructor of the parameter's type, states
`CountsReady entry` alone, and so does that of `ObjectCasesCounted.sidesWith`, over the module of
its callee (`CountedTypedModuleCallRefines`). The claim of `FieldCases.firstEmpty`, a `cases` on a
field of a parameter (`FieldShapedCallRefines`), states `ParametersShaped entry` and
`ParametersClaimed entry`; its typed claim (`FieldTypedCallRefines`) states `ParametersClaimed
entry` alone; so does the typed claim of `ScalarReads.shouldFlatten`, a body with scalar field
reads (`ScalarTypedCallRefinesWith`), beside `ScalarHeapReady caller`.
-/

namespace CertiLeanTest.Certify.ClaimCoverage

open CertiLeanTest.Certify.ClaimReport

open Lean in
/-- The heads of the statements of the principal theorems `f.certified.refines` and
`f.certified.refines_initial_closed` of the environment and of the typed claims `f.certified.typed` of
the shaped route, after their leading quantifiers (`Exists` for the covered route), without
repetition, sorted. -/
def claimHeads : CoreM (Array Name) := do
  let env ← getEnv
  let heads := env.constants.fold (init := (∅ : NameSet)) fun heads name info =>
    match name with
    | .str (.str _ "certified") "refines" | .str (.str _ "certified") "refines_initial_closed"
    | .str (.str _ "certified") "typed" =>
        match info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? with
        | some head => heads.insert head
        | none => heads
    | _ => heads
  return heads.toArray.qsort Name.lt

/--
info: #[`Exists, `CertiLean.EndToEnd.ArrayCallRefines, `CertiLean.EndToEnd.ArrayContractCallRefines,
  `CertiLean.EndToEnd.ArrayGroundStringInitialRuns, `CertiLean.EndToEnd.ArrayGroundValueInitialRuns,
  `CertiLean.EndToEnd.ArrayModuleCallRefines, `CertiLean.EndToEnd.ArrayStaticCallRefines,
  `CertiLean.EndToEnd.CallRefines, `CertiLean.EndToEnd.ContractCallRefines,
  `CertiLean.EndToEnd.ContractModuleCallRefines, `CertiLean.EndToEnd.ContractOnceCallRefines,
  `CertiLean.EndToEnd.ContractOnceModuleCallRefines, `CertiLean.EndToEnd.ContractTablesValueInitialRuns,
  `CertiLean.EndToEnd.CountedArrayCallRefines, `CertiLean.EndToEnd.CountedArrayModuleCallRefines,
  `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines, `CertiLean.EndToEnd.CountedContractCallRefines,
  `CertiLean.EndToEnd.CountedDropsModuleCallRefines, `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsTablesModuleCallRefines, `CertiLean.EndToEnd.CountedIntArithCallRefines,
  `CertiLean.EndToEnd.CountedNatAbsCallRefines, `CertiLean.EndToEnd.CountedNatArithCallRefines,
  `CertiLean.EndToEnd.CountedNatArithModuleCallRefines, `CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines,
  `CertiLean.EndToEnd.CoveredContractCallRefines, `CertiLean.EndToEnd.EntryCountedRefines,
  `CertiLean.EndToEnd.GroundCallRefines, `CertiLean.EndToEnd.GroundConstructorInitialRuns,
  `CertiLean.EndToEnd.GroundInitialRefines, `CertiLean.EndToEnd.GroundStringInitialRefines,
  `CertiLean.EndToEnd.GroundStringInitialRuns, `CertiLean.EndToEnd.GroundValueConstructorInitialRuns,
  `CertiLean.EndToEnd.HeaderArrayContractCallRefines, `CertiLean.EndToEnd.HeaderContractCallRefines,
  `CertiLean.EndToEnd.HeaderContractModuleCallRefines, `CertiLean.EndToEnd.HeaderContractShapedCallRefines,
  `CertiLean.EndToEnd.HeaderContractTypedCallRefines, `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedContractModuleCallRefines, `CertiLean.EndToEnd.HeaderCountedDropsModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedNatArithModuleCallRefines, `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines,
  `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines, `CertiLean.EndToEnd.HeaderIntArithCallRefines,
  `CertiLean.EndToEnd.HeaderNatArithCallRefines, `CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines,
  `CertiLean.EndToEnd.IntArithCallRefines, `CertiLean.EndToEnd.IntArithOnceCallRefines,
  `CertiLean.EndToEnd.IntArithOnceModuleCallRefines, `CertiLean.EndToEnd.ModuleCallRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesWith, `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefines,
  `CertiLean.EndToEnd.ModuleEntryCountedRefines, `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith, `CertiLean.EndToEnd.NatArithCallRefines,
  `CertiLean.EndToEnd.NatArithOnceModuleCallRefines, `CertiLean.EndToEnd.NatCallRefines,
  `CertiLean.EndToEnd.ObjectRefines, `CertiLean.EndToEnd.OnceCallRefines, `CertiLean.EndToEnd.OnceInitialRefines,
  `CertiLean.EndToEnd.Refines, `CertiLean.EndToEnd.ScalarEntry, `CertiLean.EndToEnd.StaticCallRefines,
  `CertiLean.EndToEnd.StaticCallRefinesAt, `CertiLean.EndToEnd.WarmCallRefines,
  `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt, `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt,
  `CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesEntryRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldTypedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarTypedCallRefinesWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines]
-/
#guard_msgs in
set_option pp.deepTerms true in
#eval claimHeads

/-- info: #[] -/
#guard_msgs in
#eval unclassifiedClaims

/--
info: "#[] | EndToEnd.onceColdDispatcher, from the initial memory of the program | initial false"
-/
#guard_msgs in
#eval claimText ``OnceInitCalls.coldChar.certified.refines_initial_closed

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractModuleTests.sumTo.certified.refines

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | EndToEnd.dispatcher with the assumed big-number contracts, the Nat arithmetic contracts and the contracts of the exported Nat runtime functions | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.NatArith.allOnesOf.certified.refines

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractAloneTests.ofNatSub.certified.refines

/--
info: "#[ArrayCall.ArrayTie caller, StringCall.StringTie caller if ArrayCall.StringsDefined program, ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program] | generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.StringCall.Cursor.left.certified.refines

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedCallerTests.pairGapZero.certified.refines

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | generated-main data runtime with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedCallerTests.pickIfLe.certified.refines

/--
info: "#[CountsReady entry, DeepParams caller arguments] | generated-main data runtime with the assumed big-number contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.FieldsModuleTests.secondZeroLeast.certified.refines

/--
info: "#[CountsReady entry, DeepParams caller arguments] | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.FieldsModuleTests.firstSuccZero.certified.refines

/--
info: "#[ImageUnshared entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.OwnedCall.Certify.fieldOfOwned.certified.refines

/--
info: "#[ImageUnshared entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.DecReport.dropClosure.certified.refines

/--
info: "#[ImageUnshared entry, TaggedBelow32 entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredCases.tailOf.certified.refines

/--
info: "#[ImageUnshared entry, TaggedBelow32 entry, ObjectShape.Holds layoutsOf entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredJoinsCheck.listTail.certified.refines

/--
info: "#[ImageUnshared entry, TaggedBelow32 entry, ObjectShape.Holds layoutsOf entry, ScalarHeapReady entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with no size_t field and no scalar byte) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread; at _uniq.1 the heap image holds no constructor cell that Lean allocates (every layout with a field has a scalar area there): the claim covers no call on a constructor object there | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredResetScalar.setText.certified.refines

/--
info: "#[ArrayCall.ArrayTie caller, StringCall.StringTie caller if ArrayCall.StringsDefined program, ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayModule.mkPair.certified.refines

/--
info: "#[ArrayCall.ArrayTie caller, StringCall.StringTie caller if ArrayCall.StringsDefined program, ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program, CountsReady caller] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayModule.pairOf.certified.refines

/--
info: "#[ArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime from callers whose arguments are ArgumentsReady constructor values in a ConstructorsTagged entry frame and whose memory is CountsReady at the headroom: uncounted objects and single-threaded constructors only, one thread | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.RunModule.sumSwap.certified.refines

/--
info: "#[StaticValues.PlacedAt caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.CasesReads.bigOr.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state | initial false"
-/
#guard_msgs in
#eval claimText ``CountedRead.schemePort.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayGroundValues.versionOf?.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractTablesInitial.versionOf?.certified.refines

/--
info: "#[] | EndToEnd.dispatcher, from the initial memory and the empty source heap | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedPapScalarTests.ordFlag.certified.refines

/-- info: "#[CountsReady entry] | EndToEnd.dispatcher | initial false" -/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedPapScalarTests.ordFlag.certified.counted

/--
info: "#[empty source heap at the entry] | EndToEnd.dispatcher, from the initial memory and the empty source heap | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedTests.runExcept.certified.refines_initial

/--
info: "#[empty source heap at the entry] | EndToEnd.dispatcher, from the initial memory and the empty source heap | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedTests.callThenInc.certified.refines_initial

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts, from the initial memory and the empty source heap | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.DropsScalarTests.ordinalOf.certified.refines

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.DropsScalarTests.ordinalOf.certified.counted

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts, from the initial memory and the empty source heap | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.DropsScalarTests.instBEqSide.beq.certified.refines

/--
info: "#[ParametersShaped entry, CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.refines

/--
info: "#[CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed

/--
info: "#[CountsReady entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ObjectCasesCounted.sidesWith.certified.typed

/--
info: "#[ParametersShaped entry, ParametersClaimed entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.FieldCases.firstEmpty.certified.refines

/--
info: "#[ParametersClaimed entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.FieldCases.firstEmpty.certified.typed

/--
info: "#[ParametersClaimed entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.shouldFlatten.certified.typed

open Lean in
/-- The side claims `f.certified.owned_big` of the environment that certify classifies without a
premise `CountsReady` of the caller world, sorted. -/
def ownedBigWithoutRoom : CoreM (Array Name) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name _ =>
    match name with
    | .str (.str _ "certified") "owned_big" =>
        match CertiLeanCertify.claimPremises env name with
        | some premises =>
            if premises.any (·.startsWith "CountsReady") then names else names.push name
        | none => names
    | _ => names
  return names.qsort Name.lt

/-- info: #[] -/
#guard_msgs in
#eval ownedBigWithoutRoom

end CertiLeanTest.Certify.ClaimCoverage
