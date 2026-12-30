/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.ClaimReport
import CertiLeanTest.Body.Shaped
import CertiLeanTest.Certify.ArrayGroundValues
import CertiLeanTest.Certify.ArrayModule
import CertiLeanTest.Certify.ArrayStaticModule
import CertiLeanTest.Certify.CasesReads
import CertiLeanTest.Certify.CasesStaticOnce
import CertiLeanTest.Certify.ClosureParameter
import CertiLeanTest.Certify.ClosureParameter.Callees
import CertiLeanTest.Certify.ClosureParameter.Cases
import CertiLeanTest.Certify.ClosureParameter.Results
import CertiLeanTest.Certify.ClosureSelfTail
import CertiLeanTest.Certify.ContractAlone
import CertiLeanTest.Certify.ContractAlone.Comparisons
import CertiLeanTest.Certify.ContractAlone.Tables
import CertiLeanTest.Certify.ContractCallee
import CertiLeanTest.Certify.ContractCellInitial
import CertiLeanTest.Certify.ContractModule
import CertiLeanTest.Certify.ContractModule.SelfCalls
import CertiLeanTest.Certify.ContractTablesInitial
import CertiLeanTest.Certify.ContractWarmShaped
import CertiLeanTest.Certify.ContractWarmStatic
import CertiLeanTest.Certify.CountedCaller
import CertiLeanTest.Certify.CountedCalls
import CertiLeanTest.Certify.CountedClosures
import CertiLeanTest.Certify.CountedInitial
import CertiLeanTest.Certify.CountedPapScalar
import CertiLeanTest.Certify.CountedProjection
import CertiLeanTest.Certify.CountedRead
import CertiLeanTest.Certify.DropsScalar
import CertiLeanTest.Certify.FieldCases
import CertiLeanTest.Certify.FieldsModule
import CertiLeanTest.Certify.FilledCells
import CertiLeanTest.Certify.GroundNested
import CertiLeanTest.Certify.HeaderOnceShapedModule
import CertiLeanTest.Certify.HeaderRoute
import CertiLeanTest.Certify.IntArithModule
import CertiLeanTest.Certify.JoinContractModule
import CertiLeanTest.Certify.JoinContractReads
import CertiLeanTest.Certify.LineModule
import CertiLeanTest.Certify.MatchSplitter
import CertiLeanTest.Certify.ModuleWrapper
import CertiLeanTest.Certify.NatArith
import CertiLeanTest.Certify.NatIntDrops
import CertiLeanTest.Certify.NatIntTables
import CertiLeanTest.Certify.ObjectCases
import CertiLeanTest.Certify.ObjectCasesCounted
import CertiLeanTest.Certify.OnceInitCalls
import CertiLeanTest.Certify.OnceInitStatic
import CertiLeanTest.Certify.OnceNested
import CertiLeanTest.Certify.OnceObjectNested
import CertiLeanTest.Certify.ReachedInitialEntry
import CertiLeanTest.Certify.ScalarReadsByte
import CertiLeanTest.Certify.SplitterCases
import CertiLeanTest.Certify.StringCall
import CertiLeanTest.Certify.WarmCellInitial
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
import CertiLeanTest.Runtime.DigitTables

/-!
# Every generated claim is classified

certify reads the premises and the runtime scope of the claim of a certified function off the head
of the statement of its principal theorem `f.certified.refines` (`CertiLeanCertify.claimForm?`),
or of the typed claim `f.certified.typed` when the shaped route states one, and reports a statement
whose head it does not decode as unclassified. This module imports, beside the modules of
`Certify.ClaimReport`, the tests of the routes that module does not reach: the single
declarations of the contract module route, the header `Nat` arithmetic and the header contracts, the
closure claims, the statics and argument counted claims, the covered route, the field-shaped and
counted-shaped claims, the counted-shaped claims with scalar field reads, alone and in a module
(`Certify.ScalarReadsByte`), the once contract claims, the closed initial claims of the once route
(`Certify.OnceInitCalls`), the claim of the once route at an object once read whose initializer
reads tagged statics (`Certify.OnceInitStatic`), the claims of the array route from the
initial memory at entries with scalar parameters (`Certify.ReachedInitialEntry`), the once module claims with shaped members at the
inline-closure header (`Certify.HeaderOnceShapedModule`), the counted module claims, the array module claims,
the object-tag claims and the claims of the contract route at the reads of the `Array` table
(`Certify.StringCall`), the claims of the array route at ground and scalar statics
(`Certify.CountedRead`), at string and constructor statics (`Certify.ArrayGroundValues`) and at
the statics of a module (`Certify.ArrayStaticModule`), the
claim of a body whose blocks inspect the tail of a list parameter at the spines of its parameters
(`Certify.SplitterCases`), the claim of a body with a natural literal and a comparison of the
contract registry before its `cases` block, for every entry world, entry heap and reached memory
(`Certify.MatchSplitter`), the claim of a body whose join points call a definition of the same C
file that calls no definition of the file (`Certify.JoinContractModule`), the claims of modules of
the counted route that build closures or apply them (`Certify.CountedClosures`), the claim from
filled once cells (`Certify.FilledCells`), and further tests of
the shaped, total, header, line-module, instruction-row and ghost-contract routes. `claimHeads`
lists the heads of their principal theorems, and `unclassifiedClaims` over all of them is empty:
certify states the premises of each claim. `Runtime.DigitTables.check` over all of them passes: each
claim is for every table of digits or says for which one. `ownedBigWithoutRoom` over the side claims
`f.certified.owned_big` of the same modules is empty: an owned-big claim that certify classifies
(`OwnedBigCallRefinesFromAtPrims` from a positive room) states the premise `CountsReady` of the
caller world, a claim by compiler IR → C refinement under that premise; the one at the room `0` is not classified.
The claims of the covered route (`OwnedCall.Certify.fieldOfOwned`, `DecReport.dropClosure`), stated
under an existential (`Exists`), state `ImageUnshared entry` and the scope of the inline-closure
header (`coveredScope`); that of `CoveredCases.tailOf`, a body that begins with object `cases`
(`CoveredCasesEntryRefines`), states `TaggedBelow32 entry` too; that of
`CoveredJoinsCheck.listTail`, a body whose object `cases` arm declares a reset block
(`CoveredJoinsEntryRefines`), states `ObjectShape.Holds layoutsOf entry` beside these two; that of
`CoveredResetScalar.setText`, a body that reads a scalar field before its reset block
(`CoveredScalarJoinsEntryRefines`), states the same three, at the same scope: its conclusion
also relates the scalar fields of the source heap to the placed memory (`ScalarHeapReady`). The
claim of `ClosureParameterTests.mapRevAt`, whose call passes an owned parameter to a callee
certified at the pointed closure relation (`ModuleEntryClosureOwnedRootsRefines`), states no
premise: the run from every reached memory when the kept arguments are laid out by emitted
constructor and closure allocations from the initial memory (`InitialLayout`, whose values are
`ArgumentsReady entry`), beside the run from the memories where the emitted allocations hold the
kept arguments as roots (`ClosureRootsReached entry`, which gives `ArgumentsReady entry`) and,
under `ArgumentsReady entry`, from every reached memory: the counts and the closure blocks hold
at the initial memory of the program, every certified call keeps them, and every count fits at a
reached memory. The claim of `ClosureSelfTailTests.elemLike`, a self tail body that
applies its closure parameter, certified by the closure cases at its self tail calls
(`ModuleEntryClosureSpinesRootsRefines`), states `ParametersSpines entry` and no premise on the
counts at its self calls (the body runs at room 0), without `ArgumentsReady entry` at the initial
layout. The claim of
`RunModule.sumSwap`,
a body that begins with object `cases` taken by the object-cases run check
(`TaggedArgumentsCountedRefines`), states `ConstructorsTagged entry` and
`ObjectTagDiscriminant arguments` beside the premises of `ArgumentsCountedRefines`; that of
`CasesReads.bigOr`, a body of object `cases` whose arms read once cells, taken by the same check
beside them (`TaggedStaticsCountedRefines`), states them beside the premises of
`StaticsCountedRefines`: `OnceStatics.Warm caller` for its two once cells, and no
`StaticValues.PlacedAt caller`, since its table of statics has no entries; that of
`CasesStaticOnce.labelOr`, which reads one ground static and one once cell, states both. None of
the three states `CountsReady entry` from the memories reached from an initial world with statics
(the report reads their `refines_reached`, `TaggedArgumentsCountedStaticReachedAt` and
`TaggedStaticsCountedStaticReachedAt`). The claims of
`ScalarReadsByte.synthPos` and `ScalarReadsByte.wrapPos` (`CountedScalarShapedCallRefines`,
`CountedScalarShapedModuleCallRefines`) state `ParametersShaped entry` and `ScalarHeapReady caller`
and no `CountsReady entry` from the same memories (their `refines_reached`,
`CountedScalarShapedStaticReachedAt`). The claim of
`ContractModuleTests.sumTo`, a module with checked drops and the `Nat` arithmetic
(`Closing.Input.CountedDropsNatArithModuleCallRefines`), states no premise and no
`CountsReady entry` at every memory reached from the initial memory (its `refines_reached`): the
premise `countedBigArguments caller arguments` of the claim (big numbers at the parameters that the
body drops or passes to a call of the module) asks nothing, since the body drops and passes no
parameter (`bigArgumentsTyped` at no source type, `CountedReachedRuns.of_repsNil`); so does that of
`CountedCallerTests.pairGapZero`, the same at the inline-closure header
(`HeaderCountedDropsNatArithModuleCallRefines`), under `headerNatArithScope`; so does that of
`NatArith.allOnesOf`, a module with checked drops that calls `Nat.pow` of the table of the exported
`Nat` runtime functions (`Closing.Input.CountedDropsNatCallModuleCallRefines`), under
`natArithCallScope`; and so does that of `ContractAloneTests.ofNatSub`, a single declaration with
checked drops that calls `Int.ofNat` and `Int.sub`
(`Closing.Input.CountedDropsIntArithModuleCallRefines`), under `intArithScope`. The claims of
`NatIntDrops.sleL` (`Closing.Input.CountedDropsNatIntArithModuleCallRefines`, under
`natIntArithScope`) and of `NatIntDrops.toIntP`, `BitVec.toInt` and `BitVec.slt`
(`Closing.Input.CountedDropsNatCallIntArithModuleCallRefines`, under `natCallIntArithScope`) are
those of modules with checked drops and both arithmetics, without and with the calls of the table
of the exported `Nat` runtime functions. The claim of
`ContractAloneTests.hourOfNat`, the same with the closed terms of the declaration read from once
cells (`CountedDropsIntArithTablesModuleCallRefines`), states `OnceStatics.Warm caller` alone,
without `StaticValues.PlacedAt caller`, since its table of statics is `[]`
(`StaticValues.placed_nil`), and without `countedBigArguments caller arguments`, since its body
drops and passes no parameter (`CountedStaticReachedRuns.of_repsNil`), under the same scope; so does
that of `ContractAloneTests.durNanos`, the same at the inline-closure header
(`HeaderCountedDropsIntArithTablesModuleCallRefines`), under `headerIntArithScope`; the claims
with tables do so from every memory reached from an initial world with statics
(`ClosureStaticReached`), in place of the initial memory (`CountedStaticReachedRuns`). The principal
claim of `NatIntTablesTests.sbn` uses `refines_initial_cells_reached` (`AfterStores`). The
initializers supply the values of the once cells. The claim extends to subsequent placements of
closures and constructors and writes of scalar fields that preserve the reserved blocks. The claim
of `CountedCallerTests.pickIfLe`, a module with checked drops at that header without the `Nat`
arithmetic (`HeaderCountedDropsModuleCallRefines`) whose body drops or passes a parameter,
states `SourceReps caller arguments` from the reached memories, at the generated-main data
runtime: the parameters it drops or passes, `m` and `n`, have the source type `Nat`, so the
arguments there represent natural numbers (`Runtime.SourceReps`, `bigArgumentsTyped`,
`CountedReachedRuns.of_reps`). That premise is the stated assumption `ArgumentsRepresent` at
the source types of the arguments, so the report reads the claim under the assumption
(`refines_reached_assumed`) and lists no premise on the arguments. The claim of
`FieldsModuleTests.secondZeroLeast`, a module whose body passes a projected field of its borrowed
parameter to a call of the module, and that of `FieldsModuleTests.firstSuccZero`, the same with the
`Nat` arithmetic, are the released claims: no premise on the arguments from the reached memories, at
heaps of single-threaded constructor objects and closures, and `CountsReady entry` and
`ReleasedTie caller` from the others. The older theorems are kept as `refines`
(`HeaderDeepSetsModuleCallRefines`, `HeaderDeepSetsNatArithModuleCallRefines`), under
`DeepParams caller arguments` (big numbers at the parameters of depth 0 in its lists, constructor
objects whose heap fields have the depth one less at the other depths) at every heap; `FieldsModule`
tests them, and proves the claim from the reached memories from them. The claim of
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
`WarmCellInitial.addBumpSucc`, a call of a function of the module whose body reads a scalar once
cell, on the warm module route from the initial memory with the cell holding the byte its
initializer returns (`Closing.WarmModuleClosedCellRuns`), has no premise, with the scope of the
warm module route followed by `, from the initial memory and the initial source state with each
once cell holding the value its initializer returns`. The principal claim of
`ContractCellInitial.zeroAndBump`, a body of the contract module route that reads a once cell
holding a byte, from the initial memory with the cell holding the value its initializer returns
(`ContractOnceClosedCellRuns`, its `refines_initial_closed`), has no premise, with the scope of the
contract route followed by the same words. The principal claim of `IntArithModule.callsAddTwo`,
whose member reads the once cell of a small `Int` literal, is the same with the initializer run
at the runtime interfaces of the claim (`ContractOnceClosedCellRunsAt`), with the scope of the
`Int` arithmetic route followed by the same words and ` at the runtime interfaces of the claim`.
The claim of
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
same scope; the claim of `runExcept` itself, `refines` (read at `refines_reached`), has no premise
from the memories reached from the initial memory and `CountsReady entry` from any other
memory. The claims of `DropsScalarTests.ordinalOf` and `instBEqSide.beq`, bodies of the
contract route with drops whose parameters are scalars, are the claims of that route from the
initial memory and the empty source heap, with no premise, at the scope of the route followed by
the same words; their claims from every caller, `counted`, keep their premises. The claim of
`ObjectCasesCounted.tailWords`, a body of the counted shaped route, states `ParametersShaped entry`
and `CountsReady entry` (`CountedShapedCallRefines`); its typed claim `tailWords.certified.typed`
(`CountedTypedCallRefines`), at the layouts of every constructor of the parameter's type, states
`ParametersRepresent entry` and `CountsReady entry`, and so does that of
`ObjectCasesCounted.sidesWith`, over the module of its callee (`CountedTypedModuleCallRefines`);
the report reads both typed claims at the reached memories under the assumption
(`typed_reached_assumed`), with no premise on the arguments. The claim of `FieldCases.firstEmpty`, a `cases` on a
field of a parameter (`FieldShapedCallRefines`), states `ParametersShaped entry` and
`ParametersClaimed entry`; its typed claim (`FieldTypedCallRefines`) states `ParametersRepresent
entry` and `ParametersClaimed entry`. The typed claim of `ScalarReads.shouldFlatten`, a body with
scalar field reads (`ScalarTypedCallRefinesWith`) at the empty claim context, states
`ParametersRepresent entry` and `ScalarHeapReady caller`. The claim of
`ShapedTable.andAt`, a self tail call down a list, states `ParametersShaped entry`; its typed
claim over a type table (`CountedTableTypedCallRefines`) states `ParametersOfTypes entry` and
`CountsReady entry`. The claims of the externs in `Certify.HeaderRoute` whose C function is inline in
`lean.h`, such as `Nat.add` and `Float.toISize` (`Header.Inline.Refines`), state no premise;
`Certify.InlineReport` tests claims of this form that do.
-/

namespace CertiLeanTest.Certify.ClaimCoverage

open CertiLeanTest.Certify.ClaimReport

open Lean in
/-- The heads of the statements of the principal theorems `f.certified.refines`,
`f.certified.refines_initial_closed`, `f.certified.refines_initial_nested`,
`f.certified.refines_static_closed` and `f.certified.refines_initial_cells` of the environment and
of the typed claims `f.certified.typed` of the shaped route, after their leading quantifiers
(`Exists` for the covered route), without repetition, sorted. -/
def claimHeads : CoreM (Array Name) := do
  let env ← getEnv
  let heads := env.constants.fold (init := (∅ : NameSet)) fun heads name info =>
    match name with
    | .str (.str _ "certified") "refines" | .str (.str _ "certified") "refines_initial_closed"
    | .str (.str _ "certified") "refines_initial_nested" | .str (.str _ "certified") "typed"
    | .str (.str _ "certified") "refines_static_closed"
    | .str (.str _ "certified") "refines_initial_cells" =>
        match info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? with
        | some head => heads.insert head
        | none => heads
    | _ => heads
  return heads.toArray.qsort Name.lt

/--
info: #[`Exists, `CertiLean.EndToEnd.ArrayCallRefines, `CertiLean.EndToEnd.ArrayContractCallRefines,
  `CertiLean.EndToEnd.ArrayGroundStringInitialRuns, `CertiLean.EndToEnd.ArrayGroundValueInitialRuns,
  `CertiLean.EndToEnd.ArrayModuleCallRefines, `CertiLean.EndToEnd.ArrayStaticCallRefines,
  `CertiLean.EndToEnd.ArrayStaticModuleCallRefines, `CertiLean.EndToEnd.ByteArrayCallRefines,
  `CertiLean.EndToEnd.ByteWriteRefines, `CertiLean.EndToEnd.CallRefines, `CertiLean.EndToEnd.ClosureWrapperRefines,
  `CertiLean.EndToEnd.ContractCallRefines, `CertiLean.EndToEnd.ContractModuleCallRefines,
  `CertiLean.EndToEnd.ContractOnceCallRefines, `CertiLean.EndToEnd.ContractOnceClosedCellRuns,
  `CertiLean.EndToEnd.ContractOnceClosedCellRunsAt, `CertiLean.EndToEnd.ContractOnceModuleCallRefines,
  `CertiLean.EndToEnd.ContractTablesValueInitialRuns, `CertiLean.EndToEnd.CountedArrayCallRefines,
  `CertiLean.EndToEnd.CountedArrayModuleCallRefines, `CertiLean.EndToEnd.CountedArrayStaticModuleCallRefines,
  `CertiLean.EndToEnd.CountedClosedCellRuns, `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines,
  `CertiLean.EndToEnd.CountedContractCallRefines, `CertiLean.EndToEnd.CountedDropsIntArithTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsModuleCallRefines, `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines,
  `CertiLean.EndToEnd.CountedDropsTablesModuleCallRefines, `CertiLean.EndToEnd.CountedEvaluatedCellRuns,
  `CertiLean.EndToEnd.CountedIntArithCallRefines, `CertiLean.EndToEnd.CountedNatAbsCallRefines,
  `CertiLean.EndToEnd.CountedNatArithCallRefines, `CertiLean.EndToEnd.CountedNatArithModuleCallRefines,
  `CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines, `CertiLean.EndToEnd.CountedNestedCellRuns,
  `CertiLean.EndToEnd.CoveredContractCallRefines, `CertiLean.EndToEnd.DecimalBuilderRuns,
  `CertiLean.EndToEnd.DecimalRuns, `CertiLean.EndToEnd.EntryCountedRefines, `CertiLean.EndToEnd.EvaluatedConstantRuns,
  `CertiLean.EndToEnd.EvaluatedOrderedRuns, `CertiLean.EndToEnd.EvaluatedStaticRuns,
  `CertiLean.EndToEnd.GroundCallRefines, `CertiLean.EndToEnd.GroundConstructorInitialRuns,
  `CertiLean.EndToEnd.GroundInitialRefines, `CertiLean.EndToEnd.GroundStringInitialRefines,
  `CertiLean.EndToEnd.GroundStringInitialRuns, `CertiLean.EndToEnd.GroundValueConstructorInitialRuns,
  `CertiLean.EndToEnd.HeaderArrayCallRefines, `CertiLean.EndToEnd.HeaderArrayContractCallRefines,
  `CertiLean.EndToEnd.HeaderArrayModuleCallRefines, `CertiLean.EndToEnd.HeaderContractCallRefines,
  `CertiLean.EndToEnd.HeaderContractMemberCallRefines, `CertiLean.EndToEnd.HeaderContractModuleCallRefines,
  `CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines,
  `CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines,
  `CertiLean.EndToEnd.HeaderContractScalarShapedCallRefines, `CertiLean.EndToEnd.HeaderContractShapedCallRefines,
  `CertiLean.EndToEnd.HeaderContractShapedModuleCallRefines, `CertiLean.EndToEnd.HeaderContractTypedCallRefines,
  `CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines,
  `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedContractModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedDropsModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleCallRefines,
  `CertiLean.EndToEnd.HeaderCountedDropsNatArithScalarCallRefines,
  `CertiLean.EndToEnd.HeaderCountedNatArithModuleCallRefines, `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines,
  `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines, `CertiLean.EndToEnd.HeaderIntArithCallRefines,
  `CertiLean.EndToEnd.HeaderIntArithOnceCallRefines, `CertiLean.EndToEnd.HeaderNatArithCallRefines,
  `CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines, `CertiLean.EndToEnd.HeaderNatArithScalarShapedCallRefines,
  `CertiLean.EndToEnd.HeaderNatArithShapedCallRefines, `CertiLean.EndToEnd.HeaderNatArithShapedModuleCallRefines,
  `CertiLean.EndToEnd.HeaderReadableTables, `CertiLean.EndToEnd.HeaderRouteBuiltModuleCallRefines,
  `CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines, `CertiLean.EndToEnd.HeaderRouteModuleCallRefines,
  `CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines, `CertiLean.EndToEnd.HeaderWarmShapedStaticInitialRuns,
  `CertiLean.EndToEnd.IntArithCallRefines, `CertiLean.EndToEnd.IntArithModuleCallRefines,
  `CertiLean.EndToEnd.IntArithOnceCallRefines, `CertiLean.EndToEnd.IntArithOnceModuleCallRefines,
  `CertiLean.EndToEnd.ModuleCallRefines, `CertiLean.EndToEnd.ModuleEntryClosureContractsLayoutRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureCountedReachedRefines, `CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines, `CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines,
  `CertiLean.EndToEnd.ModuleEntryCountedRefines, `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith, `CertiLean.EndToEnd.NatArithCallRefines,
  `CertiLean.EndToEnd.NatArithOnceModuleCallRefines, `CertiLean.EndToEnd.NatCallRefines,
  `CertiLean.EndToEnd.ObjectRefines, `CertiLean.EndToEnd.OnceCallRefines, `CertiLean.EndToEnd.OnceCellsCallRefinesWarm,
  `CertiLean.EndToEnd.OnceInitialRefines, `CertiLean.EndToEnd.OnceInitialRefinesAt,
  `CertiLean.EndToEnd.OnceObjectNestedRefines, `CertiLean.EndToEnd.OnceObjectScalarRefines, `CertiLean.EndToEnd.Refines,
  `CertiLean.EndToEnd.ScalarEntry, `CertiLean.EndToEnd.StaticCallRefines, `CertiLean.EndToEnd.StaticCallRefinesAt,
  `CertiLean.EndToEnd.WarmCallRefines, `CertiLean.EndToEnd.WarmCountedRefines,
  `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt, `CertiLean.EndToEnd.Closing.WarmModuleClosedCellRuns,
  `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt, `CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns,
  `CertiLean.EndToEnd.NumberInit.Runs, `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines, `CertiLean.Tactic.Header.Inline.Refines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedCallRefines,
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
  `CertiLean.CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines]
-/
#guard_msgs in
set_option pp.deepTerms true in
#eval claimHeads

open Lean Meta CertiLean.EndToEnd in
-- Replay supplies the initial runs as well. Check that each stronger claim
-- still gives the full ordered call theorem by projection.
run_meta do
  for f in [`smallCountAgain, `bigWordAgain, `addBigWord, `addBigWordSucc] do
    let proof := `CertiLean.Tactic.ConstantReadTests ++ f ++ `certified.refines_initial_cells
    -- The claim holds for all answers of foreign calls.
    forallTelescope (← getConstInfo proof).type fun answers claim => do
      unless claim.isAppOf ``EvaluatedOrderedRuns do
        throwError "missing initializer replay for {f}"
      let call ← mkAppM ``And.left #[mkAppN (mkConst proof) answers]
      unless (← inferType call).isAppOf ``OrderedRuns do
        throwError "missing ordered call for {f}"

/-- info: #[] -/
#guard_msgs in
#eval unclassifiedClaims

/--
info: "#[] | EndToEnd.onceColdDispatcher, from the initial memory of the program | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``OnceInitCalls.coldChar.certified.refines_initial_closed

/--
info: "#[StaticValues.Placed caller, typed: GeneratedValueType (value c) τ, stored: IsObject (value c), tagged: each static read holds a tagged scalar and has another name than the initializer] | EndToEnd.onceColdDispatcher, with the once cell read cold or warm | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``OnceInitStatic.pairU.certified.refines_static_closed

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ArrayTie caller and StringCall.StringTie caller if ArrayCall.StringsDefined program and ThunkCall.ThunkTie caller if ArrayCall.ThunksDefined program | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ReachedInitialEntry.singleByte.certified.refines

/--
info: "CertiLeanTest.Certify.ReachedInitialEntry.singleByte.certified.refines_reached | initial-memory claim CertiLeanTest.Certify.ReachedInitialEntry.singleByte.certified.refines_reached_initial: #[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, at in-place pushes only, from the initial memory and the empty source heap"
-/
#guard_msgs in
#eval selectedText ``CertiLeanTest.Certify.ReachedInitialEntry.singleByte.certified.refines

/--
info: "#[] | EndToEnd.onceColdDispatcherAt, from the initial memory of the program | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``OnceNested.twice.certified.refines_initial_nested

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerClosureContractRuntime, without ArgumentsReady entry when the kept arguments are laid out as trees of emitted constructor and closure allocations from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero), from every memory reached from the initial memory by emitted closure placements and constructor objects with that source state (ClosureEntryReached), at the entry world and heap of that memory, where CountsFit entry and MpzTied caller hold; under ArgumentsReady entry, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached), at the entry world and heap of that memory, where CountsFit entry and MpzTied caller hold; from any other memory, under CountsFit entry, CountsReady entry, EmbeddedClosureHeapRelation caller and MpzTied caller; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText (.mkNum `_private.CertiLeanTest.Certify.MatchSplitter 0 ++
  `CertiLean.Tactic.MatchSplitterTests.litLike.match_1.splitter.certified.refines)

-- The nested object claim at depth 2: its domain on the stored values (objects of their IR types at
-- the declared cells) is a premise, never only a scope sentence.
/--
info: "#[stored values at the declared once cells are objects of their IR types] | EndToEnd.onceColdDispatcherAt at depth 2, from the initial memory with empty source cells; refinement of terminating source runs at matching cold or warm cells | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``OnceObjectNested.instDur.certified.refines_initial_nested

-- The JSON report of certify carries the same premise and its scope as the field `level1Scope`.
/--
info: (#["  premise: stored values at the declared once cells are objects of their IR types"],
  "{\"level1Scope\":\"EndToEnd.onceColdDispatcherAt at depth 2, from the initial memory with empty source cells; refinement of terminating source runs at matching cold or warm cells\",\"premises\":[\"stored values at the declared once cells are objects of their IR types\"]}")
-/
#guard_msgs in
#eval reportOf ``OnceObjectNested.instDur.certified.refines_initial_nested

-- The object claim at depth 3 whose initializers box a scalar once read: the same premise at the
-- object cells, at the fixed stored values of the claim at its scalar cells.
/--
info: "#[stored values at the declared object once cells are objects of their IR types] | EndToEnd.onceColdDispatcherAt at depth 3, from the initial memory with empty source cells and the fixed stored values of the claim at its scalar once cells; refinement of terminating source runs at matching cold or warm cells | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``OnceInitStatic.least16.certified.refines_initial_nested

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractModuleTests.sumTo.certified.refines

-- The warm claim of a shaped body of the contract route that reads a once cell: the premise
-- `OnceStatics.Warm caller` beside those of `HeaderContractShapedCallRefines`, no
-- `StaticValues.PlacedAt caller` at no ground static.
/--
info: "#[ParametersShaped entry, CountsReady caller, MpzTied caller, OnceStatics.Warm caller] | generated-main data runtime with the assumed big-number contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractWarmShapedTests.isUnsatEq.certified.refines (some #[])

-- The published reached claim uses the counted reader's runtime and premises.
-- Outside reached memories the counts, MPZ representation and headers are required too.
/--
info: "#[OnceStatics.Warm caller] | every runtime with the data layers of the generated main (EndToEnd.RouteRuntime) that has some outcome of each call in the assumed contracts of the comparisons of numbers, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under OnceStatics.Warm caller and CountsReady entry and MpzTied caller (every big number has its value and its header at its block) and OtherHeaders caller (every object that is no constructor object has its tag at its block) | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractWarmShapedTests.isUnsatEq.certified.refines

-- The claim of a shaped body of the contract route that reads a ground static and no once cell,
-- from the initial memory of the program: only the premise on the shapes of the arguments.
/--
info: "#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts, from the initial memory of the program; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractWarmStaticTests.isNum?.certified.refines

/--
info: "#[ParametersShaped entry, CountsReady caller, MpzTied caller, ScalarHeapReady caller] | generated-main data runtime with the assumed big-number contracts; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.JoinContractModuleTests.cfgEq.certified.refines

-- The claim of a once module whose member has an object `cases` on its parameter, at the
-- inline-closure header: `OnceStatics.Warm caller` and `ParametersShaped entry` at the shapes of
-- the signature of the module, from every memory reached from an initial world with statics
-- (`ClosureStaticReached`); from any other memory under `CountsReady entry`.
/--
info: "#[OnceStatics.Warm caller, ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, the Nat arithmetic contracts and the contracts of the exported Nat runtime functions, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.NatArith.allOnesOf.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractAloneTests.ofNatSub.certified.refines

/--
info: "#[OnceStatics.Warm caller] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ContractAloneTests.hourOfNat.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, the Int arithmetic contracts and the Nat arithmetic contracts, from a memory reached from an initial world with statics by the stores of the once cells, where the tables are warm with each once cell holding the value its initializer returns, and from every memory reached thereafter by placing closures and constructors and writing scalar fields without modifying the reserved blocks | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.NatIntTablesTests.sbn.certified.refines_initial_cells

/--
info: "#[] | generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program); in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.StringCall.Cursor.left.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedCallerTests.pairGapZero.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedCallerTests.pickIfLe.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, at heaps of single-threaded constructor objects and closures only: no array, string or big number object and no multi-threaded count, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ReleasedTie caller (every string and scalar array that is not persistent has its header at its block, its capacity can be read, and the block has the size computed from it; every file or lock that is not persistent has its header and the word of a plain class at its block; every object array, thunk and reference whose count is a number has its header and its children at its block, an object array of fewer than 2^64 elements in a block of the size computed from its capacity, and every closure whose count is a number has fewer than 2^16 fixed arguments; the source model has no last release of a task, a promise or an event-loop handle, so the claim says nothing about a run that makes one; the steps are those of the calling thread, and docs/TRUST.md (Other threads) says why other threads can change a shared count between them) | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.FieldsModuleTests.secondZeroLeast.certified.refines

/--
info: "#[] | generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, at heaps of single-threaded constructor objects and closures only: no array, string or big number object and no multi-threaded count, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ReleasedTie caller (every string and scalar array that is not persistent has its header at its block, its capacity can be read, and the block has the size computed from it; every file or lock that is not persistent has its header and the word of a plain class at its block; every object array, thunk and reference whose count is a number has its header and its children at its block, an object array of fewer than 2^64 elements in a block of the size computed from its capacity, and every closure whose count is a number has fewer than 2^16 fixed arguments; the source model has no last release of a task, a promise or an event-loop handle, so the claim says nothing about a run that makes one; the steps are those of the calling thread, and docs/TRUST.md (Other threads) says why other threads can change a shared count between them) | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.FieldsModuleTests.firstSuccZero.certified.refines

/--
info: "#[ImageUnshared entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.OwnedCall.Certify.fieldOfOwned.certified.refines

/--
info: "#[ImageUnshared entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.DecReport.dropClosure.certified.refines

/--
info: "#[ImageUnshared entry, TaggedBelow32 entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredCases.tailOf.certified.refines

/--
info: "#[ImageUnshared entry, TaggedBelow32 entry, ObjectShape.Holds layoutsOf entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredJoinsCheck.listTail.certified.refines

/--
info: "#[ImageUnshared entry, TaggedBelow32 entry, ObjectShape.Holds layoutsOf entry] | the inline-closure header from callers whose arguments a heap image places (constructor objects with their object fields, size_t fields and scalar bytes) and whose owned arguments are ImageUnshared: no object shared between them or with the fields of the heap image, one thread | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.CoveredResetScalar.setText.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ArrayTie caller and StringCall.StringTie caller if ArrayCall.StringsDefined program and ThunkCall.ThunkTie caller if ArrayCall.ThunksDefined program | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayModule.mkPair.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ArrayTie caller and StringCall.StringTie caller if ArrayCall.StringsDefined program and ThunkCall.ThunkTie caller if ArrayCall.ThunksDefined program | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayModule.pairOf.certified.refines

-- The premises at the other memories of the reached claim of the array route are claim data: the
-- counts and every tie of the array route, the conditional string and thunk ties among them, as
-- the JSON field `otherMemoryPremises` lists them, and the scope ends with the same premises.
/--
info: "ClosureEntryReached | {\"otherMemoryPremises\":[\"CountsReady entry\",\"ArrayCall.ArrayTie caller\",\"StringCall.StringTie caller if ArrayCall.StringsDefined program\",\"ThunkCall.ThunkTie caller if ArrayCall.ThunksDefined program\"],\"reachedScope\":\"ClosureEntryReached\"} | true"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  let name := ``CertiLeanTest.Certify.ArrayModule.pairOf.certified.refines
  let some r := CertiLeanCertify.claimReached? env name | return "no reached memories"
  let under := " under " ++ " and ".intercalate r.others.toList
  return s!"{r.predicate} | \
    {(Lean.Json.mkObj (CertiLeanCertify.reachedFields (some r))).compress} | \
    {(CertiLeanCertify.claimScope env name).endsWith under}"

/--
info: "#[ArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime from callers whose arguments are ArgumentsReady constructor values in a ConstructorsTagged entry frame: saturated objects and single-threaded constructors only, one thread, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Heap.RunModule.sumSwap.certified.refines

/--
info: "#[OnceStatics.Warm caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.CasesReads.bigOr.certified.refines

/--
info: "#[StaticValues.PlacedAt caller, OnceStatics.Warm caller, CountedArgumentsReady entry, ConstructorsTagged entry, ObjectTagDiscriminant arguments, Persistent statics entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.CasesStaticOnce.labelOr.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CountedRead.schemePort.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayGroundValues.versionOf?.certified.refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractTablesInitial.versionOf?.certified.refines

/--
info: "#[] | EndToEnd.dispatcher, from the initial memory and the initial source state with each once cell holding the value its initializer returns | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.WarmCellInitial.addBumpSucc.certified.refines

/-- `addBumpSucc` has a reached claim too, which asks for warm once cells. It does not take the place
of the claim from the initial memory, which has no premise (`claimTheorem`). -/
example : True := by
  have := @CertiLeanTest.Certify.WarmCellInitial.addBumpSucc.certified.refines_reached
  trivial

/-- info: `CertiLeanTest.Certify.WarmCellInitial.addBumpSucc.certified.refines -/
#guard_msgs in
#eval show Lean.CoreM Lean.Name from do
  let refines := ``CertiLeanTest.Certify.WarmCellInitial.addBumpSucc.certified.refines
  return CertiLeanCertify.claimTheorem (← Lean.getEnv) refines

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state with each once cell holding the value its initializer returns; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ContractCellInitial.zeroAndBump.certified.refines_initial_closed

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts, from the initial memory and the initial source state with each once cell holding the value its initializer returns at the runtime interfaces of the claim; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.IntArithModule.callsAddTwo.certified.refines_initial_closed

/--
info: "#[] | EndToEnd.dispatcher, from the initial memory and the empty source heap | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedPapScalarTests.ordFlag.certified.refines

/-- info: "#[CountsReady entry] | EndToEnd.dispatcher | initial false | assumptions #[]" -/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedPapScalarTests.ordFlag.certified.counted

/--
info: "#[empty source heap at the entry] | EndToEnd.dispatcher, from the initial memory and the empty source heap | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedTests.runExcept.certified.refines_initial

/--
info: "#[] | EndToEnd.dispatcher, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedTests.runExcept.certified.refines

/--
info: "#[empty source heap at the entry] | EndToEnd.dispatcher, from the initial memory and the empty source heap | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.CountedTests.callThenInc.certified.refines_initial

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts, from the initial memory and the empty source heap | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.DropsScalarTests.ordinalOf.certified.refines

/--
info: "#[CountsReady entry, countedBigArguments caller arguments] | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.DropsScalarTests.ordinalOf.certified.counted

/--
info: "#[] | generated-main data runtime with the assumed big-number contracts, from the initial memory and the empty source heap; in a model that permits every outcome of each number contract | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.DropsScalarTests.instBEqSide.beq.certified.refines

/--
info: "#[ParametersShaped entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReadsByte.synthPos.certified.refines

/--
info: "#[ParametersShaped entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReadsByte.wrapPos.certified.refines

/--
info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.refines

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed

/--
info: "#[] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry | initial false | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ObjectCasesCounted.sidesWith.certified.typed

/--
info: "#[ParametersShaped entry, ParametersClaimed entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.FieldCases.firstEmpty.certified.refines

/--
info: "#[ParametersRepresent entry, ParametersClaimed entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.FieldCases.firstEmpty.certified.typed

/--
info: "#[ParametersRepresent entry, ScalarHeapReady caller] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ScalarReads.shouldFlatten.certified.typed

/--
info: "#[] | runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend, without ArgumentsReady entry when the kept arguments are laid out as trees of emitted constructor and closure allocations from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero), from every memory reached from the initial memory by emitted closure placements and constructor objects with that source state (ClosureEntryReached), where CountsFit entry holds, and when the source state, the memory and the kept arguments are reached as roots of emitted constructor and closure allocations from the initial ones (ClosureRootsReached entry; every scalar and size_t field of their constructor objects is zero); under ArgumentsReady entry, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached), where CountsFit entry holds; from any other memory, under CountsFit entry, CountsReady entry and EmbeddedClosureHeapRelation caller | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ClosureParameterTests.mapRevAt.certified.refines

/--
info: "#[ParametersSpines entry] | runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend, without ArgumentsReady entry and ParametersSpines entry when the kept arguments are laid out as trees of emitted constructor and closure allocations from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero) and the argument of each spine parameter is the value of one of those trees that is a boxed scalar below 2^32 or a constructor object whose fields at the spine positions, where present, are again such trees (ParametersSpineTrees), from every memory reached from the initial memory by emitted closure placements and constructor objects with that source state (ClosureEntryReached), where CountsFit entry holds; under ParametersSpines entry, without ArgumentsReady entry when the kept arguments are laid out as trees of emitted constructor and closure allocations from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero), from every memory reached from the initial memory by emitted closure placements and constructor objects with that source state (ClosureEntryReached), where CountsFit entry holds, and when the source state, the memory and the kept arguments are reached as roots of emitted constructor and closure allocations from the initial ones (ClosureRootsReached entry; every scalar and size_t field of their constructor objects is zero); under ArgumentsReady entry, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached), where CountsFit entry holds; from any other memory, under CountsFit entry, CountsReady entry and EmbeddedClosureHeapRelation caller | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.ClosureSelfTailTests.elemLike.certified.refines

/--
info: "#[ArrayCall.ArrayTie caller, StringCall.StringTie caller if ArrayCall.StringsDefined program, ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program, StaticValues.PlacedAt caller] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayStaticModule.nameLit.certified.refines

/--
info: "#[ArrayCall.ArrayTie caller, StringCall.StringTie caller if ArrayCall.StringsDefined program, ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program, StaticValues.PlacedAt caller, CountsReady caller] | EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ArrayStaticModule.twiceLit.certified.refines

-- A byte write: the tie of the written buffer is a premise, and the scope includes the checked getter and allocation.
/--
info: "#[ByteWrite.Tied caller] | EndToEnd.byteWriteRuntime with byte array reads including lean_byte_array_get on tagged indices, lean_mk_empty_byte_array on successful allocation with a tagged capacity, and the contracts of lean_byte_array_push and lean_byte_array_copy_slice on unmarked buffers with tagged slice arguments, checked capacities and reference counts | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLeanTest.Certify.ByteArrayRoute.appendByte.certified.refines

/-! The plain report states the runs of the claim of `mapRevAt` without `ArgumentsReady entry`, at
kept arguments laid out from the initial memory and at kept arguments reached as roots, and where
`ArgumentsReady entry` stays a premise, on a line of its own, beside its premises
(`CertiLeanCertify.initialLines`). -/

/--
info: #["  reached: the call runs without ArgumentsReady entry when the kept arguments are the values of a layout of argument trees that fit (boxed scalars, constructor objects and closures, each closure with fewer than 2^16 fixed arguments and only with closures in the release cascade, ArgumentTree.Fits) by emitted constructor and closure allocations from the source state of the initial memory (InitialLayout, InitialLayout.argumentsReady; every scalar and size_t field of their constructor objects is zero), from every memory reached from the initial memory by emitted closure placements and constructor objects with the source state of that layout (ClosureEntryReached), where CountsFit entry is proved; and when the source state, the memory and the kept arguments are reached together as roots of emitted constructor and closure allocations from the initial ones (ClosureRootsReached; every scalar and size_t field of their constructor objects is zero); at other kept arguments, from every such reached memory, ArgumentsReady entry stays a premise of the call, and from any other memory ArgumentsReady entry, CountsFit entry, CountsReady entry and EmbeddedClosureHeapRelation caller do"]
-/
#guard_msgs in
#eval show Lean.CoreM (Array String) from do
  return CertiLeanCertify.initialLines (CertiLeanCertify.claimScope (← Lean.getEnv)
    ``CertiLean.Tactic.ClosureParameterTests.mapRevAt.certified.refines)

/-! The claim of `splitQ`, a function with a spine parameter, states the premise
`ParametersSpines entry` (`ModuleEntryClosureSpinesRootsRefines`): its run at kept arguments laid
out from the initial memory takes instead the hypothesis that the argument of its spine parameter
is a spine tree of the layout (`ParametersSpineTrees`, `InitialLayout.parametersSpines`), which the
certificate does not prove; the scope states it, and the plain report on a line of its own. -/

/--
info: "#[ParametersSpines entry, ObjectTagDiscriminant entry (each argument that a branch on an object reads is a boxed tag below 2^32 or a constructor object)] | runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend, without ArgumentsReady entry and ParametersSpines entry when the kept arguments are laid out as trees of emitted constructor and closure allocations from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero) and the argument of each spine parameter is the value of one of those trees that is a boxed scalar below 2^32 or a constructor object whose fields at the spine positions, where present, are again such trees (ParametersSpineTrees), from every memory reached from the initial memory by emitted closure placements and constructor objects with that source state (ClosureEntryReached), where CountsFit entry holds; under ParametersSpines entry, without ArgumentsReady entry when the kept arguments are laid out as trees of emitted constructor and closure allocations from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero), from every memory reached from the initial memory by emitted closure placements and constructor objects with that source state (ClosureEntryReached), where CountsFit entry holds, and when the source state, the memory and the kept arguments are reached as roots of emitted constructor and closure allocations from the initial ones (ClosureRootsReached entry; every scalar and size_t field of their constructor objects is zero); under ArgumentsReady entry, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached), where CountsFit entry holds; from any other memory, under CountsFit entry, CountsReady entry and EmbeddedClosureHeapRelation caller | initial false | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``CertiLean.Tactic.SplitterCasesTests.splitQ.certified.refines

/--
info: "  spines: at kept arguments laid out from the initial memory (InitialLayout; every scalar and size_t field of their constructor objects is zero), the call runs without ParametersSpines entry when the argument of each spine parameter is the value of one of those trees that is a boxed scalar below 2^32 or a constructor object whose fields at the spine positions, where present, are again such trees (ParametersSpineTrees) (InitialLayout.parametersSpines); at other kept arguments and from any other memory ParametersSpines entry stays a premise of the call"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  return (CertiLeanCertify.initialLines (CertiLeanCertify.claimScope (← Lean.getEnv)
    ``CertiLean.Tactic.SplitterCasesTests.splitQ.certified.refines))[1]!

-- The reached memories of the claim of `splitQ` are `InitialLayout`, with the premises of the
-- first part at any other memory (`ReachedMemories.layout`); `ParametersSpines entry` is a premise
-- of the claim.
/--
info: "InitialLayout | #[ArgumentsReady entry, CountsFit entry, CountsReady entry, EmbeddedClosureHeapRelation caller]"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let some r := CertiLeanCertify.claimReached? (← Lean.getEnv)
      ``CertiLean.Tactic.SplitterCasesTests.splitQ.certified.refines
    | return "no reached memories"
  return s!"{r.predicate} | {r.others}"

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

-- No claim of these modules hides the table of digits that it is about.
run_meta Runtime.DigitTables.check

end CertiLeanTest.Certify.ClaimCoverage
