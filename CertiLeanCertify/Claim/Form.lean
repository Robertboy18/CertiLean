/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim.Binders
import CertiLeanCertify.Claim.Scopes

/-!
# What a claim states

`claimForm?` reads the type of a claim into its premises, domains and scope (`ClaimForm`), one case for each
claim family of `EndToEnd`.
-/

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- What the report states of the claim of a certified function: the premises of its statement
(the plain report's lines `  premise: ...`, the JSON field `premises`), its runtime scope (the
JSON field `level1Scope`) and, for a claim from the memories reached from an initial memory, those
memories with every premise at any other memory (`reachedLines`, `reachedFields`). -/
structure ClaimForm where
  /-- The premises of the claim, as the report names them. -/
  premises : Array String
  /-- The runtime scope of the claim. -/
  scope : String
  /-- The reached memories of the claim and its premises at any other memory, none for a claim
  that is not from the reached memories. -/
  reached? : Option ReachedMemories

/-- Recognize the initializer postconditions which use the same
GraphCalls construction as the graphs over empty and static worlds. -/
def initializedGraph (name : Name) (arguments : Array Expr) : Bool :=
  name == `CertiLean.EndToEnd.StoredGraphRuns ||
      (((initializedClaimHeads true).contains name || name == `CertiLean.EndToEnd.BuilderRun ||
        name == `CertiLean.EndToEnd.OrderedBuilderRun) &&
        arguments.back?.any (fun after =>
      after.isAppOfArity `CertiLean.EndToEnd.AfterCells.graphs 8 ||
      after.isAppOfArity `CertiLean.EndToEnd.AfterCells.closureGraphs 16))

/-- Scope shared by the initialized and uninitialized graph claims. -/
def opaqueGraphScope : String :=
  "The graph also places task snapshots, promises and external objects with uncounted " ++
  "or drop-stopped headers. It covers no scheduler transitions, finalizers or cycles."

/-- What a claim of the counted route from filled once cells states of its function after the
initializers: its premises, its runtime scope, and whether each constructor object is placed there with
all its scalar fields (the switch `scalars`). `head` is the head of the claim and `arguments` are its
arguments. `CountedFilledCellRuns` and `CountedEvaluatedCellRuns` are for a module without closures;
the last argument of `FilledCellRuns` and `EvaluatedCellRuns` is the statement (`EndToEnd.AfterCells`).
`AfterCells.tables` and `AfterCells.built` have no premise, and `AfterCells.closures` has that of a
module that applies closures (`nestedClosuresPremise`). None for another statement and over another base
runtime than that of the counted route. -/
def afterCellsForm? (env : Environment) (head : Name) (arguments : Array Expr) :
    Option (Array String × String × Bool) := do
  let base ← arguments[0]?
  guard (base.find? (·.isConstOf ``CertiLean.EndToEnd.routeBase)).isSome
  let externs := hasExternBase base
  let scalars (head : Name) (arguments : Array Expr) : Bool :=
    (binderIndex? env head `scalars).any fun index => arguments[index]?.any switchOn
  let (form, args) ← afterCellsEntry? head arguments
  let scalars := scalars form args
  if form == ``CertiLean.EndToEnd.AfterCells.closures ||
      form == ``CertiLean.EndToEnd.ReaderAtCodes.applications then
    return (#[nestedClosuresPremise], routeClosuresScope externs, scalars)
  return (#[], routeScope externs, scalars)

/-- A split body cannot partially apply a function itself. Its callback premise covers
every supplied closure, at the depth of the claim. -/
private def suffixCallbacks : String :=
  "RouteForeignClosuresAt calls (at each program code map satisfying CodePointers, every \
    callback at the chosen depth runs a function of the same C file, returns an object and \
    preserves the caller's locals and memory premises)"

/--
The premises and the runtime scope of a claim whose statement is `type`, read from the head of the
statement after its leading binders, never from the fragment or a route's name, and none for a
head that certify does not classify (the report then says the claim is unclassified, never that
it has no premises). An entry is `head: premises; scope`, where `entry` names a premise of the
entry state of the call and `caller` one of the caller world, and `<runtime>` is the runtime
interface of the statement (`every runtime interface` when the theorem binds it,
`EndToEnd.dispatcher` at `dispatcher program`, else `runtime <head>`):
- `Refines`: none (its contract on the source primitives has a proved instance: the fragment
  contracts by `Fragment.contract_literalPrimitives`, the byte laws `ByteTagSound` at the source
  model by `Source.Model.prims_byteTagSound`); every runtime interface. `ObjectRefines`: none;
  `IsScalarRuntimeLayer.extend without lean_is_scalar`.
- `CallRefines`, `ModuleCallRefines`: none; `EndToEnd.dispatcher`. `ModuleCallRefinesAt`,
  `Header.Inline.Computes`: none; `<runtime>`.
- `EntryCountedRefines`, `ModuleEntryCountedRefines`: `CountsReady entry` (the m_rc word of every
  object of the source heap encodes its count, `Heap.CountsReady 0`); `EndToEnd.dispatcher`.
  `ModuleEntryCountedRefinesAt`, `ModuleEntryCountedRefinesWith`: the same; `<runtime>`.
- `EntryCountedInitialRuns`, `ModuleEntryCountedInitialRunsWith` (a counted claim from the initial
  memory and the empty source heap): `empty source heap at the entry` (an object argument is then
  an address with no object); `EndToEnd.dispatcher`, respectively `<runtime>`, then `, from the
  initial memory and the empty source heap`. `ScalarEntry declaration claim` (every parameter has
  a scalar type, so the empty source heap restricts no argument) at such a claim: none; the scope
  of `claim`. The same at a claim of the contract route with drops from the initial memory and the
  empty source heap: `CountedDropsModuleInitialRuns`, `HeaderCountedDropsModuleInitialRuns`,
  `CountedDropsNatArithModuleInitialRuns`, `HeaderCountedDropsNatArithModuleInitialRuns`,
  `CountedDropsNatCallModuleInitialRuns`, `CountedDropsNatIntArithModuleInitialRuns` and
  `CountedDropsNatCallIntArithModuleInitialRuns`, at the scope of the claim from every caller
  below, then `, from the initial memory and the empty source heap`.
- `EntryCountedStaticInitialRuns`, `ModuleEntryCountedStaticInitialRunsWith` (a counted claim from
  the initial memory and the source heap of the statics of a table): at a table with no entries the
  claim from the empty source heap, with its premise and scope; otherwise `source heap = the
  statics of the table at the entry` (an object argument is then the address of a static of the
  table); `EndToEnd.dispatcher`, respectively `<runtime>`, then `, from the initial memory and the
  source heap of the statics of the table`.
- `PlacedRuns`: no caller premise at counted placements, including opaque objects with count
  stores. Other memories require `CountsReady entry`.
- `CountedReachedRuns` at a runtime map `runtime` and a premise `pre` on the arguments (a counted
  claim from every memory reached from the initial memory by emitted closure placements and
  constructor objects): none at
  `fun _ _ => True`, `countedBigArguments caller arguments` at `countedBigArguments P name` (a
  claim of a module with checked drops), `countedBigArgumentsAt marks caller arguments` at
  `countedBigArgumentsAt P marks name` (the same with reads of the `Array` table), `SourceReps caller
  arguments` at `Runtime.SourceReps types` (each of these claims when the body drops or passes only
  parameters of source type `Nat` or `Int`), `DeepParams caller
  arguments` at `deepSetsArguments P deep name` (a claim of a module with projected parameter
  fields), `ParametersShaped entry` (none at the empty shape context), `ParametersRepresent entry`
  or `ParametersOfTypes entry` at a premise of that head on the source heap (a shaped counted
  claim), none at `ArgumentsRepresent` (a claim `m_assumed` under the stated
  assumption that the arguments represent Lean values of the parameter types, which the report
  lists in `assumptions`, `Tactic.Certify.Assumed.add?`); at a constant map `fun _ _ => r` (a
  counted claim at the runtime `r`) `<runtime>` of `r`, otherwise (a counted contract claim or a
  claim with checked drops at the runtime of the ghost of the caller's world and heap) the scope
  of the counted contract claim at `runtime` (`contractReachedScope?`); then
  `countedReachedScope`, at the runtime
  `contractArrayRuntimeOver base` followed by ` and ` and `readPremise`, in the model
  `releasedPrimitives arrays` by `releasedPremises arrays`, and in a model without the calls of the
  `Array` table by its own name (the counted route) by `routeTiePremise`, at `routeScope`, with the
  contracts of the tables at a base `externBase` (`hasExternBase`). A runtime map or a
  premise of no such form is unclassified. `ScalarEntry declaration claim` at the same claim from
  the initial memory of the program (`CountedReachedInitialRuns`, with the same arguments): the
  premises of `pre`; the scope of `runtime` then `, from the initial memory and the empty source
  heap`.
- `CountedStaticReachedRuns` at a runtime map `runtime`, a caller premise `warm` and a premise `pre`
  on the arguments (a claim of a module with checked drops and reads of a table of statics or once
  cells from every memory reached from an initial world with statics): the conjuncts of `warm`
  (`warmPremises`; `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller` at
  `Closing.TablesWarm`), then `countedBigArguments caller arguments` at `countedBigArguments P
  name`, `SourceReps caller arguments` at `Runtime.SourceReps types` or `countedBigArgumentsAt marks
  caller arguments` at `countedBigArgumentsAt P marks name`, nothing at the premise `True`
  (`CountedStaticReachedRuns.of_repsNil`) and at the assumption `ArgumentsRepresent`
  (`Tactic.Certify.Assumed.add?`), `ParametersShaped entry` at `ParametersShaped shapes` (none
  at the empty shape context; the shaped members of a module with once reads,
  `ContractOnceShapedModuleCallRefinesOver.staticReachedRuns`); the scope of the counted contract
  claim at `runtime` (`contractReachedScope?`) then `staticReachedScope`; at the runtime
  `contractArrayRuntimeOver base` (the counted route) `routeScope`, with `routeTiePremise` too at any
  other memory. A runtime map or a premise of no such form is unclassified.
  `CountedStaticReachedRunsAt` (that claim at one code map, with no premise on the arguments and a
  caller premise on the source state too, for a module of the counted route that builds or applies
  closures or reads scalar fields): the same, with `scalarsPremise` at `ScalarsFilled` and with
  `routeClosuresScope` at the runtime of nested applications (`nestedRouteBase`), which is the
  runtime of a module that applies closures.
  At the caller premise `AtComplete program codes warm`: the conjuncts of `warm`, and
  `completeReachedScopeUnder` in place of `staticReachedScope`.
- `CountedClosedCellRuns` and `CountedNestedCellRuns` at a runtime map `runtime` and a premise `pre`
  on the arguments, the last one (that claim at a memory reached from an initial world with statics
  by the stores of the once cells, where the tables are warm at the values the initializers of the
  cells return, those that read cells included): the premises of
  `pre` as for `CountedStaticReachedRuns`, and no caller premise; the scope of the counted
  contract claim at `runtime` (`contractReachedScope?`) then `cellsReachedScope`, and for
  `CountedNestedCellRuns` then the scopes of the runtimes of the initializers at its runtime map
  `initRuntime`, the third argument (`initializersScope?`).
- `CountedFilledCellRuns` and `FilledCellRuns` over the base runtime of the counted route (the claim
  `f.certified.refines_initial_cells` of that route, for all terminating source runs of the
  initializers of its once cells): the premises of `afterCellsForm?`, none but for a module that
  applies closures; its scope then `filledCellsScope`, which names the
  steps from the filled memory when the claim is at `scalars = true`. The runs of the
  initializers are a hypothesis of another kind than a premise on the caller, so the report has them
  in a field of their own, `initializersRun`, with the cells (`initializersRun`).
- `StaticModuleRunsAt` over the base runtime of the counted route or that of nested applications
  (the claim `f.certified.refines_initial_statics` of that route, for a module that reads closed
  terms and no once cell): no premise; `routeScope`, or `routeClosuresScope` at the runtime of
  nested applications (`nestedRouteBase`), then `staticObjectsScope`.
- `CountedEvaluatedCellRuns` and `EvaluatedCellRuns` (the same claim with one source run of the
  initializers, which certify evaluates): the same premises and no such hypothesis; the same scope
  then `evaluatedCellsScope`.
- `ShapedCallRefines`, `ShapedModuleCallRefines`: `ParametersShaped entry`;
  `FieldShapedCallRefines` also `ParametersClaimed entry`; `CountedShapedCallRefines`,
  `CountedShapedModuleCallRefines` also `CountsReady entry`; `ScalarShapedCallRefines` also
  `ParametersClaimed entry` and `ScalarHeapReady caller` (the caller memory relates the scalar
  and `size_t` areas of every constructor object of the source heap);
  `CountedScalarShapedCallRefines`, `CountedScalarShapedModuleCallRefines` also `CountsReady entry`
  and `ScalarHeapReady caller`; `CountedScalarShapedStaticReachedAt` (those claims from the
  memories reached from an initial world with statics, `f.certified.refines_reached`): those but
  `CountsReady entry`, then `staticReachedScope` after `<runtime>`;
  `ScalarShapedCallRefinesWith` the same as `ScalarShapedCallRefines`, and at `counted = true`
  also `CountsReady caller`; `<runtime>`. On these heads, their typed forms below and the contract
  heads with a shape context, the empty shape context `fun _ => none` has no
  `ParametersShaped entry` and the empty claim context `fun _ => []` no `ParametersClaimed entry`
  (`emptyContext`): every argument list meets them.
- `TypedModuleCallRefines` (the typed claim of the shaped route): `ParametersRepresent entry`, at
  every type context: the theorems that certify proves with the claim show that the layouts of a
  local cover the tags of its type, but no theorem shows that they are the layouts (the field
  counts included) that Lean's code generator gives the values of that type, so the premise is
  never dropped; `<runtime>`. `CountedTypedCallRefines`, `CountedTypedModuleCallRefines` (the typed claims of
  the counted shaped route): the same, and `CountsReady entry`. `FieldTypedCallRefines`: the same,
  and `ParametersClaimed entry`; `ScalarTypedCallRefinesWith`: the same, `ParametersClaimed entry`,
  `ScalarHeapReady caller` and, at `counted = true`, `CountsReady caller`.
- `TableTypedModuleCallRefines` (the typed claim of the shaped route over a type table):
  `ParametersOfTypes entry`, at every type table: no theorem shows that the table and the type
  indices of the parameters give exactly the values that Lean's code generator makes of the
  parameters' types (the recursive fields included), so the premise is never dropped;
  `<runtime>`. `CountedTableTypedCallRefines`, `CountedTableTypedModuleCallRefines`: the same, and
  `CountsReady entry`.
- `ArgumentsModuleCallRefines` (those two typed claims under the stated assumption
  `ArgumentsRepresent`, `f.certified.typed_assumed`): none; `<runtime>`.
- `ModuleCallUnder` for every predicate: the same call with no representation
  assumption. A fixed predicate is not classified by this rule.
- `ArgumentsArrayRuns` (the claims of the array route under the stated assumption
  `ArgumentObjectsRepresented`, `f.certified.refines_assumed`): none; the scope of its base runtime
  then `argumentsArrayScope`; unclassified at another runtime than `arrayRuntime` and
  `headerArrayRuntime`.
- `ArgumentsCountedRefines`: `ArgumentsReady entry`, `CountsReady entry`; `<runtime> from callers
  whose arguments are ArgumentsReady and whose memory is CountsReady at the headroom: saturated
  objects and single-threaded constructors only, one thread`. `TaggedArgumentsCountedRefines` (a
  body of object `cases`): also `ConstructorsTagged entry` (every local and every object field of
  a constructor object of the entered frame holds a constructor value) and
  `ObjectTagDiscriminant arguments`; the same scope, of constructor values in such a frame.
  `ArgumentsCountedStaticReachedAt` and `TaggedArgumentsCountedStaticReachedAt` (the same claims
  from the memories reached from an initial world with statics, `f.certified.refines_reached`):
  those but `CountsReady entry`; the same scope without the counts of the caller memory, then
  `staticReachedScope`.
- `StaticsCountedRefines`: `StaticValues.PlacedAt caller` (unless the table of statics has no
  entries) and `OnceStatics.Warm caller` (unless the table of once cells has none), the conjuncts
  of its caller premise, then `CountedArgumentsReady entry`, `Persistent statics entry` (the value
  of every static and every once cell is persistent), `CountsReady entry`; `<runtime>`.
  `TaggedStaticsCountedRefines` (a body of object `cases`): also
  `ConstructorsTagged entry` and `ObjectTagDiscriminant arguments`.
  `StaticsCountedStaticReachedAt` and `TaggedStaticsCountedStaticReachedAt` (the counted statics
  claims from the memories reached from an initial world with statics,
  `f.certified.refines_reached`): those of `StaticsCountedRefines` and `TaggedStaticsCountedRefines`
  but `CountsReady entry`; `<runtime>` then `staticReachedScope`.
- `ModuleEntryClosureCountedRefinesWith`: `CountsReady entry`,
  `EmbeddedClosureHeapRelation caller` (the caller memory relates every closure object to its
  block, `ClosureCountedCallRun`); `ModuleEntryClosureOwnedRefines` also, first,
  `ArgumentsReady entry` (at the kept parameters) and `CountsFit entry`; `<runtime>`.
  `ModuleEntryClosureSpinesRefines`: those of `ModuleEntryClosureOwnedRefines` and, after
  `CountsFit entry`, `ParametersSpines entry` (the argument of each parameter with spine
  positions is a spine value at them); `<runtime>`. `ModuleEntryClosureSpinesRefinesTo` (the
  same run, back to a memory with the counts and the closure blocks): the same premises.
  `ModuleEntryClosureContractsRefines` (for
  every entry world and entry heap, at the runtime with the contracts of the slow paths): those
  of `ModuleEntryClosureSpinesRefines` and, last, `MpzTied caller` (the caller world is tied to
  the ghost of the entry world and heap); `<runtime>`.
  `ModuleEntryClosureContractsReachedRefines` (that claim, and the same run from every reached
  memory at the runtime of the ghost of its world and heap,
  `ModuleEntryClosureContractsRefines.reachedRefines`): `ArgumentsReady entry` and
  `ParametersSpines entry`; `<runtime>`, then `closureContractsReachedScope`.
  `ModuleEntryClosureContractsLayoutRefines` (that claim, and the same run at kept arguments laid
  out from the initial memory, `ModuleEntryClosureContractsReachedRefines.layoutRefines`): those
  of that claim without `ArgumentsReady entry`, which `InitialLayout.argumentsReady` proves there,
  and without `ParametersSpines entry` when the spine list is empty (`emptyList`; at `[]` it holds
  of all arguments, `ModuleEntryClosureContractsLayoutRefines.nilRun`); `<runtime>`, then
  `closureContractsLayoutScope`, which the report prints as the reached memories `InitialLayout`
  (`ReachedMemories.layout` with `MpzTied caller`), and the conditions of the first part at any
  other memory. With spines, `ParametersSpines entry` stays a premise: the run at the initial
  layout takes instead the hypothesis that the arguments of the spine parameters are spine trees
  of the layout (`ParametersSpineTrees`, from which `InitialLayout.parametersSpines` gives
  `ParametersSpines entry`), a condition on the arguments that the certificate does not prove;
  the scope is then `closureContractsSpinesLayoutScope`.
  `ModuleEntryClosureOwnedInitialRefines` (the run from every memory with the counts and the
  closure blocks back to one, and the initial memory of the program has a source state with both):
  those of `ModuleEntryClosureOwnedRefines`, as the caller still needs the counts and the closure
  blocks; `<runtime>`, then `closureInitialScope`, which names the witness that these conditions
  hold at the initial memory (at an empty source heap: it is no call with closure arguments placed
  in the initial memory).
  `ModuleEntryClosureSpinesInitialRefines` (the same for `ModuleEntryClosureSpinesRefinesTo`):
  those of `ModuleEntryClosureSpinesRefines`; the same scope.
  `ModuleEntryClosureCountedInitialRefines` (the same for a body without owned releases): those of
  `ModuleEntryClosureCountedRefinesWith`; the same scope.
  `ModuleEntryClosureOwnedReachedRefines`, `ModuleEntryClosureSpinesReachedRefines` and
  `ModuleEntryClosureCountedReachedRefines` (the initial claim, and the same run from every memory
  reached from the initial memory by emitted closure placements and constructor objects,
  `ClosureEntryReached`, where a
  theorem gives the counts and the closure blocks, `ClosureReachedRun.of_callRun`): those of the
  initial claim without `CountsReady entry` and `EmbeddedClosureHeapRelation caller`, and for the
  owned and spine forms without `CountsFit entry` (`ClosureEntryReached.countsFit`);
  `<runtime>`, then `closureReachedScope` (counted) or `closureReachedFitScope` (owned, spines),
  which names the memories of the run and keeps the conditions at any other memory.
  `ModuleEntryClosureOwnedUnkeptRefines` and `ModuleEntryClosureSpinesUnkeptRefines` (the owned
  and spine forms for a function that keeps no parameter,
  `ModuleEntryClosureOwnedReachedRefines.unkept`): those of the reached claim without
  `ArgumentsReady entry`; `<runtime>`, then `closureUnkeptScope`.
  `ModuleEntryClosureOwnedRootsRefines` and `ModuleEntryClosureSpinesRootsRefines` (the owned
  and spine forms for a function that keeps a parameter,
  `ModuleEntryClosureOwnedReachedRefines.rootsRefines`): those of the reached claim without
  `ArgumentsReady entry`, which its last part proves for kept arguments laid out from the initial
  memory (`InitialLayout.argumentsReady`); `<runtime>`, then `closureRootsScope`, with the run
  from kept arguments laid out by emitted allocations from the initial memory, which the report
  prints as the reached memories `InitialLayout` (`ReachedMemories.layout`), and the conditions of
  the first part, the claim of `ModuleEntryClosureOwnedReachedRefines`, at any other memory; the
  spine form with the premise `ParametersSpines entry`: its run at the initial layout takes instead
  the hypothesis that the arguments of the spine parameters are spine trees of the layout
  (`ParametersSpineTrees`, from which `InitialLayout.parametersSpines` gives
  `ParametersSpines entry`), a condition on the arguments that the certificate does not prove,
  with the scope `closureSpinesRootsScope`.
- `Closing.Replicated.Runs` requires no caller resources. It runs the array, record and
  forwarding initializers and publishes each result before invoking the warm reader.
- `Closing.TaggedPublication.Runs` checks two initializers and their publication stores from
  the initial memory of the program before invoking the warm reader.
- `Closing.StaticPublication` has no caller premises. It supplies the warm reader after
  running its initializer on the initial memory and storing the returned static pointer.
  The source treats the static as opaque. The three publication stores exclude lock acquisition.
- `GroundCallRefines`: `GroundStatics.Placed caller`; `StaticCallRefines`:
  `StaticValues.Placed caller`; `StaticCallRefinesAt`: `StaticValues.PlacedAt caller` (the global
  of each static holds a value of the IR type of the signature of its name); `OnceCallRefines`:
  `OnceStatics.Warm caller`; `OnceNestedCellRuns` (the claim `f.certified.refines_initial_cells`
  of the once route, from the initial memory with the values of the cells stored, whose
  initializers read other once cells, each run by its own claim): none; `<dispatcher>, from the
  initial memory with each once cell holding the value its initializer computes from the cells it
  reads`, then the scopes of the runtimes of the initializers at its runtime map `initRuntime`,
  the third argument (`initializersScope?`); `OnceInitialRefines` with no binder (the claim
  `f.certified.refines_initial_closed` of the once route, from the initial memory of the program,
  where the once cells read are cold or warm, at the stored values of its closed terms): none;
  `EndToEnd.onceColdDispatcher, from the initial memory of the program` (with binders, the claim
  `refines_initial` under the premises of its reads, which `claimOnceInitial?` reports: not
  classified); `OnceInitialRefinesAt` with no binder (the claim
  `f.certified.refines_initial_nested` of the once route, whose initializers read other once
  cells): none; `EndToEnd.onceColdDispatcherAt, from the initial memory of the program`;
  `OnceObjectInitialRefines` with no binder (the claim `f.certified.refines_initial_closed` of the
  once route at an object once read, from the initial memory of the program, at every stored
  object of the IR type of the read): none; `EndToEnd.onceColdDispatcher, from the initial memory
  of the program`; `OnceObjectNestedRefines` with no binder at a literal depth: the stored
  values at the declared cells are objects of their IR types. The run at `onceColdDispatcherAt`
  matches a terminating source run at the declared depth, not an unconditional return;
  `OnceObjectScalarRefines` with no binder at a literal depth (the claim
  `f.certified.refines_initial_nested` of an object once read whose initializers box a scalar once
  read): the stored values at the declared object cells are objects of their IR types; the same
  scope at the fixed stored values of the claim at its scalar cells;
  `OnceCellsCallRefinesWarm` (the claim `f.certified.refines_static_closed` of the once route at an
  object once read of a closed term whose initializer reads ground statics, with the cell cold or
  warm): the conjuncts of its caller premise (`warmPremises`, `StaticValues.Placed caller`), then
  its binders on the stored value `value c` of the closed term `c` (its IR type `τ`, an object)
  and on the values of the statics (each a tagged scalar, under another name than that of the
  initializer); `EndToEnd.onceColdDispatcher, with the once cell read cold or warm`;
  `WarmCallRefines`: the conjuncts of its caller premise
  (`warmPremises`); `WarmCountedRefines` (a body with nonpersistent increments): these and
  `CountsReady entry`; all `EndToEnd.dispatcher`. `WarmCountedRefinesAt`: those of
  `WarmCountedRefines`; `<runtime>`. `WarmCountedStaticReachedAt` (the counted warm claim from
  the memories reached from an initial world with statics, `f.certified.refines_reached`): those of
  `WarmCallRefines`; `<runtime>` then `staticReachedScope`. `Closing.WarmModuleCallRefinesAt`: the
  conjuncts
  of its premise `warm` (`warmPremises`; `StaticValues.PlacedAt caller` and
  `OnceStatics.Warm caller` at `Closing.TablesWarm`); `<runtime>`.
  `Closing.WarmModuleCountedRefinesAt`: those of `Closing.WarmModuleCallRefinesAt` and
  `CountsReady entry`; `<runtime>`. `Closing.WarmModuleCountedStaticReachedAt` (the counted module
  claim from the memories reached from an initial world with statics,
  `f.certified.refines_reached`): those of `Closing.WarmModuleCallRefinesAt`; `<runtime>` then
  `staticReachedScope`. `Closing.WarmModuleValueInitialRuns` (the claim of
  `Closing.WarmModuleCallRefinesAt` with no once cell, from the initial memory and the initial
  source state with the objects of the statics): none; `<runtime>, from the initial memory and the
  initial source state`. The counted form `Closing.WarmModuleCountedInitialRuns` supplies the
  initial source heap of checked closure statics with only boxed scalar captures and has no caller
  premises. `Closing.WarmModuleClosedCellRuns` (the claim of
  `Closing.WarmModuleCallRefinesAt` with scalar once cells, from the initial memory with the
  value of each cell stored, paired with `OnceInitRefines` of its initializer): none; `<runtime>,
  from the initial memory and the initial source state with each once cell holding the value its
  initializer returns`.
- `GroundInitialRefines`, `GroundStringInitialRefines`, `GroundStringInitialRuns`,
  `GroundConstructorInitialRefines`, `GroundConstructorInitialRuns`,
  `GroundValueConstructorInitialRuns`: none (they prove the placement); `EndToEnd.dispatcher at
  the initial memory`.
- `GroundCallerRefines`: the same ground reader after caller allocations. Its initial
  placement is proved, and all the program's original blocks must be preserved.
- `ContractCallRefines`, `ContractModuleCallRefines`: none; `ContractOnceCallRefines`,
  `ContractOnceModuleCallRefines`: `OnceStatics.Warm caller`; `ContractTablesModuleCallRefines`:
  `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller` (`Closing.TablesWarm`);
  `ContractTablesValueInitialRuns` (the same with no once cell, from the initial memory and the
  initial source state with the objects of the statics): none, with the contract scope followed by
  `, from the initial memory and the initial source state`; `ContractOnceClosedCellRuns` (the
  claim of `ContractOnceModuleCallRefines` or `IntArithOnceModuleCallRefines` from the initial
  memory with the value of each once cell stored, paired with `OnceInitRefines` of its
  initializer): none, with the scope of its base runtime (the contract scope over
  `EndToEnd.dispatcher`, `intArithScope` over the `Int` arithmetic runtime of it, else the runtime
  text of the base) followed by `, from the initial memory and the initial source state with each
  once cell holding the value its initializer returns`; `ContractOnceClosedCellRunsAt` (the same
  run, paired with `OnceInitRefinesAt` of each initializer at the runtime interfaces of the
  claim): the same, followed by ` at the runtime interfaces of the claim`;
  `CountedContractCallRefines` and its module form `CountedContractModuleCallRefines`:
  `CountsReady entry` (at the caller's own world the
  tie of its premise `WithCounts 0 (MpzTied ...)` holds, `MpzGhost.withCounts_withWord`);
  `CountedDropsModuleCallRefines`: `CountsReady entry` and `countedBigArguments caller arguments`
  (every heap argument at a parameter that the body drops or passes to a call of the module is a
  big number); `CountedDropsTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; `CountedMarkedTablesModuleCallRefines`: those premises
  with `countedBigArgumentsAt marks caller arguments`, big arguments at the marked positions only,
  for `countedBigArguments caller arguments`; `DeepSetsModuleCallRefines`: `CountsReady entry` and `DeepParams caller arguments`
  (every heap argument at a parameter of depth `0` in the claim's lists is a big number, and at a
  parameter of depth `k + 1` a constructor object whose heap fields have depth `k`); all
  `EndToEnd.dispatcher with the assumed big-number contracts`.
  `ContractCallRefinesTied`, `ContractModuleCallRefinesTied`: none; the same at
  `dispatcher program`, else `statement <head> at <runtime>`.
- `HeaderContractCallRefines`, `HeaderContractModuleCallRefines`: none;
  `HeaderContractOnceCallRefines`, `HeaderContractOnceModuleCallRefines`: `OnceStatics.Warm caller`;
  `HeaderContractOnceShapedModuleCallRefines` (the same module with members that have an object
  `cases` on a parameter): `ParametersShaped entry` (none at the empty shape context),
  `CountsReady caller` and `MpzTied caller` (its run is a `ClightCallRunAtWarm` at `WithCounts 0`
  of the tie, from every caller world that extends the entry world: the counts and the tie are
  both caller premises at every context and table), `OnceStatics.Warm caller` (none at a table of
  once cells with no cell, `OnceStatics.warm_nil`);
  `HeaderCountedContractModuleCallRefines`: `CountsReady entry`;
  `HeaderCountedDropsModuleCallRefines`: `CountsReady entry` and
  `countedBigArguments caller arguments`; `HeaderDeepSetsModuleCallRefines`: `CountsReady entry` and
  `DeepParams caller arguments`; `CoveredContractCallRefines`:
  `CoveredFact entry` (the owned parameters are covered), `CountsReady caller`, its room for a
  new object `1 + (headroom + budget) < 2 ^ 31`, `MpzTied caller`
  (the ghost of the entry world and heap ties the caller memory);
  `HeaderContractShapedCallRefines` (a body with self calls in tail position) and its module form
  `HeaderContractShapedModuleCallRefines` (a wrapper of a join body with comparison calls):
  `ParametersShaped entry`, `CountsReady caller`, `MpzTied caller`;
  `HeaderContractScalarShapedCallRefines` (a join body with comparison calls and scalar field
  reads): the same, then `ScalarHeapReady caller`;
  `HeaderContractMemberCallRefines` (a join body with comparison calls and calls of members of
  its module, and those members): `ParametersShaped entry`, `ParametersClaimed entry` unless its
  claim context (at 2) is empty, `CountsReady caller`, `MpzTied caller`, `ScalarHeapReady caller`;
  `HeaderContractWarmShapedCallRefines` (a shaped body that reads ground statics or once cells):
  the same, then `StaticValues.PlacedAt caller` unless its statics (at 4) are `[]` and
  `OnceStatics.Warm caller` unless its cells (at 5) are `[]`;
  `HeaderWarmShapedStaticInitialRuns` (that body at ground statics and no once cell, from the
  initial memory of the program): `ParametersShaped entry` unless its shape context (at 5) is
  empty, with `, from the initial memory of the program` after the scope;
  `HeaderContractTypedCallRefines` (its typed claim): `ParametersOfTypes entry` (at every type
  table, as for `TableTypedModuleCallRefines`), `CountsReady caller`, `MpzTied caller`; all
  `generated-main data runtime with the assumed big-number contracts`.
- `NatArithCallRefines`: none; `NatArithOnceModuleCallRefines`: `OnceStatics.Warm caller`;
  `CountedNatArithCallRefines` and its module form `CountedNatArithModuleCallRefines`:
  `CountsReady entry`; `Closing.Input.CountedDropsNatArithModuleCallRefines`: `CountsReady entry`
  and `countedBigArguments caller arguments`; `DeepSetsNatArithModuleCallRefines`:
  `CountsReady entry` and `DeepParams caller arguments`;
  `CountedDropsNatArithTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; all
  `natArithScope`. `Closing.Input.CountedDropsNatCallModuleCallRefines` (with the calls of the
  table of the exported `Nat` runtime functions): `CountsReady entry` and
  `countedBigArguments caller arguments`; `natArithCallScope`. `HeaderNatArithCallRefines`: none;
  `HeaderNatArithOnceModuleCallRefines`: `OnceStatics.Warm caller`;
  `HeaderNatArithShapedCallRefines` (a join body with Nat arithmetic calls) and its module form
  `HeaderNatArithShapedModuleCallRefines` (a wrapper of such a body): `ParametersShaped
  entry` (none at the empty shape context), `CountsReady caller`, `MpzTied caller`;
  `HeaderNatArithScalarShapedCallRefines` (a join body with Nat arithmetic calls and scalar field
  reads): the same, then `ScalarHeapReady caller`;
  `HeaderCountedNatArithModuleCallRefines`: `CountsReady entry`;
  `HeaderCountedDropsNatArithModuleCallRefines`: `CountsReady entry` and
  `countedBigArguments caller arguments`; `HeaderCountedDropsNatArithScalarCallRefines` (with
  field reads in front): the same, then `ScalarHeapReady caller`;
  `HeaderDeepSetsNatArithModuleCallRefines`:
  `CountsReady entry` and `DeepParams caller arguments`; all
  `headerNatArithScope`.
  `CountedNatArithOnceModuleCallRefines` (`natArithScope`) and
  `HeaderCountedNatArithOnceModuleCallRefines` (`headerNatArithScope`): `OnceStatics.Warm caller`
  and `CountsReady entry`.
- `IntArithCallRefines`, `IntArithModuleCallRefines`: none; `IntArithOnceCallRefines`,
  `IntArithOnceModuleCallRefines`: `OnceStatics.Warm caller`; `CountedIntArithCallRefines`:
  `CountsReady entry`; `Closing.Input.CountedDropsIntArithModuleCallRefines`: `CountsReady entry`
  and `countedBigArguments caller arguments`; `CountedDropsIntArithTablesModuleCallRefines`:
  `StaticValues.PlacedAt caller`, `OnceStatics.Warm caller` (`Closing.TablesWarm`),
  `CountsReady entry` and `countedBigArguments caller arguments`; all `intArithScope`.
  `HeaderIntArithCallRefines`: none; `HeaderIntArithOnceCallRefines`: `OnceStatics.Warm caller`;
  `HeaderCountedDropsIntArithTablesModuleCallRefines`: the premises of
  `CountedDropsIntArithTablesModuleCallRefines`; all `headerIntArithScope`.
  `CountedMarkedIntArithTablesModuleCallRefines` (`intArithScope`) and
  `HeaderCountedMarkedIntArithTablesModuleCallRefines` (`headerIntArithScope`): those premises
  with `countedBigArgumentsAt marks caller arguments`, big arguments at the marked positions
  only, for `countedBigArguments caller arguments`.
  `CountedNatAbsCallRefines`: `CountsReady entry`;
  `CountedDropsNatAbsTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; both `natAbsScope`.
  `CountedDropsNatArithNatAbsTablesModuleCallRefines`: the premises of
  `CountedDropsNatAbsTablesModuleCallRefines`; `natArithNatAbsScope`.
  `CountedDropsNatIntArithTablesModuleCallRefines`: the premises of
  `CountedDropsNatAbsTablesModuleCallRefines`; `natIntArithScope`.
  `Closing.Input.CountedDropsNatIntArithModuleCallRefines` (`natIntArithScope`) and
  `Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` (with the calls of the table of the
  exported `Nat` runtime functions, `natCallIntArithScope`): `CountsReady entry` and
  `countedBigArguments caller arguments`.
- `ArrayCallRefines`: `gatedArrayPremises` (the caller world ties its array objects to memory,
  its string objects in a program that defines a `String` or `Thunk` extern and its forced thunk
  objects in a program that defines `lean_thunk_get_own`, at the entry and to the return);
  `gatedArrayScope`. `ArrayCallRefinesAt`: the same; `<runtime>, ` then `gatedTieScope`.
  `CountedArrayCallRefines`: `gatedArrayPremises` and `CountsReady caller` (the heap of the
  caller world encodes its counts); `gatedArrayScope`. The module forms `ArrayModuleCallRefines`,
  `CountedArrayModuleCallRefines` and `ArrayModuleCallRefinesAt`: the same as the claims of one
  body. `ArrayContractCallRefines` (the contract route at the reads of the table): `arrayPremises`
  (as for `ContractCallRefines`, the tie `MpzTied` of its ghost is no premise);
  `contractArrayScope`. `HeaderArrayContractCallRefines` (the same at the inline-closure header):
  `arrayPremises`; `headerContractArrayScope`. `CountedContractArrayModuleCallRefines` (the contract
  module route with checked drops at the reads of the table): `CountsReady entry`,
  `countedBigArgumentsAt marks caller arguments` and `readPremise`; `contractArrayScope`.
  `HeaderCountedContractArrayModuleCallRefines` (the same at the inline-closure header): those
  premises; `headerContractArrayScope`. `ReleasedModuleCallRefines` (the contract module route with
  releases of owned objects of any kind): `CountsReady entry` and `releasedPremises` at its flag,
  and no premise on the arguments; `contractArrayScope`. `HeaderReleasedModuleCallRefines` (the
  same at the inline-closure header): those premises; `headerContractArrayScope`.
  `HeaderRouteModuleCallRefines` (the counted route at the inline-closure header): `CountsReady
  entry` and `routePremises` at its switches, and no premise on the arguments; `routeScope` at its
  switch `externs`, as for the next three claims. Its switch `smallTags` is no premise: the report
  states it as a domain (`defaultArmDomains`).
  `HeaderRouteTablesModuleCallRefines` (the same with closed terms): `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`) and those premises; `routeScope`.
  `HeaderRouteBuiltModuleCallRefines` (the same for a module that builds closures and applies none):
  those premises; `routeScope`. `HeaderRouteClosuresModuleCallRefines` (for a module that applies
  closures): those premises and `nestedClosuresPremise`; `routeClosuresScope`. The claims at
  statics: `ArrayGroundCallRefines`:
  `arrayPremises` and `GroundStatics.Placed caller`; `ArrayStaticCallRefines`: `arrayPremises` and
  `StaticValues.PlacedAt caller`, and the same for its module form `ArrayStaticModuleCallRefines`;
  `CountedArrayStaticModuleCallRefines` (that module form with count steps): those and
  `CountsReady caller`; all four `arrayScope`. `ArrayGroundStringInitialRuns` (from the
  initial memory of the program, whose world places the statics with the values of their strings,
  and the initial source state) and `ArrayGroundValueInitialRuns` (the same with the string or the
  constructor object of each static): no premise, since neither has a premise about the caller
  world (each is a call refinement from that world for the terminating source runs of the body
  from typed arguments, not the startup of the program); `arrayScope` then `, from the initial
  memory and the initial source state`. The restrictions of the
  source steps of the `Array` calls, such as `Array.push` only in place, are not premises: the
  report states them as domains (`arrayDomains`).
- `NatCallRefines`, `NatModuleCallRefines`: none (the MPZ tie at every ghost of the route is in
  the scope); `natCallScope`.
- `ByteArrayCallRefines`, `ByteArrayModuleCallRefines`: none (the MPZ tie at every ghost of the
  route and the byte array tie are in the scope); `byteArrayCallScope`.
- `Source.Claim.TotalCorrect` (the total correctness certificate of a header row): none;
  `statement CertiLean.Source.Claim.TotalCorrect`, the transition system of its statement.
- `ToClight.GroundRefines` (a simple ground declaration, `groundVerdict?`) and
  `Closing.GroundClaim` (one whose value has closures: `GroundRefines` at every `globals` and the
  agreement of the globals of every input with the closure functions): none; `groundRefinesScope`.
- the claim of the covered route (`coveredPremises?`): `ImageUnshared entry` (owned arguments share
  no object), and `TaggedBelow32 entry` too for `CoveredCasesEntryRefines` (boxed scalars among the
  arguments and the object fields of their image below `2 ^ 32`), and these and
  `ObjectShape.Holds layoutsOf entry` for `CoveredJoinsEntryRefines` (the arguments at the
  parameters that `layoutsOf` gives layouts are tagged values below `2 ^ 32` or constructor
  objects of them) and `ObjectShape.Holds fieldLayoutsOf entry` when the claim names field
  layouts (`claimsFieldLayouts`), for `CoveredJoinsEntryRefines` and
  `CoveredScalarJoinsEntryRefines` (whose conclusion also relates the scalar fields of the source
  heap to the placed memory at the entry); for
  `CoveredEntryRefinesWarm`
  and `CoveredEntryRefinesWarmFrom`, the claims of the covered read route, after its typing hypothesis, `ImageUnshared entry` and the
  conjuncts of its caller premise (`StaticValues.PlacedAt caller` and `OnceStatics.Warm caller`
  at `Closing.TablesWarm`); `coveredScope`, and `coveredFromScope` for
  `CoveredEntryRefinesWarmFrom`. For `ReadCallRefines true`, the claim of the owned
  reads of the covered read route, after its typing hypothesis: `Persistent statics entry`,
  `Invariant.Entry entry`, `ChildrenPresent entry`, `CascadeHeap entry`,
  `ArgumentsAllocated entry`, `ParametersTyped entry`, `CountsReady entry` and the conjuncts of its
  caller premise; `readScope`. For `ReadCallReached true` (the same claim from the memories
  reached from an initial world with statics, `f.certified.refines_reached`): those but
  `CountsReady entry`; `readScope` then `staticReachedScope`.
- `OwnedBigCallRefinesFromAtPrims room 0` (the claim `f.certified.owned_big` of the linked drops
  route at the owned locals beside the big numbers, from a room for the increments of the body):
  `OwnedLocalsReady entry` (the owned parameters outside the big numbers are owned locals),
  `DropsBig entry` (the big-number parameters that hold heap addresses read big numbers),
  `CountsReady <room> caller` (the counts of the caller world have room for `room` increments) and
  `MpzTied caller`; `<runtime>` of its base runtime, then ` with the assumed big-number contracts`.
  It is a claim by compiler IR → C refinement under these premises. The claim `OwnedBigCallRefinesAtPrims` at the
  room `0` has no entry.

At the heads above whose caller premise is `Closing.TablesWarm` over the arguments of their
binders `pointers` and `cells` (`ContractTablesModuleCallRefines` and the
`...TablesModuleCallRefines` heads of the drops, arithmetic and marked routes),
`StaticValues.PlacedAt caller` is left out when `pointers` is `[]` (`StaticValues.placed_nil`) and
`OnceStatics.Warm caller` when `cells` is `[]` (`OnceStatics.warm_nil`), as `warmPremises` does at
`Closing.WarmModuleCallRefinesAt`.
-/
def claimForm? (env : Environment) (type : Expr) : Option ClaimForm :=
  if let some (premises, scope, reached?) := coveredPremises? env type then
    some ⟨premises, scope, reached?⟩ else
  let body := type.consumeMData.getForallBody.consumeMData
  let arguments := body.getAppArgs
  -- The last binder ranges over every argument predicate. It occurs
  -- only as the precondition, so instantiate it with the constant True.
  let anyPredicate := type.consumeMData.isForall && body.isApp &&
    body.appArg! == .bvar 0 && !body.appFn!.hasLooseBVar 0
  -- A nested runtime also occurs when a certified world supplies every callback.
  -- Look only at the hypotheses, without traversing the program inside the claim.
  let rec asksCallbacks : Expr → Bool
    | .forallE _ domain rest _ =>
      domain.getForallBody.consumeMData.isAppOf ``CertiLean.EndToEnd.RouteForeignClosuresAt ||
        asksCallbacks rest
    | .mdata _ rest => asksCallbacks rest
    | _ => false
  let atArg (index : Nat) (premises : Array String) : Option ClaimForm :=
    arguments[index]?.map fun runtime => ⟨premises, runtimeText runtime, none⟩
  let closed (arity : Nat) (premises : Array String) (scope : String) : Option ClaimForm :=
    if type.consumeMData.isForall || arguments.size != arity then none else some ⟨premises, scope, none⟩
  let counts := #["CountsReady entry"]
  let big := "countedBigArguments caller arguments"
  let marked := "countedBigArgumentsAt marks caller arguments"
  let deep := "DeepParams caller arguments"
  -- The premises of the premise `pre` on the arguments of a claim from reached memories with
  -- table reads (`CountedStaticReachedRuns`, `CountedClosedCellRuns`).
  let prePremises? (pre : Expr) : Option (Array String) :=
    match pre.consumeMData with
    -- a body that drops and passes no parameter (`CountedStaticReachedRuns.of_repsNil`), and the
    -- shaped members of a module with once reads
    -- (`ContractOnceShapedModuleCallRefinesOver.staticReachedRuns`)
    | .lam _ _ (.lam _ _ fixed _) _ =>
        let fixed := fixed.consumeMData
        if fixed.isConstOf `True then some #[]
        else if fixed.isAppOf `CertiLean.Simulation.Concrete.Heap.ParametersShaped then
          if fixed.getAppArgs[0]?.any (emptyContext env ``Option.none) then some #[]
          else some #["ParametersShaped entry"]
        -- the claim under the stated assumption (`Tactic.Certify.Assumed.add?`)
        else if fixed.isAppOf `CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent then some #[]
        else none
    | pre => match pre.getAppFn.constName? with
      | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments => some #[big]
      | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt => some #[marked]
      | some `CertiLean.EndToEnd.UnsharedImageEntry =>
          some #["HeapImage.WellFormed entry", "ImageUnshared entry []"]
      | some `CertiLean.Runtime.SourceReps => some #["SourceReps caller arguments"]
      | _ => none
  -- The premises of the premise `pre` on the state, the arguments and the forwarded values of the
  -- claim of a wrapper (`ClosureWrapperRootsUnder`, `AccumulatorWrapperRootsUnder`): none under
  -- the stated assumption or the forwarded spines (`ClosureWrapperRootsRefines.assumed`).
  let forwardedPremises? (pre : Expr) : Option (Array String) :=
    match pre.consumeMData with
    | .lam _ _ (.lam _ _ (.lam _ _ body _) _) _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``Or 2 && body.appFn!.appArg!.consumeMData.isAppOf
            `CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent then some #[]
        else none
    | other =>
        if anyPredicate && pre == body.appArg! then some #[]
        else if other.isAppOfArity `CertiLean.EndToEnd.LaterSpines 3 then
          some #["Constructor spines below the first switch and on other tracked arguments"]
        else none
  let wrapperRootsScope := " The forwarded values selected by the loop are owned roots. " ++
    "The run starts in a heap reached by closure and constructor placements."
  let accumulatorRootsScope := " The forwarded arguments and retained caller values must be " ++
    "roots of a heap reached by closure and constructor placements."
  let head := body.getAppFn.constName?.getD Name.anonymous
  -- `ParametersShaped entry` of the shape context at `index`, and `ParametersClaimed entry` of
  -- the claim context at 5, unless the context is empty (`emptyContext`) and the binder of `head`
  -- at the index is a context (`binderTypeIs`).
  let shapedAt (index : Nat) : Array String :=
    if binderTypeIs env head index `CertiLean.Simulation.Concrete.Heap.ShapeContext &&
        arguments[index]?.any (emptyContext env ``Option.none) then #[]
    else #["ParametersShaped entry"]
  let shaped := shapedAt 4
  let claimed : Array String :=
    if binderTypeIs env head 5 `CertiLean.Simulation.Concrete.Heap.ClaimContext &&
        arguments[5]?.any (emptyContext env ``List.nil) then #[]
    else #["ParametersClaimed entry"]
  -- `CountsReady caller` unless the flag `counted` at 6 is `false`.
  let countedAt6 : Array String :=
    if binderTypeIs env head 6 ``Bool &&
        arguments[6]?.any (·.consumeMData.isConstOf ``Bool.false) then #[]
    else #["CountsReady caller"]
  let represent : Array String := #["ParametersRepresent entry"]
  let ofTypes : Array String := #["ParametersOfTypes entry"]
  let warm := #[warmPremise]
  -- `OnceStatics.Warm caller` of the once statics at `index`, unless the table has no cells
  -- (`emptyTable`), which every memory makes warm (`OnceStatics.warm_nil`), and the binder of
  -- `head` at the index is such a table (`binderTypeIs`).
  let warmAt (index : Nat) : Array String :=
    if binderTypeIs env head index ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics &&
        arguments[index]?.any (emptyTable env
          [(``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.mk, 2),
            (``CertiLean.CompCert.V318.Concrete.Runtime.OnceTarget.statics, 3)]) then #[]
    else warm
  -- The caller premise of the claims beside a table of statics (at 5) and of once cells (at 6):
  -- `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller`, each unless its table has no
  -- entries (`emptyTable`), which every memory satisfies (`StaticValues.placed_nil`,
  -- `OnceStatics.warm_nil`), and the binder of `head` at the index is such a table
  -- (`binderTypeIs`).
  let tables : Array String :=
    (if binderTypeIs env head 5 ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues &&
        arguments[5]?.any (emptyTable env
          [(``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.mk, 2)]) then #[]
      else #[placedAtPremise]) ++ warmAt 6
  -- The caller premise `Closing.TablesWarm members input pointers cells value` of the claims over
  -- a list of statics (the argument of the binder `pointers`) and a list of once cells (the
  -- argument of the binder `cells`): `StaticValues.PlacedAt caller` and `OnceStatics.Warm
  -- caller`, each unless its list is empty (`emptyList`): every memory places the statics of the
  -- list `[]` (`StaticValues.placed_nil`) and makes the once cells of the list `[]` warm
  -- (`OnceStatics.warm_nil`).
  let listTables : Array String :=
    let empty (binder : Name) : Bool :=
      (binderIndex? env head binder).any fun index => arguments[index]?.any (emptyList env)
    (if empty `pointers then #[] else #[placedAtPremise]) ++
      (if empty `cells then #[] else warm)
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  let dispatcher := "EndToEnd.dispatcher"
  -- The switch `externs` of a claim of the counted route at the inline-closure header.
  let externs := (binderIndex? env head `externs).any fun index =>
    arguments[index]?.any switchOn
  -- Whether a runtime map of the entry world and heap is `contractArrayRuntimeOver base`. Among the
  -- claims with reads of closed terms only those of the counted route have such a map.
  let overArrays (runtime : Expr) : Bool :=
    match runtime.consumeMData with
    | .lam _ _ (.lam _ _ fixed _) _ =>
        fixed.consumeMData.isAppOf `CertiLean.EndToEnd.contractArrayRuntimeOver
    | _ => false
  -- The form of a counted claim from the memories reached from an initial world with statics
  -- (`CountedStaticReachedRuns`, `CountedStaticReachedRunsAt`), at the premises on its arguments,
  -- its caller premise and its runtime map. A caller premise `AtComplete program codes warm` is
  -- `warm` at the complete memories, which the scope names.
  let staticReachedRuns (premises? : Option (Array String)) (warm? runtime? : Option Expr) :
      Option ClaimForm := do
    let held := (← warm?).consumeMData
    let complete := held.isAppOfArity `CertiLean.EndToEnd.AtComplete 3
    let premises := warmPremises env 4 (if complete then held.appArg! else held) ++ (← premises?)
    let runtime ← runtime?
    if overArrays runtime then
      let nested := (runtime.find? (·.isConstOf `CertiLean.EndToEnd.nestedRouteBase)).isSome
      let externs := hasExternBase runtime
      let scope := if nested then routeClosuresScope externs else routeScope externs
      let (reached, reachedScope) := if complete then
          (ReachedMemories.complete #[routeTiePremise], completeReachedScopeUnder)
        else (ReachedMemories.static #[routeTiePremise], staticReachedScopeUnder)
      return ⟨premises, scope ++ reachedScope reached.others, some reached⟩
    guard !complete
    return ⟨premises, (← contractReachedScope? runtime) ++ staticReachedScope, some .static⟩
  -- The premises on the arguments, the runtime scope and the reached memories of a claim
  -- `EndToEnd.CountedReachedRuns` with the arguments `arguments`, for its form at the reached
  -- memories and, at an entry with scalar parameters, from the initial memory
  -- (`EndToEnd.CountedReachedInitialRuns`, whose arguments are the same).
  let reachedRuns (arguments : Array Expr) : Option (Array String × String × ReachedMemories) :=
    let premises? : Option (Array String) := match arguments[8]?.map (·.consumeMData) with
      | some (Expr.bvar 0) => if arguments.size == 9 && anyPredicate then some #[] else none
      | some (Expr.lam _ _ (Expr.lam _ _ fixed _) _) =>
          let fixed := fixed.consumeMData
          match fixed.getAppFn.constName? with
          | some `True => some #[]
          -- the shaped counted claims at reached memories (`CountedShapedCallRefines.reachedRuns`
          -- and the typed and table-typed forms): their premise on the arguments at the entry
          | some `CertiLean.Simulation.Concrete.Heap.ParametersShaped =>
              if fixed.getAppArgs[0]?.any (emptyContext env ``Option.none) then some #[]
              else some #["ParametersShaped entry"]
          | some `CertiLean.Simulation.Concrete.Heap.ParametersRepresent => some represent
          | some `CertiLean.Simulation.Concrete.Heap.ParametersOfTypes => some ofTypes
          -- the claim under the stated assumption (`Tactic.Certify.Assumed.add?`), which
          -- `assumptions` lists
          | some `CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent => some #[]
          | _ => none
      | some pre =>
          match pre.getAppFn.constName? with
          | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments => some #[big]
          | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt => some #[marked]
          | some `CertiLean.CompCert.V318.Concrete.Runtime.deepSetsArguments => some #[deep]
          | some `CertiLean.EndToEnd.EntrySwitch.TreeFields =>
              some #["TreeFields on recursive arguments with layouts from the caller's heap"]
          | some `CertiLean.EndToEnd.EntrySwitch.OtherTags =>
              some #["ObjectTagDiscriminant on every argument except the first switch discriminant"]
          | some `CertiLean.Runtime.SourceReps => some #["SourceReps caller arguments"]
          | _ => none
      | none => none
    premises?.bind fun premises => arguments[1]?.bind fun runtime =>
      let read := overArrays runtime
      -- the claims of the array route at reached memories (`ArrayCallRefines.reachedRuns`, its
      -- counted, module and runtime forms): a source model with the steps of the `Array`
      -- calls at a runtime map of no contract-array runtime; their pushes write in place, and
      -- at any other memory the counts and the ties of the array route are the premises
      let released? := arguments[3]?.bind fun primitives =>
        (primitives.find? (·.isAppOfArity `CertiLean.EndToEnd.releasedPrimitives 1)).map
          (releasedPremises ·.appArg!)
      let arrayCalls := arguments[3]?.any fun primitives =>
        (primitives.find? (·.isConstOf `CertiLean.Runtime.Primitives.withArrayCalls)).isSome
      let array := !read && arrayCalls
      -- the claims of the counted route (`CountedReachedRuns.of_route`): those contracts and a
      -- source model without the steps of the `Array` calls
      let route := read && !arrayCalls && released?.isNone
      let scope := match runtime.consumeMData with
        | .lam _ _ (.lam _ _ fixed _) _ =>
            if route then some (routeScope (hasExternBase runtime))
            else if fixed.hasLooseBVar 0 || fixed.hasLooseBVar 1 then contractReachedScope? runtime
            else if fixed.consumeMData.isAppOf `CertiLean.EndToEnd.arrayRuntime then
              some "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts"
            else some (runtimeText (fixed.lowerLooseBVars 2 2))
        | _ => contractReachedScope? runtime
      let scope := if array then scope.map (· ++ ", at in-place pushes only") else scope
      let scope := if released?.isSome then scope.map (· ++ releasedReachedScope) else scope
      let reached := ReachedMemories.counted
        (if let some released := released? then released
          else if route then #[routeTiePremise]
          else if read then #[readPremise] else if array then gatedArrayPremises else #[])
      scope.map fun scope => (premises, scope, reached)
  let initialForm (claim : Expr) (premises : Array String) : Option ClaimForm :=
    let initial := ", from the initial memory and the empty source heap"
    match claim.consumeMData.getAppFn.constName? with
    | some `CertiLean.EndToEnd.EntryCountedInitialRuns => some ⟨premises, dispatcher ++ initial,
        none⟩
    | some `CertiLean.EndToEnd.CountedReachedInitialRuns =>
        (reachedRuns claim.consumeMData.getAppArgs).map fun (pre, scope, _) =>
          ⟨premises ++ pre, scope ++ initial, none⟩
    | some `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
        claim.consumeMData.getAppArgs[1]?.map fun runtime =>
          ⟨premises, runtimeText runtime ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsModuleInitialRuns =>
        some ⟨premises, contract ++ initial, none⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsModuleInitialRuns =>
        some ⟨premises, "generated-main data runtime with the assumed big-number contracts" ++
          initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, natArithScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, headerNatArithScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallModuleInitialRuns =>
        some ⟨premises, natArithCallScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatIntArithModuleInitialRuns =>
        some ⟨premises, natIntArithScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallIntArithModuleInitialRuns =>
        some ⟨premises, natCallIntArithScope ++ initial, none⟩
    | _ => none
  -- A counted claim from the initial memory with the source heap of the statics of the table
  -- `table` (`EntryCountedStaticInitialRuns`, `ModuleEntryCountedStaticInitialRunsWith`): at a
  -- table with no entries it is the claim from the empty source heap
  -- (`entryCountedStaticInitialRuns_nil`), with its premise; otherwise every object argument is
  -- the address of a static of the table.
  let staticForm (table : Option Expr) (scope : String) : Option ClaimForm :=
    table.map fun table =>
      if emptyList env table then
        ⟨#["empty source heap at the entry"],
          scope ++ ", from the initial memory and the empty source heap", none⟩
      else
        ⟨#["source heap = the statics of the table at the entry"],
          scope ++ ", from the initial memory and the source heap of the statics of the table",
              none⟩
  match body.getAppFn.constName? with
  | none => none
  | some name =>
  if let some (premises, scope) := tableClaim? env name arguments byteArrayCallScope then
    some ⟨premises, scope, none⟩ else
  if initializedGraph name arguments then do
    let .forallE _ (.forallE _ key value _) result _ := type.consumeMData | none
    guard (key.isConstOf ``Lean.Name && value.isConstOf ``CertiLean.CompCert.V318.Concrete.Value &&
      !result.isForall)
    let stored := name == `CertiLean.EndToEnd.StoredGraphRuns
    guard (!stored || arguments.size == 13)
    let after := if stored then body else arguments.back!
    let nested := after.isAppOf `CertiLean.EndToEnd.AfterCells.closureGraphs
    let runtime := after.getArg! (if nested then 1 else 3)
    guard ((nested || overArrays runtime) &&
      (runtime.find? (·.isConstOf ``CertiLean.EndToEnd.routeBase)).isSome)
    let scope := if nested then routeClosuresScope (hasExternBase runtime)
      else routeScope (hasExternBase runtime)
    let start := if stored then "the stores of the values returned by the checked cell initializers"
      else "the checked source and Clight initializers"
    return ⟨if nested then #[nestedClosuresPremise] else #[], (scope.dropSuffix ".").toString ++
      s!". The claim covers every finite caller graph over the heap after {start} " ++
      "(HeapGraph.Extended). The construction preserves the initialized tables and supplies " ++
      "the target layout for shared objects, arrays, strings, closures, thunks, references and " ++
      "big numbers with positive single-threaded counts below saturation. " ++
      opaqueGraphScope, some ⟨"HeapGraph", #[routeTiePremise]⟩⟩
  else
  match name with
  -- The contract on the source primitives (the last argument) has a proved instance in the
  -- module that defines it: the fragment contracts at `literalPrimitives`
  -- (`Fragment.contract_literalPrimitives`), the byte laws `ByteTagSound` at the primitives of
  -- the source model (`Source.Model.prims_byteTagSound`).
  | `CertiLean.EndToEnd.TaggedImageRuns =>
      closed 5 #["TaggedBelow32 entry"]
        "the counted runtime with the big-number, Nat arithmetic, Int arithmetic, Array, String \
          and Thunk contracts, on well-formed constructor images placed in any caller memory, \
          including shared fields and roots, with boxed tags below 2^32"
  | `CertiLean.EndToEnd.ImageRuns =>
      closed 5 #[] "the counted runtime with the big-number, Nat arithmetic, Int arithmetic, \
        Array, String and Thunk contracts, on every well-formed constructor image placed in any caller \
        memory, including shared fields and roots and full-width boxed scalars"
  | `CertiLean.EndToEnd.Refines => some ⟨#[], "every runtime interface", none⟩
  | `CertiLean.EndToEnd.ObjectRefines =>
      some ⟨#[], "IsScalarRuntimeLayer.extend without lean_is_scalar", none⟩
  | `CertiLean.EndToEnd.CallRefines | `CertiLean.EndToEnd.ModuleCallRefines =>
      some ⟨#[], dispatcher, none⟩
  | `CertiLean.EndToEnd.ModuleCallRefinesAt | `CertiLean.Runtime.Header.Inline.Computes =>
      atArg 1 #[]
  | `CertiLean.EndToEnd.EntrySwitch.TagRuns =>
      let tag := #["ObjectTagDiscriminant at entry (a boxed tag below 2^32 or any constructor object)"]
      atArg 2 (if arguments[0]?.any (·.isConstOf ``Bool.false) then tag else tag ++ counts)
  | `CertiLean.EndToEnd.EntryCountedRefines | `CertiLean.EndToEnd.ModuleEntryCountedRefines =>
      some ⟨counts, dispatcher, none⟩
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith => atArg 1 counts
  | `CertiLean.EndToEnd.OwnedPlacedRuns => do
      guard (arguments.size == 15)
      let runtime ← arguments[1]?
      return ⟨#[], runtimeText runtime ++
        ", with the original callee, pointer, tag and sharing conditions, from CountedPlacement " ++
        "histories with kept roots built by OwnedLayout. Constructors and closures consume " ++
        "their fields. Opaque objects including arrays and strings may be single-threaded " ++
        "with room for increments outside the kept roots, and must be saturated when reached " ++
        "by the release of those roots. Other memories require ArgumentsReady entry, CountsFit " ++
        "entry, CountsReady entry and EmbeddedClosureHeapRelation caller.", some .ownedPlaced⟩
  | `CertiLean.EndToEnd.ClosurePlacedRuns => do
      guard (arguments.size == 8)
      let runtime ← arguments[1]?
      return ⟨#[], runtimeText runtime ++
        ", under the same callee and code pointer hypotheses, from CountedPlacement histories " ++
        "at the module's code map, including opaque arrays and strings. Other memories require " ++
        "CountsReady entry and EmbeddedClosureHeapRelation caller.", some .closurePlaced⟩
  | `CertiLean.EndToEnd.PlacedRuns => do
      guard (!type.consumeMData.isForall && arguments.size == 7)
      let runtime ← arguments[1]?
      return ⟨#[], runtimeText runtime ++
        ", from CountedPlacement histories extending the initial memory with constructors, " ++
        "closures and fresh blocks with count stores for other objects (including arrays and " ++
        "strings, with opaque payloads). Other memories require CountsReady entry.",
        some .placed⟩
  | `CertiLean.EndToEnd.CountedReachedRuns =>
      (reachedRuns arguments).map fun (premises, scope, reached) =>
        ⟨premises, scope ++ countedReachedScopeUnder reached.others, some reached⟩
  | `CertiLean.EndToEnd.CountedStaticReachedRuns =>
      staticReachedRuns (arguments[9]?.bind prePremises?) arguments[5]? arguments[1]?
  | `CertiLean.EndToEnd.CountedStaticReachedRunsAt =>
      staticReachedRuns (some #[]) arguments[6]? arguments[2]?
  | `CertiLean.EndToEnd.FreshCellRuns =>
      (arguments[1]?.bind contractReachedScope?).map fun scope =>
        ⟨#[], scope ++ cellsReachedScope ++
          ", for all fresh constructor forests of the declared arity (FreshImage)", none⟩
  | `CertiLean.EndToEnd.CountedClosedCellRuns | `CertiLean.EndToEnd.AfterStores =>
      match arguments.back?.bind prePremises?, arguments[1]? with
      | some premises, some runtime =>
          let scope? := if overArrays runtime then some (routeScope (hasExternBase runtime))
            else contractReachedScope? runtime
          let later := if type.isAppOf ``AfterStores then
              ", and from every memory reached thereafter by placing closures and constructors \
                and writing scalar fields without modifying the reserved blocks"
            else ""
          scope?.map fun scope => ⟨premises, scope ++ cellsReachedScope ++ later, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.BuilderRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ evaluatedCellsScope scalars ++
        ". Static and newly allocated closures use the same program code pointers.", none⟩
  | `CertiLean.EndToEnd.OrderedBuilderRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ afterCellsScope scalars "constants and once cells" ++
        ". The source initializers run from the checked static state in dependency order. " ++
        "Their Clight calls and stores use the same program code pointers as the reader.", none⟩
  | `CertiLean.EndToEnd.OrderedRuns | `CertiLean.EndToEnd.EvaluatedOrderedRuns
  | `CertiLean.EndToEnd.DecimalStarts | `CertiLean.EndToEnd.DecimalRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let start := if (initializedClaimHeads true).contains name then
          ". The source initializers run from the checked static state in dependency order."
        else ", assuming the source initializers terminate in dependency order."
      let literal := if name == `CertiLean.EndToEnd.DecimalStarts ||
          name == `CertiLean.EndToEnd.DecimalRuns then
          " The first call uses lean_cstr_to_nat on the checked decimal string."
        else ""
      return ⟨premises, scope ++ afterCellsScope scalars "constants and once cells" ++ start ++
        " Their Clight calls and stores place each value before it is read." ++ literal, none⟩
  | `CertiLean.EndToEnd.EvaluatedConstantRuns | `CertiLean.EndToEnd.EvaluatedStaticConstantRuns => do
      let _ ← initializerCells? env arguments true
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let reached := afterCellsScope scalars "constants and once cells"
      return ⟨premises, scope ++ reached ++ ". The direct initializers and then the once \
        initializers run from the initial memory in the source. Their calls and stores place \
        the returned values in C. This does not establish program startup.", none⟩
  | `CertiLean.EndToEnd.FilledConstantRuns | `CertiLean.EndToEnd.StaticConstantRuns => do
      let _ ← initializerCells? env arguments true
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let reached := afterCellsScope scalars "constants and once cells"
      return ⟨premises, scope ++ reached ++ ", for all terminating source runs of the direct \
        initializers followed by the once initializers from the initial memory. Their calls and \
        stores place the returned values. This does not establish program startup.", none⟩
  | `CertiLean.EndToEnd.CountedFilledCellRuns | `CertiLean.EndToEnd.FilledCellRuns
  | `CertiLean.EndToEnd.StaticFilledRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ filledCellsScope scalars, none⟩
  | `CertiLean.EndToEnd.StaticModuleRunsAt => do
      let base ← arguments[2]?
      let over (name : Name) : Bool := (base.find? (·.isConstOf name)).isSome
      let externs := hasExternBase base
      let scope ← if over `CertiLean.EndToEnd.nestedRouteBase then some (routeClosuresScope externs)
        else if over `CertiLean.EndToEnd.routeBase then some (routeScope externs) else none
      return ⟨#[], scope ++ staticObjectsScope, none⟩
  | `CertiLean.EndToEnd.CountedEvaluatedCellRuns | `CertiLean.EndToEnd.EvaluatedCellRuns
  | `CertiLean.EndToEnd.EvaluatedStaticRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ evaluatedCellsScope scalars, none⟩
  | `CertiLean.EndToEnd.CountedNestedCellRuns =>
      match arguments.back?.bind prePremises?, arguments[1]?, arguments[2]? with
      | some premises, some runtime, some initRuntime => do
          let scope ← contractReachedScope? runtime
          let initializers ← initializersScope? initRuntime
          return ⟨premises, scope ++ cellsReachedScope ++ initializers, none⟩
      | _, _, _ => none
  | `CertiLean.EndToEnd.EntryCountedInitialRuns
  | `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
      initialForm body #["empty source heap at the entry"]
  | `CertiLean.EndToEnd.ScalarEntry => arguments[1]?.bind (initialForm · #[])
  | `CertiLean.EndToEnd.EntryCountedStaticInitialRuns => staticForm arguments[5]? dispatcher
  | `CertiLean.EndToEnd.ModuleEntryCountedStaticInitialRunsWith =>
      arguments[1]?.bind fun runtime => staticForm arguments[9]? (runtimeText runtime)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines => atArg 1 shaped
  | `CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines => atArg 1 represent
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedModuleCallRefines =>
      atArg 1 (represent ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines => atArg 1 ofTypes
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsModuleCallRefines => atArg 1 #[]
  | `CertiLean.CompCert.V318.Concrete.Runtime.ModuleCallUnder =>
      if arguments.size == 9 && anyPredicate then atArg 1 #[] else none
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedModuleCallRefines =>
      atArg 1 (ofTypes ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.FieldTypedCallRefines =>
      atArg 1 (represent ++ claimed)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarTypedCallRefinesWith =>
      atArg 1 (represent ++ claimed ++ #["ScalarHeapReady caller"] ++ countedAt6)
  | `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines =>
      atArg 1 (shaped ++ claimed)
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines =>
      atArg 1 (shaped ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedModuleCallRefines =>
      atArg 1 (shaped ++ counts ++ #["ScalarHeapReady caller"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨shaped ++ #["ScalarHeapReady caller"], runtimeText runtime ++ staticReachedScope,
          some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines =>
      atArg 1 (shaped ++ claimed ++ #["ScalarHeapReady caller"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith =>
      atArg 1 (shaped ++ claimed ++ #["ScalarHeapReady caller"] ++ countedAt6)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady and whose memory \
          is CountsReady at the headroom: saturated objects and single-threaded constructors \
          only, one thread", none⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame and whose memory is CountsReady at the \
          headroom: saturated objects and single-threaded constructors only, one thread", none⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines =>
      atArg 1 (tables ++ #["CountedArgumentsReady entry", "Persistent statics entry",
        "CountsReady entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines =>
      atArg 1 (tables ++ #["CountedArgumentsReady entry", "ConstructorsTagged entry",
        "ObjectTagDiscriminant arguments", "Persistent statics entry", "CountsReady entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨tables ++ #["CountedArgumentsReady entry", "Persistent statics entry"],
          runtimeText runtime ++ staticReachedScope, some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨tables ++ #["CountedArgumentsReady entry", "ConstructorsTagged entry",
            "ObjectTagDiscriminant arguments", "Persistent statics entry"],
          runtimeText runtime ++ staticReachedScope, some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady: saturated \
          objects and single-threaded constructors only, one thread" ++ staticReachedScope,
        some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame: saturated objects and single-threaded \
          constructors only, one thread" ++ staticReachedScope, some .static⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesWith =>
      atArg 1 #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefines =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "CountsReady entry",
        "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefines
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefinesTo =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "ParametersSpines entry",
        "CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsRefines =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "ParametersSpines entry",
        "CountsReady entry", "EmbeddedClosureHeapRelation caller", "MpzTied caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ParametersSpines entry"],
        runtimeText runtime ++ closureContractsReachedScope,
        some (.closure #["CountsFit entry", "MpzTied caller"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsLayoutRefines =>
      arguments[1]?.map fun runtime =>
        if arguments[12]?.any (emptyList env) then
          ⟨#[], runtimeText runtime ++ closureContractsLayoutScope,
            some (.layout #["MpzTied caller"])⟩
        else
          ⟨#["ParametersSpines entry"], runtimeText runtime ++ closureContractsSpinesLayoutScope,
            some (.layout #["MpzTied caller"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedInitialRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsFit entry",
          "CountsReady entry", "EmbeddedClosureHeapRelation caller"],
        runtimeText runtime ++ closureInitialScope, none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesInitialRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsFit entry",
          "ParametersSpines entry", "CountsReady entry", "EmbeddedClosureHeapRelation caller"],
        runtimeText runtime ++ closureInitialScope, none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedInitialRefines =>
      arguments[1]?.map fun runtime =>
        ⟨#["CountsReady entry", "EmbeddedClosureHeapRelation caller"],
          runtimeText runtime ++ closureInitialScope, none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry"],
        runtimeText runtime ++ closureReachedFitScope, some (.closure #["CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ParametersSpines entry"],
        runtimeText runtime ++ closureReachedFitScope, some (.closure #["CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureUnkeptScope,
        some (.closure #["ArgumentsReady entry", "CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesUnkeptRefines =>
      arguments[1]?.map fun runtime => ⟨#["ParametersSpines entry"],
        runtimeText runtime ++ closureUnkeptScope,
        some (.closure #["ArgumentsReady entry", "CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureRootsScope, some .layout⟩
  | `CertiLean.EndToEnd.WrapperExecution =>
      arguments[2]?.map fun runtime => ⟨#[], runtimeText runtime ++
        " Source execution determines the forwarded arguments. Selected arguments and retained " ++
        "caller values must be roots of a heap reached by closure and constructor placements.", none⟩
  | `CertiLean.EndToEnd.ForwardedRuns =>
      arguments[2]?.map fun runtime => ⟨#[], runtimeText runtime ++ wrapperRootsScope, none⟩
  | `CertiLean.EndToEnd.ClosureWrapperRootsRefines =>
      arguments[2]?.map fun runtime => ⟨#["ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ wrapperRootsScope, none⟩
  | `CertiLean.EndToEnd.ClosureWrapperRootsUnder => do
      let premises ← forwardedPremises? (← arguments[12]?)
      arguments[2]?.map fun runtime => ⟨premises, runtimeText runtime ++ wrapperRootsScope, none⟩
  | `CertiLean.EndToEnd.AccumulatorRuns =>
      arguments[2]?.map fun runtime => ⟨#[], runtimeText runtime ++ accumulatorRootsScope, none⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRootsRefines =>
      arguments[2]?.map fun runtime => ⟨#["ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ accumulatorRootsScope, none⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRootsUnder => do
      let premises ← forwardedPremises? (← arguments[11]?)
      arguments[2]?.map fun runtime => ⟨premises, runtimeText runtime ++ accumulatorRootsScope,
        none⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRefines =>
      arguments[2]?.map fun runtime => ⟨#["ArgumentsReady on forwarded and retained values",
        "CountsFit at the room of the loop claim", "ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ " The loop returns an owned constructor. The caller may inspect " ++
          "its tag and retain a field under the joint ownership and count conditions.", none⟩
  | `CertiLean.EndToEnd.ScalarWrapperRefines =>
      arguments[2]?.map fun runtime => ⟨#["ClosureEntryPre on forwarded arguments"],
        runtimeText runtime ++ " The wrapper initializes scalar constructors and forwards " ++
          "to a helper under its closure, ownership, spine and reference count conditions.", none⟩
  | `CertiLean.EndToEnd.ClosureWrapperRefines =>
      arguments[1]?.map fun runtime => ⟨#["ClosureEntryPre on forwarded arguments"],
        runtimeText runtime ++ " The wrapper forwards to a helper under its closure, " ++
          "ownership, spine and reference count conditions.", none⟩
  | `CertiLean.EndToEnd.LayoutPaths =>
      arguments[1]?.map fun runtime =>
        ⟨#[], runtimeText runtime ++ closureRootsScope ++
          " and ParametersSpines entry outside the reached heaps. The original claim is retained.",
          some (.layout #["ParametersSpines entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines =>
      arguments[1]?.map fun runtime => ⟨#["ParametersSpines entry"],
        runtimeText runtime ++ closureSpinesRootsScope, some .layout⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureReachedScope,
        some .closure⟩
  | `CertiLean.EndToEnd.GroundCallRefines => some ⟨#[placedPremise], dispatcher,
      none⟩
  | `CertiLean.EndToEnd.StaticCallRefines => some ⟨#["StaticValues.Placed caller"], dispatcher,
      none⟩
  | `CertiLean.EndToEnd.StaticCallRefinesAt =>
      some ⟨#[placedAtPremise], dispatcher, none⟩
  | `CertiLean.EndToEnd.Closing.Replicated.DirectRuns =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        reader, from program entry with the array marking walk and release, excluding lock acquisition",
        none⟩
  | `CertiLean.EndToEnd.Closing.Replicated.RecordRuns =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        record initializer and reader, from program entry with both marking walks and releases, \
        excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.Replicated.Runs =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        record initializer, forwarding initializer and reader, from program entry with all \
        three marking walks and releases, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.Pack.ChainReturns =>
      some ⟨#[], s!"{dispatcher} with the array runtimes for array stages, from initial \
        memory through publication stores to the warm getter, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.Pack.ReadReturns =>
      some ⟨#[], s!"{dispatcher} with the array runtimes for array stages, from initial \
        memory through publication stores and the module initializer's assignments to the \
        constant, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.TaggedPublication.Runs =>
      some ⟨#[], s!"{dispatcher}, warm reader after the tagged literal and forwarding \
        initializers run from program entry and publish both cells, excluding lock acquisition",
        none⟩
  | `CertiLean.EndToEnd.Closing.StaticPublication =>
      some ⟨#[], s!"{dispatcher}, warm reader after the initializer returns an opaque static \
        pointer from program entry and the cell is published, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.OnceCallRefines => some ⟨warm, dispatcher, none⟩
  | `CertiLean.EndToEnd.OnceNestedCellRuns =>
      (arguments[2]?.bind initializersScope?).map fun initializers =>
        ⟨#[], s!"{dispatcher}, from the initial memory with each once cell holding the value its \
          initializer computes from the cells it reads{initializers}", none⟩
  | `CertiLean.EndToEnd.OnceInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.OnceInitialRefinesAt =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcherAt, from the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.OnceObjectInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.OnceObjectNestedRefines => do
      let argument ← arguments[1]?
      let depth ← argument.rawNatLit? <|> argument.nat?.filter (fun numeral => argument == mkNatLit numeral)
      closed 9 #["stored values at the declared once cells are objects of their IR types"]
        s!"EndToEnd.onceColdDispatcherAt at depth {depth}, \
          from the initial memory with empty source cells; refinement of terminating source runs \
          at matching cold or warm cells"
  | `CertiLean.EndToEnd.OnceObjectScalarRefines => do
      let argument ← arguments[1]?
      let depth ← argument.rawNatLit? <|> argument.nat?.filter (fun numeral => argument == mkNatLit numeral)
      closed 10 #["stored values at the declared object once cells are objects of their IR types"]
        s!"EndToEnd.onceColdDispatcherAt at depth {depth}, \
          from the initial memory with empty source cells and the fixed stored values of the claim \
          at its scalar once cells; refinement of terminating source runs at matching cold or warm \
          cells"
  | `CertiLean.EndToEnd.OnceCellsCallRefinesWarm =>
      arguments[0]?.map fun premise => ⟨warmPremises env 4 premise ++
          #["typed: GeneratedValueType (value c) τ", "stored: IsObject (value c)",
            "tagged: each static read holds a tagged scalar and has another name than the initializer"],
        "EndToEnd.onceColdDispatcher, with the once cell read cold or warm", none⟩
  | `CertiLean.EndToEnd.WarmCallRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise, dispatcher, none⟩
  | `CertiLean.EndToEnd.WarmCountedRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise ++ counts, dispatcher, none⟩
  | `CertiLean.EndToEnd.WarmCountedRefinesAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.WarmCountedStaticReachedAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise, runtimeText runtime ++ staticReachedScope,
            some .static⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime => some ⟨warmPremises env 4 premise, runtimeText runtime, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedStaticReachedAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise, runtimeText runtime ++ staticReachedScope,
            some .static⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.ReadStatics =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory with checked static objects \
          and every memory reached by placing closures and constructors and writing scalar \
          fields without modifying the pointer globals", none⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and source heap of checked \
          closure statics with only boxed scalar captures", none⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state", none⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleClosedCellRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state with \
          each once cell holding the value its initializer returns", none⟩
  | `CertiLean.EndToEnd.GroundInitialRefines | `CertiLean.EndToEnd.GroundStringInitialRefines
  | `CertiLean.EndToEnd.GroundStringInitialRuns
  | `CertiLean.EndToEnd.GroundConstructorInitialRefines
  | `CertiLean.EndToEnd.GroundConstructorInitialRuns
  | `CertiLean.EndToEnd.GroundValueConstructorInitialRuns =>
      some ⟨#[], "EndToEnd.dispatcher at the initial memory", none⟩
  | `CertiLean.EndToEnd.GroundCallerRefines =>
      some ⟨#[], "EndToEnd.dispatcher after caller allocations extending the initialized world, \
        with all original blocks preserved (PreservesExistingBlocks)", none⟩
  | `CertiLean.EndToEnd.ContractCallRefines | `CertiLean.EndToEnd.ContractModuleCallRefines =>
      some ⟨#[], contract, none⟩
  | `CertiLean.EndToEnd.ContractOnceCallRefines
  | `CertiLean.EndToEnd.ContractOnceModuleCallRefines => some ⟨warm, contract, none⟩
  | `CertiLean.EndToEnd.ContractTablesModuleCallRefines =>
    some ⟨listTables, contract, none⟩
  | `CertiLean.EndToEnd.ContractTablesValueInitialRuns =>
    some ⟨#[], s!"{contract}, from the initial memory and the initial source state", none⟩
  | `CertiLean.EndToEnd.ContractOnceClosedCellRuns
  | `CertiLean.EndToEnd.ContractOnceClosedCellRunsAt =>
    arguments[0]?.map fun base =>
      let isDispatcher (expr : Expr) :=
        expr.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher
      let scope := match base.consumeMData with
        | .lam _ _ inner _ => if isDispatcher inner then contract else runtimeText inner
        | other =>
          if other.getAppFn.isConstOf `CertiLean.Tactic.Header.IntArithRun.extend &&
              other.getAppArgs[0]?.any isDispatcher then intArithScope
          else runtimeText other
      let atClaim := body.isAppOf ``CertiLean.EndToEnd.ContractOnceClosedCellRunsAt
      ⟨#[], s!"{scope}, from the initial memory and the initial source state with each once cell \
        holding the value its initializer returns\
        {if atClaim then " at the runtime interfaces of the claim" else ""}", none⟩
  | `CertiLean.EndToEnd.CountedContractCallRefines
  | `CertiLean.EndToEnd.CountedContractModuleCallRefines => some ⟨counts, contract, none⟩
  | `CertiLean.EndToEnd.CountedDropsModuleCallRefines => some ⟨counts.push big, contract, none⟩
  | `CertiLean.EndToEnd.CountedDropsTablesModuleCallRefines =>
    some ⟨listTables ++ counts.push big, contract, none⟩
  | `CertiLean.EndToEnd.CountedMarkedTablesModuleCallRefines =>
    some ⟨listTables ++ counts.push marked, contract, none⟩
  | `CertiLean.EndToEnd.DeepSetsModuleCallRefines =>
      some ⟨counts.push deep, contract, none⟩
  | `CertiLean.EndToEnd.ContractCallRefinesTied
  | `CertiLean.EndToEnd.ContractModuleCallRefinesTied =>
      arguments[1]?.map fun runtime => ⟨#[],
        if runtime.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher then contract
        else s!"statement {name} at {runtimeText runtime}", none⟩
  | `CertiLean.EndToEnd.HeaderContractCallRefines
  | `CertiLean.EndToEnd.HeaderContractModuleCallRefines =>
      some ⟨#[], "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderCountedContractModuleCallRefines =>
      some ⟨counts, "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsModuleCallRefines =>
      some ⟨counts.push big, "generated-main data runtime with the assumed big-number contracts",
          none⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines =>
      some ⟨counts.push deep,
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractOnceCallRefines
  | `CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines =>
      some ⟨warm, "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines =>
      some ⟨shapedAt 2 ++ #["CountsReady caller", "MpzTied caller"] ++ warmAt 1,
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.CoveredContractCallRefines =>
      some ⟨#["CoveredFact entry", "CountsReady caller", "1 + (headroom + budget) < 2 ^ 31",
          "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractScalarShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractMemberCallRefines =>
      some ⟨shapedAt 1 ++
          (if binderTypeIs env head 2 `CertiLean.Simulation.Concrete.Heap.ClaimContext &&
              arguments[2]?.any (emptyContext env ``List.nil) then #[]
            else #["ParametersClaimed entry"]) ++
          #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines =>
      some ⟨shapedAt 2 ++ #["CountsReady caller", "MpzTied caller"] ++
          (if arguments[4]?.any (emptyList env) then #[] else #[placedAtPremise]) ++
          (if arguments[5]?.any (emptyList env) then #[] else warm),
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderWarmShapedStaticInitialRuns =>
      some ⟨shapedAt 5, "generated-main data runtime with the assumed big-number contracts, from \
        the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.HeaderContractTypedCallRefines =>
      some ⟨ofTypes ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.NatArithCallRefines => some ⟨#[], natArithScope, none⟩
  | `CertiLean.EndToEnd.NatArithModuleCallRefines =>
      closed 5 #[] (natArithScope ++ ", at the MPZ ghost tied to the entry world and heap")
  | `CertiLean.EndToEnd.NatArithOnceModuleCallRefines => some ⟨warm, natArithScope, none⟩
  | `CertiLean.EndToEnd.CountedNatArithCallRefines
  | `CertiLean.EndToEnd.CountedNatArithModuleCallRefines => some ⟨counts, natArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, natArithScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatAbsCallRefines =>
      some ⟨counts.push big, natAbsCallScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines =>
      some ⟨counts.push big, natArithCallScope, none⟩
  | `CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, natArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithCallRefines => some ⟨#[], headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithModuleCallRefines =>
      closed 5 #[] (headerNatArithScope ++ ", at the MPZ ghost tied to the entry world and heap")
  | `CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines => some ⟨warm, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"], headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithScalarShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderContractShapedModuleCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderNatArithShapedModuleCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"], headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, natArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithModuleCallRefines =>
      some ⟨counts, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithScalarCallRefines =>
      some ⟨(counts.push big).push "ScalarHeapReady caller", headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.IntArithCallRefines | `CertiLean.EndToEnd.IntArithModuleCallRefines =>
      some ⟨#[], intArithScope, none⟩
  | `CertiLean.EndToEnd.IntArithOnceCallRefines
  | `CertiLean.EndToEnd.IntArithOnceModuleCallRefines => some ⟨warm, intArithScope, none⟩
  | `CertiLean.EndToEnd.CountedIntArithCallRefines => some ⟨counts, intArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines =>
      some ⟨counts.push big, intArithScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, intArithScope, none⟩
  | `CertiLean.EndToEnd.CountedNatAbsCallRefines => some ⟨counts, natAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natArithNatAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natIntArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines =>
      some ⟨counts.push big, natIntArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines =>
      some ⟨counts.push big, natCallIntArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderIntArithCallRefines => some ⟨#[], headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderIntArithOnceCallRefines => some ⟨warm, headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.IntBuilderCallRefines =>
      arguments[2]?.bind fun base =>
        (contractBaseScope? (mkApp (mkConst `CertiLean.Tactic.Header.IntArithRun.extend) base)).bind
          fun scope => closed 5 (warm ++ counts ++
            #["HeapImage.WellFormed entry", "ImageUnshared entry []"]) scope
  | `CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.CountedMarkedNatAbsTables =>
      some ⟨listTables ++ counts.push marked, natAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedMarkedIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push marked, intArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push marked, headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.ArrayCallRefines => some ⟨gatedArrayPremises, gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.NatCallRefines | `CertiLean.EndToEnd.NatModuleCallRefines =>
      some ⟨#[], natCallScope, none⟩
  | `CertiLean.EndToEnd.ByteArrayCallRefines | `CertiLean.EndToEnd.ByteArrayModuleCallRefines =>
      some ⟨#[], byteArrayCallScope, none⟩
  | `CertiLean.EndToEnd.HeaderReadDropCallRefines
  | `CertiLean.EndToEnd.ReadDropCallRefines | `CertiLean.EndToEnd.ReadDropRoomCallRefines =>
      let premises := #["ArgumentsReady entry (released parameters)", "CountsReady caller",
        headersPremise, "ReadTie caller"]
      let premises := if name != `CertiLean.EndToEnd.ReadDropCallRefines then
          premises.push "CountsFit entry (increments before releases)"
        else premises
      let base := if name == `CertiLean.EndToEnd.HeaderReadDropCallRefines then
          "DataRuntime with generated projection helpers"
        else "EndToEnd.dispatcher"
      some ⟨premises, s!"{base} with read-only runtime contracts and owned releases", none⟩
  | `CertiLean.EndToEnd.CountedArrayCallRefines =>
      some ⟨gatedArrayPremises.push "CountsReady caller", gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayCallRefinesAt =>
      arguments[1]?.map fun runtime =>
        ⟨gatedArrayPremises, s!"{runtimeText runtime}, {gatedTieScope}", none⟩
  | `CertiLean.EndToEnd.ArrayModuleCallRefines => some ⟨gatedArrayPremises, gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.CountedArrayModuleCallRefines =>
      some ⟨gatedArrayPremises.push "CountsReady caller", gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.HeaderArrayCallRefines =>
      closed 4 gatedArrayPremises headerGatedArrayScope
  | `CertiLean.EndToEnd.HeaderArrayModuleCallRefines =>
      closed 5 gatedArrayPremises headerGatedArrayScope
  | `CertiLean.EndToEnd.HeaderCountedArrayCallRefines =>
      closed 4 (gatedArrayPremises.push "CountsReady caller") headerGatedArrayScope
  | `CertiLean.EndToEnd.HeaderCountedArrayModuleCallRefines =>
      closed 5 (gatedArrayPremises.push "CountsReady caller") headerGatedArrayScope
  -- the claims of the array route under the stated assumption (`Tactic.Certify.Assumed.add?`)
  | `CertiLean.EndToEnd.ArgumentsArrayRuns | `CertiLean.EndToEnd.ArrayImageRuns
  | `CertiLean.EndToEnd.ArraySteps =>
      let steps := body.isAppOf `CertiLean.EndToEnd.ArraySteps
      let premises := if steps then
          let ties := if arguments[0]?.any (·.isConstOf ``Bool.false) then gatedArrayPremises
            else gatedArrayPremises.push "CountsReady caller"
          ties.map (·.replace "caller" "on objects reached by the first call")
        else #[]
      let scope := if body.isAppOf `CertiLean.EndToEnd.ArrayImageRuns then
          argumentsArrayScope ++ ", for finite source argument graphs allocated in any caller memory \
            (ArgumentGraph), including shared children and persistent objects"
        else if steps then argumentsArrayScope ++
          ". Persistent arrays may be read-only. A second call on the returned heap needs no new ties."
        else argumentsArrayScope
      let runtime := arguments[2]?.map fun runtime => match runtime.consumeMData with
        | .lam _ _ fixed _ => fixed.headBeta.consumeMData.getAppFn.constName?
        | other => other.getAppFn.constName?
      match runtime with
      | some (some `CertiLean.EndToEnd.arrayRuntime) =>
          some ⟨premises, s!"EndToEnd.dispatcher{scope}", none⟩
      | some (some `CertiLean.EndToEnd.headerArrayRuntime) =>
          some ⟨premises, s!"generated-main data runtime{scope}", none⟩
      | _ => none
  | `CertiLean.EndToEnd.ArrayModuleCallRefinesAt =>
      arguments[1]?.map fun runtime =>
        ⟨gatedArrayPremises, s!"{runtimeText runtime}, {gatedTieScope}", none⟩
  | `CertiLean.EndToEnd.ArrayContractCallRefines => some ⟨arrayPremises, contractArrayScope, none⟩
  | `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[marked, readPremise], contractArrayScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[marked, readPremise], headerContractArrayScope, none⟩
  | `CertiLean.EndToEnd.ReleasedModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ releasedPremises ·, contractArrayScope, none⟩)
  | `CertiLean.EndToEnd.HeaderReleasedModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ releasedPremises ·, headerContractArrayScope, none⟩)
  | `CertiLean.Tactic.Header.Inline.GraphRefines => do
      guard (!type.isForall && arguments.size == 2)
      return ⟨#[], "every program defining the inline function and its calls as in lean.h, " ++
        "with the data layers and contracts of its external calls, on each source step over " ++
        "a graph of caller objects built from the empty heap (HeapGraph). The target heap " ++
        "is constructed. Tasks, external objects and cycles are outside this domain.",
        some ⟨"HeapGraph", #[routeTiePremise]⟩⟩
  | `CertiLean.EndToEnd.GraphRuns | `CertiLean.EndToEnd.StaticGraphRuns => do
      let statics := name == `CertiLean.EndToEnd.StaticGraphRuns
      guard (arguments.size == if statics then 9 else 7)
      let start := if statics then "the checked static objects" else "the empty initial world"
      let runtime := arguments[if statics then 4 else 2]!
      guard (overArrays runtime && (runtime.find? (·.isConstOf ``CertiLean.EndToEnd.routeBase)).isSome)
      let nested := (runtime.find? (·.isConstOf `CertiLean.EndToEnd.nestedRouteBase)).isSome
      let scope := if nested then routeClosuresScope (hasExternBase runtime)
        else routeScope (hasExternBase runtime)
      return ⟨if nested && asksCallbacks type then #[nestedClosuresPremise] else #[],
        scope ++ s!", for every finite source graph built over {start} " ++
          "(HeapGraph.Extended), with sharing, single-threaded counts, constructors, closures, " ++
          "arrays, strings, thunks, references and big numbers. The target heap is " ++
          "constructed. " ++ opaqueGraphScope,
        some ⟨"HeapGraph.Extended", #[routeTiePremise]⟩⟩
  | `CertiLean.EndToEnd.BuiltRuns => do
      guard (arguments.size == 9)
      let held := arguments[2]!.consumeMData
      let runtime := arguments[4]!
      guard (overArrays runtime && (runtime.find? (·.isConstOf ``CertiLean.EndToEnd.routeBase)).isSome)
      guard (held.isAppOfArity ``CertiLean.EndToEnd.Closing.TablesWarm 5 ||
        held.getLambdaBody.isConstOf ``True)
      let nested := (runtime.find? (·.isConstOf `CertiLean.EndToEnd.nestedRouteBase)).isSome
      let externs := hasExternBase runtime
      let scope := if nested then routeClosuresScope externs else routeScope externs
      let premises := warmPremises env 4 held
      let pointed := type.find? (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.CodePointers)
      let premises := if pointed.isSome then premises.push "CodePointers program context codes"
        else premises
      return ⟨if nested && asksCallbacks type then premises.push nestedClosuresPremise else premises,
        scope ++ ", from and into held heaps (HeapHeld), for terminating typed source runs " ++
          "with related and cast target arguments", none⟩
  | `CertiLean.EndToEnd.HeaderSuffixRefines =>
      arguments[0]?.map fun need =>
        ⟨counts ++ routePremises need,
          routeScope true ++ ". The result tie omits the release switch.", none⟩
  | `CertiLean.EndToEnd.HeaderSuffixClosuresRefines =>
      arguments[0]?.map fun need =>
        ⟨(counts ++ routePremises need).push suffixCallbacks,
          routeClosuresScope true ++ ". The result tie omits the release switch.", none⟩
  | `CertiLean.EndToEnd.HeaderRouteModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ routePremises ·, routeScope externs, none⟩)
  | `CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines
  | `CertiLean.EndToEnd.HeaderRouteBuiltModuleCallRefines =>
      arguments[0]?.map (⟨listTables ++ counts ++ routePremises ·, routeScope externs, none⟩)
  | `CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines =>
      arguments[0]?.map fun need =>
        ⟨(listTables ++ counts ++ routePremises need).push nestedClosuresPremise,
          routeClosuresScope externs, none⟩
  | `CertiLean.EndToEnd.HeaderArrayContractCallRefines =>
      some ⟨arrayPremises, headerContractArrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayGroundCallRefines =>
      some ⟨arrayPremises.push placedPremise, arrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayStaticCallRefines =>
      some ⟨arrayPremises.push placedAtPremise, arrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayStaticModuleCallRefines =>
      some ⟨arrayPremises.push placedAtPremise, arrayScope, none⟩
  | `CertiLean.EndToEnd.CountedArrayStaticModuleCallRefines =>
      some ⟨(arrayPremises.push placedAtPremise).push "CountsReady caller",
        arrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayGroundStringInitialRuns
  | `CertiLean.EndToEnd.ArrayGroundValueInitialRuns =>
      some ⟨#[], s!"{arrayScope}, from the initial memory and the initial source state", none⟩
  | `CertiLean.Source.Claim.TotalCorrect =>
      some ⟨#[], "statement CertiLean.Source.Claim.TotalCorrect", none⟩
  | `CertiLean.EmitC.ToClight.GroundRefines => some ⟨#[], groundRefinesScope, none⟩
  | `CertiLean.EndToEnd.Closing.GroundClaim => some ⟨#[], groundRefinesScope, none⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigCallRefinesFromAtPrims =>
      let room := ((arguments[0]?.bind (·.consumeMData.nat?)).map toString).getD "headroom"
      arguments[3]?.map fun base =>
        let runtime := match base.consumeMData with
          | .lam _ _ result _ =>
              if result.hasLooseBVars then "every runtime interface" else runtimeText result
          | other => runtimeText other
        ⟨#["OwnedLocalsReady entry", "DropsBig entry", s!"CountsReady {room} caller",
            "MpzTied caller"],
          s!"{runtime} with the assumed big-number contracts", none⟩
  | _ => none

/-- The stated assumptions (`@[certilean_assumption]`, `Assumption.assumptionsIn`) of the
statements of the theorems `claims`, each once, in the order of `claims`: the claims that a verdict
lists and the theorems that its certification added (`addedTheorems`), so that an assumption
of a claim other than the principal one is reported too. A name without a constant has none. -/
def claimAssumptions (env : Environment) (claims : List Name) : Array Name :=
  let types := claims.eraseDups.filterMap fun n => (env.find? n).map (·.type)
  types.foldl (fun found type => (CertiLean.Assumption.assumptionsIn env type).foldl
    (fun found n => if found.contains n then found else found.push n) found) #[]

/-- The names of the theorems that one certification added to the certifying environment, read
off the environments `before` and `after` it: every theorem of `after` that `before` lacks, other
than the constants of the module that it copied (`copied`). Its claims, the facts and the claims of
the nested certificates and initializers that it proves (`NestedCells.certifyCell`) and the
grafted claims of a second decision are among them, whatever the step that added them; for
`claimTheorem` and `claimAssumptions`. -/
def addedTheorems (before after : Environment) (copied : NameSet := {}) : Array Name :=
  after.constants.map₂.foldl (init := #[]) fun added name info =>
    match info with
    | .thmInfo _ => if before.contains name || copied.contains name then added else added.push name
    | _ => added

/-- The binders of a claim with the statement `type`, each with its name and its type, that say what it
assumes: the leading ones, and in a claim from argument trees those before its forest (`treesClaim?`). -/
def claimBinders (env : Environment) (type : Expr) : Array (Name × Expr) :=
  let binders := leadingBinders type
  binders.extract 0 ((treesClaim? env type).getD binders.size)

/-- The premise of a total claim that is over every base of `GeneratedRuntime`. -/
def excludedPremise : String :=
  "GeneratedRuntime.ExcludesOn base (the runtime `base` of the claim has no transition for an external function that meets \
    GeneratedRuntime.Payload; the empty runtime, that of EndToEnd.dispatcher, has none)"

/-- The premise that the report names for the hypothesis `domain`, for the ones that the head of a
conclusion does not state: `ApplicationsReturnConstructors` (closure applications return
constructors), `ArgumentClosuresRun` and `RouteForeignClosures` (`foreignClosuresPremise`: the calls
of the closures that the module does not build itself are runs of C functions),
`RouteForeignClosuresAt` at each nesting depth up to a bound (`nestedClosuresPremise`: the same for
the calls of each depth), and `BuiltClosuresRun` (`builtClosuresPremise`: so are those of the
closures that it builds of functions that it does not certify), and of a total claim over every base of
`GeneratedRuntime` the hypothesis `ExcludesOn` on that base (`excludedPremise`). -/
def namedRunPremise? (domain : Expr) : Option String :=
  let domain := domain.consumeMData
  -- A branch on the object returned by an application needs a constructor
  -- result. Report the premise only when the checked statement contains it.
  if domain.isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsReturnConstructors then
    some "ApplicationsReturnConstructors"
  else if domain.isAppOf ``CertiLean.EndToEnd.Closing.ArgumentClosuresRun ||
      domain.isAppOf ``CertiLean.EndToEnd.RouteForeignClosures then
    some foreignClosuresPremise
  else if domain.isAppOf ``CertiLean.EndToEnd.Closing.BuiltClosuresRun then
    some builtClosuresPremise
  else if domain.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn 1 &&
      domain.appArg!.isBVar then
    some excludedPremise
  else do
    let ((form, _), application) ← runHypothesis? domain
    guard (form == ``CertiLean.EndToEnd.RouteForeignClosuresAt)
    let split := application.getAppArgs[1]?.any (·.isAppOf ``CertiLean.EndToEnd.Suffix.base)
    return if split then suffixCallbacks else nestedClosuresPremise

/-- The premises of `namedRunPremise?` among the leading binders of the statement `type` (`leadingBinders`). -/
def namedRunPremises (type : Expr) : Array String :=
  (leadingBinders type).filterMap (namedRunPremise? ·.2)

/-- What a binder of a claim says, as the report takes it (`binderKinds`). -/
inductive BinderKind where
  /-- A variable of the claim (`isClaimVariable`) or what one ranges over (`rangeOf?`): no hypothesis. -/
  | variable
  /-- A hypothesis with a text of its own, among the premises (`namedRunPremise?`), in the field `closuresRun` or in the
  field `headerRow` (`headerPlatform`). -/
  | named
  /-- Any other one. -/
  | unlisted
  deriving BEq

/-- The binders of the claim `claim` with the statement `type` (`claimBinders`), each with what it says. A second range for
one variable is a hypothesis, since the two may exclude each other, unless some value meets all of their kind
(`RangeKind.joint`). -/
def binderKinds (env : Environment) (claim : Name) (type : Expr) : Array (Name × Expr × BinderKind) := Id.run do
  let binders := claimBinders env type
  let calls := (closureHypotheses (binders.map (·.2))).map (·.1)
  let reads := staticReads (binders.map (·.2)) (withoutLets type).getForallBody
  let mut kinds := #[]
  -- The variables with a range so far, by their positions, each with the kind of its range.
  let mut ranges : List (Nat × RangeKind) := []
  let mut rest := withoutLets type
  for (name, domain) in binders, position in [0:binders.size] do
    let .forallE _ _ body _ := rest | break
    rest := body
    let mut kind := BinderKind.unlisted
    if isVariable domain then kind := .variable
    else if calls.contains position || (namedRunPremise? domain).isSome || headerPlatform env claim domain ||
        reads.contains position then
      kind := .named
    else if let some (index, range) := rangeOf? domain then
      let restricted := position - 1 - index
      if ranges.all fun (other, before) => other != restricted || range == before && range.joint then
        ranges := (restricted, range) :: ranges
        kind := .variable
    else if isClaimVariable env claim domain body then kind := .variable
    kinds := kinds.push (name, domain, kind)
  return kinds

/-- The binders of the claim `claim` with the statement `type` that the report does not account for
(`CertiLeanCertify.Claim.Binders`), each with its name and its type. -/
def unlistedBinders (env : Environment) (claim : Name) (type : Expr) : Array (Name × Expr) :=
  (binderKinds env claim type).filterMap fun (name, domain, kind) =>
    if kind == .unlisted then some (name, domain) else none

/-- The hypotheses of the claim `claim` with the statement `type`, those with a text of their own and the others, and
the types of all its binders (`binderKinds`), the outermost first. Each expression is below all the binders, so a variable
of the claim has the same de Bruijn index in all of them. -/
def claimHypotheses (env : Environment) (claim : Name) (type : Expr) : Array Expr × Array Expr :=
  let kinds := binderKinds env claim type
  let types := kinds.zipIdx.map fun ((_, domain, _), position) => domain.liftLooseBVars 0 (kinds.size - position)
  ((types.zip kinds).filterMap fun (domain, _, _, kind) => if kind == .variable then none else some domain, types)

/-- The binders of `unlistedBinders`, each as a premise under the name of its head. Two of them can have
the same text. -/
def unlistedPremises (env : Environment) (claim : Name) (type : Expr) : Array String :=
  (unlistedBinders env claim type).map fun (name, domain) =>
    unlistedPremise ++ (domain.getForallBody.consumeMData.getAppFn.constName?.getD name).toString

/-- `form` with the premises `others` at any other memory than its reached ones, in the runtime scope
too, whose text ends with them (`countedReachedScopeUnder`, `staticReachedScopeUnder`). -/
def ClaimForm.withOthers (form : ClaimForm) (others : Array String) : ClaimForm :=
  match form.reached? with
  | some reached =>
      let under (premises : Array String) := "under " ++ " and ".intercalate premises.toList
      { form with
        scope := form.scope.replace (under reached.others) (under others)
        reached? := some { reached with others } }
  | none => form

/-- The form of the statement of the theorem `selected` (`claimForm?`). At a reached claim of the
counted route, `selected = n_reached` or `n_reached_complete` with the whole tie at any other
memory (`routeTiePremise`), those premises are the ones of the statement of the claim `n` at any
memory, which names the switches of the tie; they stay the whole tie when there is no such claim.
-/
def claimFormOf? (env : Environment) (selected : Name) (type : Expr) : Option ClaimForm :=
  (claimForm? env type).map fun form =>
    let whole := form.reached?.any (·.others.contains routeTiePremise)
    let general? : Option ClaimForm := do
      let .str parent name := selected | none
      -- Replay discharges the shape or number condition only on reached heaps.
      if name == "refines_header" || name == "refines_numbers" ||
          name == "refines_tags" || name == "refines_fields" then
        return ← claimForm? env (← env.find? (parent ++ `refines)).type
      guard whole
      let name ← ["_reached_complete", "_reached", "_graph"].findSome? (name.dropSuffix? ·)
      claimForm? env (← env.find? (.str parent name.toString)).type
    match general? with
    | some general => form.withOthers general.premises
    | none => form

/-- Whether the runtime scope `scope` of a claim says that it starts with the program: at its initial
memory, or at one that its initializers and publication stores make of that. The scope of every such
claim names the initial memory, the program entry or an initial world (`claimForm?`). -/
def fromStart (scope : String) : Bool :=
  ["initial memory", "program entry", "initial world"].any fun start =>
    (scope.splitOn start).length > 1

/-- The premise that the report gives a claim from the start of the program (`fromStart`) when the
function takes an object that its memories cannot hold (`ClaimForm.covers`, `ClaimForm.withTaken`). -/
def startPremise : String :=
  "only from the start of the program (its initial memory, or after its initializers), before a \
    caller has made an object of a type that the function takes"

/-- Whether some memory of the claim can hold what a function that takes `takes` is called with.
The counted placements include caller objects of every kind. Source graphs also support
arrays, strings, thunks and references. The report separately checks for tasks. Other
reached memories of a claim (`ClaimForm.reached?`, or named by its scope) hold constructor objects
and closures of a caller, and none of its strings, arrays, thunks, tasks and mutable references. The
other memories from the start of the program (`fromStart`) hold no object of a caller. A held heap
can hold caller arrays and strings. Its form has no reached or startup restriction. The separate
`builtMemories` domain records its layout restrictions. For numbers and scalars this test always
passes. The reached domains describe the restrictions on big numbers and hidden arrays. -/
def ClaimForm.covers (form : ClaimForm) : Takes → Bool
  | .numbers => true
  | .objects _ => form.reached?.isSome || !fromStart form.scope ||
      (form.scope.splitOn "every memory reached").length > 1
  | .arrays => form.reached? == some .ownedPlaced ||
      form.reached? == some .placed || form.reached? == some .closurePlaced ||
      form.reached?.any (fun r => r.predicate == "HeapGraph" || r.predicate == "HeapGraph.Extended") ||
      (form.reached?.isNone && !fromStart form.scope)

/-- `form` for a function that takes `takes`. When its memories cannot hold them
(`ClaimForm.covers`), the claim says nothing there of such a call. Its premises are then those at
any other memory too, and `startPremise` when it has no part at another memory. So the report never
takes a claim that covers no such call for one without premises. -/
def ClaimForm.withTaken (form : ClaimForm) (takes : Takes) : ClaimForm :=
  if form.covers takes then form else
    let more := match form.reached? with
      | some reached => reached.others
      | none => if form.premises.isEmpty then #[startPremise] else #[]
    { form with premises := form.premises ++ more.filter (!form.premises.contains ·) }

/-- What the scope of a claim over `closureRuntime` adds: the claim is at every bound on the nesting
of the calls of the closures that the module builds. Empty for a claim over another runtime. -/
def closureNestingScope (type : Expr) : String :=
  let nested := type.find? (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.closureRuntime)
  if nested.isSome then
    "; at every bound on the nesting of the calls of the closures that the module builds"
  else ""

/-- Read the premise report, runtime scope and reached-memory restrictions from one statement
(`claimFormOf?`, `treesForm?` for a claim from argument trees and `returnsForm?` for a return
claim), for a function that takes `takes` (`ClaimForm.withTaken`). -/
def claimReportWithReached (env : Environment) (selected : Name)
    (takes : Takes := .numbers) :
    (Option (Array String) × String) × Option ReachedMemories :=
  match env.find? selected with
  | none => ((none, s!"no theorem {selected}"), none)
  | some info =>
      match (claimFormOf? env selected info.type).map (·.withTaken takes) with
      | some form => ((some (form.premises ++
          (namedRunPremises info.type ++ unlistedPremises env selected info.type).filter
            (!form.premises.contains ·)),
          form.scope ++ closureNestingScope info.type),
          form.reached?)
      | none => match (treesForm? env info.type).orElse fun _ =>
          returnsForm? (isClaimVariable env selected) info.type with
        | some (premises, scope) =>
            ((some (premises ++ namedRunPremises info.type ++ unlistedPremises env selected info.type), scope),
              none)
        | none => ((none, s!"unclassified statement \
            {(info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName?).getD
              Name.anonymous}"), none)

/-- Read the premises and runtime scope of the selected theorem from the same statement.
An absent theorem or an unclassified head has no premise report, not a report of no premises. -/
def claimReport (env : Environment) (selected : Name) : Option (Array String) × String :=
  (claimReportWithReached env selected).1

/-- The names of the claims from reached memories of the certified function whose refinement theorem
is `refines`, the one that the report takes first at the front (`claimTheorem`): from the memories
where each constructor object has all its scalar fields, and from every reached memory. -/
def reachedNames (refines : Name) : List Name :=
  let reached := refines.appendAfter "_reached"
  [reached.appendAfter "_complete", reached]

end CertiLeanCertify
