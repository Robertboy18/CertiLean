/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.TargetWord.Call
public import CertiLean.Tactic.Certify.Publication.Entry
public import CertiLean.Tactic.Certify.Report.Claim.Binders
public import CertiLean.Tactic.Certify.Report.Claim.Scopes
public import CertiLean.Tactic.Certify.Report.Claim.Address
public import CertiLean.Tactic.Certify.Report.Claim.OpenCalls
public import CertiLean.Tactic.Certify.Report.Claim.Cached
public import CertiLean.Tactic.Certify.Report.Claim.Directory
public import CertiLean.Tactic.Certify.Report.Claim.Imported
public import CertiLean.Tactic.Certify.Report.Claim.Process
public import CertiLean.Tactic.Certify.Report.Claim.ScalarWriter
public import CertiLean.Tactic.Certify.Report.Claim.Streams
public import CertiLean.Tactic.Certify.Report.Claim.Debug
public import CertiLean.Tactic.Certify.Report.Claim.Sharing

/-!
# What a claim states

`claimForm?` reads the type of a claim into its premises, domains and scope (`ClaimForm`), one case for each
claim family of `EndToEnd`.
-/

public meta section

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- What the report states of the claim of a certified function: the premises of its statement
(the plain report's lines `  premise: ...`, the JSON field `premises`), its runtime scope (the
JSON field `level1Scope`) and the memories that its run starts from. -/
structure ClaimForm where
  /-- The premises of the claim, as the report names them. -/
  premises : Array String
  /-- The runtime scope of the claim. -/
  scope : String
  /-- The memories that the run of the claim starts from. -/
  memories : ClaimMemories

/-- The reached memories of the claim and its premises at any other memory (`reachedLines`,
`reachedFields`), none for a claim that has no such part. -/
def ClaimForm.reached? (form : ClaimForm) : Option ReachedMemories :=
  form.memories.reached?

/-- Both forms require a proof for every incoming closure invocation.
The second includes the reader's storage permissions for byte writes. -/
private def closureGraph (after : Expr) : Bool :=
  after.isAppOfArity `CertiLean.EndToEnd.AfterCells.closureGraphs 16 ||
  after.isAppOfArity `CertiLean.EndToEnd.AfterCells.closureGraphsAt 16

/-- One surrounding layer runs the body that applies the module's closures. -/
private def nextDepth (depth : Nat) : Nat := depth + 1

/-- The runtime and the source model agree on both the bound on applications
of returned closures and the depth of calls inside the module. -/
private def directBuiltScope (runtime calls bound : Expr) : Bool :=
  runtime.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.directDepthRuntime 4 &&
    calls.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.directCalls 7 &&
    runtime.getAppArgs[2]? == some bound && calls.getAppArgs[5]? == some bound &&
    ((template% nextDepth).instance? runtime.appArg!).any (fun args =>
      args[0]? == some calls.appArg! && calls.appArg!.isBVar)

/-- Direct applications and their two independent bounds. -/
private def directApplicationsText (nested : Bool) : String :=
  let scope := ". Each application supplies 1 to 16 arguments to a closure of arity 1 to 16. " ++
    "A proper prefix creates a new closure. Excess arguments pass to successive returned " ++
    "closures up to the given bound per application. On each return with arguments left, " ++
    "the applied closure must still be present, unchanged if exclusive and with the same " ++
    "payload if shared. Shared releases must be nonfinal."
  if nested then
    scope ++ " Calls of the module's certified closures run at every finite nesting " ++
      "depth. Each call enters its body one layer down with the same return bound."
  else scope

private def symbolPointersText : String :=
  " The code map assigns each resolved function symbol its block at offset zero."

private def allPointersText : String :=
  "The code map gives a pointer for every name, including closures supplied by the caller"

/-- The premise of the counted route with direct applications. -/
private def directCallsText : String :=
  "RouteForeignDirect calls (at each depth, supplied calls return objects and keep " ++
    "the caller’s locals, counted objects counted and constructors as constructors " ++
    "(KeepInPlace). Calls outside the certified closures must also run in the same C file " ++
    "and maintain the counted heap relation and every caller frame)"

/-- The extra cases of a direct closure application. The runtime and the
source relation must agree on the bound for applying returned closures. -/
private def directApplicationScope (type runtime applyClosure : Expr) : String := Id.run do
  unless applyClosure.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.DirectApplications 2 do
    return ""
  let bound := applyClosure.appArg!
  let nested := directBuiltScope runtime applyClosure.appFn!.appArg! bound
  unless nested ||
      (runtime.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.directApplicationRuntime 3 &&
        runtime.appArg! == bound) do return ""
  let scope := directApplicationsText nested
  if (leadingBinders type).any fun (_, domain) =>
      (rangeOf? domain).isSome && domain.getForallBody.isAppOf ``Eq &&
        (domain.find? (·.isConstOf
          ``CertiLean.EmitC.Simulation.PartialApplicationSourceFunction)).isSome
    then return scope ++ symbolPointersText
  return scope

/-- The two forms of target initialization retain the entire portable
reader. Check the actual leaf evaluator, and the exact call order for
mixed direct and once stores, before interpreting the remaining fields. -/
private def wordReader? (head : Name) (arguments : Array Expr) (graph : Bool) :
    Option (Name × Array Expr) := do
  guard ((← arguments[0]?).isConstOf ``CellReplay.SizeWord.target)
  if head == (if graph then ``BuilderRunOver else ``BuilderRunsOver) then
    guard (arguments.size == 18)
    return (``BuilderRuns, arguments.extract 1 arguments.size)
  guard (head == (if graph then ``StartupBuilderRunOver else ``StartupBuilderRunsOver) &&
    arguments.size == 20)
  let calls ← arguments[1]?
  if calls.isConstOf ``DecimalCalls then
    return (``DecimalBuilderRuns, arguments.extract 2 arguments.size)
  guard (calls.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.InitializerOrder.Called)
  return (``OrderedBuilderRuns, arguments.extract 2 arguments.size)

/-- The bit width is a property of the Clight functions used at
initialization. There is no hypothesis about the host running the checker. -/
private def wordScope : String :=
  " The initializers use the checked 64-bit word operations of the LP64 header."

/-- Recognize the initializer postconditions which use the same
GraphCalls construction as the graphs over empty and static worlds. -/
def initializedGraph (name : Name) (arguments : Array Expr) : Bool :=
  name == `CertiLean.EndToEnd.StoredGraphRuns ||
      (((initializedClaimHeads true).contains name || name == `CertiLean.EndToEnd.BuilderRun ||
        name == `CertiLean.EndToEnd.OrderedBuilderRun ||
        name == `CertiLean.EndToEnd.DecimalBuilderRun || (wordReader? name arguments true).isSome) &&
        arguments.back?.any (fun after =>
      after.isAppOfArity `CertiLean.EndToEnd.AfterCells.graphs 8 ||
      closureGraph after))

/-- A graph over an evaluated initializer sequence can quantify first over
the LP64 width premise, then over the caller's code map. Stored cells
alone do not justify a platform-specific replay. -/
private def lp64Graph? (type : Expr) : Option Expr := do
  let .forallE _ width graph _ := type.consumeMData | none
  guard (CertiLean.Tactic.Header.isPlatformPremise width)
  let .forallE _ _ result _ := graph.consumeMData | none
  let body := result.consumeMData
  let name ← body.getAppFn.constName?
  guard (name != `CertiLean.EndToEnd.StoredGraphRuns && initializedGraph name body.getAppArgs)
  return graph

/-- What the claims with a decimal constant in the first cell (`EndToEnd.DecimalCalls`) add to the scope
of the ordered runs of the initializers. The contract of `lean_cstr_to_nat` is one of those that the claim asks for. -/
def decimalCallScope : String :=
  " The first call fills the once cell of a natural number from 2 ^ 64 on, whose decimal string it reads."

/-- What the claims with conversions of numbers in the initializers (`EndToEnd.NumberInit.Runs`) add to
the scope of the ordered runs. The contracts of these functions are among those that the claim asks for. -/
def numberCallScope : String :=
  " The first call may fill the once cell of a natural number from 2 ^ 64 on, whose decimal string it \
    reads. The conversions of integers call the functions of the runtime for big numbers."

/-- Scope shared by the initialized and uninitialized graph claims. -/
def opaqueGraphScope : String :=
  "The graph also places task snapshots, promises and external objects with every count of a " ++
  "live object, shared by threads or not. It covers no scheduler transitions, finalizers or cycles."

/-- What a claim of the counted route from filled once cells states of its function after the
initializers: its premises, its runtime scope, and whether each constructor object is placed there with
all its scalar fields (the switch `scalars`). `head` is the head of the claim and `arguments` are its
arguments. `CountedFilledCellRuns` and `CountedEvaluatedCellRuns` are for a module without closures;
the last argument of `FilledCellRuns` and `EvaluatedCellRuns` is the statement (`EndToEnd.AfterCells`).
`AfterCells.tables` and `AfterCells.built` have no premise, and `AfterCells.closures` has that of a
module that applies closures (`nestedClosuresPremise`). None for another statement and over another base
runtime than that of the counted route (`routeRuntime?`). -/
def afterCellsForm? (env : Environment) (head : Name) (arguments : Array Expr) :
    Option (Array String × String × Bool) := do
  let runtime ← routeRuntime? env (← arguments[0]?)
  let scalars (head : Name) (arguments : Array Expr) : Bool :=
    (binderIndex? env head `scalars).any fun index => arguments[index]?.any switchOn
  let (form, args) ← afterCellsEntry? head arguments
  let scalars := scalars form args
  if form == ``CertiLean.EndToEnd.AfterCells.closures ||
      form == ``CertiLean.EndToEnd.ReaderAtCodes.applications then
    return (#[nestedClosuresPremise], runtime.closuresScope, scalars)
  return (#[], runtime.plainScope, scalars)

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
  `Array` table by its own name (the counted route) by `routeTiePremise`, at the scope of the
  runtimes with the contracts that the claim asks for (`routeRuntime?`). A runtime map or a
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
  claim at `runtime` (`contractReachedScope?`) then `staticReachedScope`; over the runtimes of the
  counted route (`routeRuntime?`) `CountedRuntime.plainScope`, with `routeTiePremise` too at any
  other memory. A runtime map or a premise of no such form is unclassified.
  `CountedStaticReachedRunsAt` (that claim at one code map, with no premise on the arguments and a
  caller premise on the source state too, for a module of the counted route that builds or applies
  closures or reads scalar fields): the same, with `scalarsPremise` at `ScalarsFilled` and with
  `CountedRuntime.closuresScope` at the runtime of nested applications (`nestedRouteBase`), which is the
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
  terms and no once cell): no premise; `CountedRuntime.scope`, then `staticObjectsScope`.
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
  All of these with the selectors `tagged` and `shared` in their definition (the owned, the spine and the contract forms,
  and `OwnedPlacedRuns`) also ask for two conditions on the arguments that the selectors pick, at the reached memories
  too: `discriminantsPremise` and `sharedPremise`, each unless its selector picks no parameter (`selectsNothing`). The
  runs of `LayoutPaths` at the reached heaps have neither, so there they are conditions at any other memory.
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
  placement is proved, and all the program's original blocks must be preserved. The report names
  this condition with the memories of the claim (`ReachedMemories.kept`).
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
  entry` and `routePremises` at its switches, and no premise on the arguments;
  `CountedRuntime.plainScope` at its switch `externs` and the contracts `asked`, as for the next three claims. Its switch `smallTags` is no premise: the report
  states it as a domain (`defaultArmDomains`).
  `HeaderRouteTablesModuleCallRefines` (the same with closed terms): `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`) and those premises; `CountedRuntime.plainScope`.
  `HeaderRouteBuiltModuleCallRefines` (the same for a module that builds closures and applies none):
  those premises; `CountedRuntime.plainScope`. `HeaderRouteClosuresModuleCallRefines` (for a module that applies
  closures): those premises and `nestedClosuresPremise`; `CountedRuntime.closuresScope`. The claims at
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
- `ByteArrayCallRefines`, `ByteArrayModuleCallRefines`: `bytesPremise`, the byte array tie (the MPZ tie at
  every ghost of the route is no premise); `byteArrayCallScope`.
- `Cached.Initialized` uses the initializer runtime of the checked ordered calls and stores.
  Its getter starts from the resulting memory under every runtime, without further premises.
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

A claim that holds for every relation between the foreign calls and their answers has the form of the
claim after this quantifier (`Answers.opened`). So the form does not say whether the claim is about every
relation or about one. `claimReportWithReached` adds that to the scope (`answersScope`).

The scopes of the counted route are about every runtime with the contracts that the claim asks for, which is what the
claims of certify say. A statement that names one runtime (`headerRouteBaseAt`) has no form.
-/
def claimForm? (env : Environment) (type : Expr) : Option ClaimForm :=
  if (type.find? (·.isConstOf ``CertiLean.EndToEnd.headerRouteBaseAt)).isSome then none else
  if let some (premises, scope, memories) := ImportScope.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := OpenScope.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := AddressScope.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := DirectoryScope.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := ProcessScope.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := ScalarWriter.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := FormatterScope.initialized? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := SharingScope.form? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := DebugClaim.read? env type then
    some ⟨premises, scope, memories⟩ else
  if let some (premises, scope, memories) := StreamClaim.read? env type then
    some ⟨premises, scope, memories⟩ else
  let quantifiedType := type
  let type := Answers.opened type
  if let some (premises, scope, memories) := coveredPremises? env type then
    some ⟨premises, scope, memories⟩ else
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
    arguments[index]?.map fun runtime => ⟨premises, runtimeText runtime, .any⟩
  let closed (arity : Nat) (premises : Array String) (scope : String)
      (memories : ClaimMemories := .any) : Option ClaimForm :=
    if type.consumeMData.isForall || arguments.size != arity then none
    else some ⟨premises, scope, memories⟩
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
  -- The conditions of the older closure claims on the arguments that a selector of the claim picks (the arguments of the
  -- binders `tagged` and `shared`), hypotheses inside their definitions. They hold at the reached memories too, so they
  -- are premises of the claim everywhere. A selector that picks no parameter gives none (`selectsNothing`).
  let selected : Array String :=
    let picks (binder : Name) : Bool := (binderIndex? env head binder).any fun index =>
      !(arguments[index]?.any (selectsNothing env))
    (if picks `tagged then #[discriminantsPremise] else #[]) ++ (if picks `shared then #[sharedPremise] else #[])
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  let dispatcher := "EndToEnd.dispatcher"
  -- The runtimes of a claim of the counted route at the inline-closure header, by its arguments `asked` and
  -- `externs`.
  let route? : Option CountedRuntime := do
    let argument (name : Name) : Option Expr := do arguments[← binderIndex? env head name]?
    CountedRuntime.of? (← argument `asked) (← argument `externs)
  -- Whether a runtime map is `contractArrayRuntimeOver base`, that of the contract routes with reads of the `Array`
  -- table, read as its scope reads it (`contractReachedScope?`), so a map of another form is unclassified. The counted
  -- route has a map of its own (`routeRuntime?`).
  let overArrays (runtime : Expr) : Bool :=
    (mappedRuntime runtime).isAppOf ``CertiLean.EndToEnd.contractArrayRuntimeOver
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
    if let some route := (routeRuntime? env runtime).orElse (fun _ => FormatterScope.runtime? quantifiedType) then
      let (reached, reachedScope) := if complete then
          (ReachedMemories.complete #[routeTiePremise], completeReachedScopeUnder)
        else (ReachedMemories.static #[routeTiePremise], staticReachedScopeUnder)
      return ⟨premises, route.scope ++ reachedScope reached.others, .reached reached⟩
    guard !complete
    return ⟨premises, (← contractReachedScope? runtime) ++ staticReachedScope, .reached .static⟩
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
      let form? := routeRuntime? env runtime
      let read := overArrays runtime || form?.isSome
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
      let route? := if arrayCalls || released?.isSome then none else form?
      let scope := match runtime.consumeMData with
        | .lam _ _ (.lam _ _ fixed _) _ =>
            if let some route := route? then some route.plainScope
            else if fixed.hasLooseBVar 0 || fixed.hasLooseBVar 1 then contractReachedScope? runtime
            else if fixed.consumeMData.isAppOf `CertiLean.EndToEnd.arrayRuntime then
              some "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts"
            else some (runtimeText (fixed.lowerLooseBVars 2 2))
        | _ => contractReachedScope? runtime
      let scope := if array then scope.map (· ++ ", at in-place pushes only") else scope
      let scope := if released?.isSome then scope.map (· ++ releasedReachedScope) else scope
      let reached := ReachedMemories.counted
        (if let some released := released? then released
          else if route?.isSome then #[routeTiePremise]
          else if read then #[readPremise] else if array then gatedArrayPremises else #[])
      scope.map fun scope => (premises, scope, reached)
  let initialForm (claim : Expr) (premises : Array String) : Option ClaimForm :=
    let initial := ", from the initial memory and the empty source heap"
    match claim.consumeMData.getAppFn.constName? with
    | some `CertiLean.EndToEnd.EntryCountedInitialRuns => some ⟨premises, dispatcher ++ initial,
        .start⟩
    | some `CertiLean.EndToEnd.CountedReachedInitialRuns =>
        (reachedRuns claim.consumeMData.getAppArgs).map fun (pre, scope, _) =>
          ⟨premises ++ pre, scope ++ initial, .start⟩
    | some `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
        claim.consumeMData.getAppArgs[1]?.map fun runtime =>
          ⟨premises, runtimeText runtime ++ initial, .start⟩
    | some `CertiLean.EndToEnd.CountedDropsModuleInitialRuns =>
        some ⟨premises, contract ++ initial, .start⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsModuleInitialRuns =>
        some ⟨premises, "generated-main data runtime with the assumed big-number contracts" ++
          initial, .start⟩
    | some `CertiLean.EndToEnd.CountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, natArithScope ++ initial, .start⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, headerNatArithScope ++ initial, .start⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallModuleInitialRuns =>
        some ⟨premises, natArithCallScope ++ initial, .start⟩
    | some `CertiLean.EndToEnd.CountedDropsNatIntArithModuleInitialRuns =>
        some ⟨premises, natIntArithScope ++ initial, .start⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallIntArithModuleInitialRuns =>
        some ⟨premises, natCallIntArithScope ++ initial, .start⟩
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
          scope ++ ", from the initial memory and the empty source heap", .start⟩
      else
        ⟨#["source heap = the statics of the table at the entry"],
          scope ++ ", from the initial memory and the source heap of the statics of the table",
              .start⟩
  match body.getAppFn.constName? with
  | none => none
  | some name =>
  if let some (premises, scope) := tableClaim? env name arguments byteArrayCallScope then
    some ⟨premises, scope, .any⟩ else
  if initializedGraph name arguments then do
    let type := (lp64Graph? type).getD type
    let .forallE _ (.forallE _ key value _) result _ := type.consumeMData | none
    guard (key.isConstOf ``Lean.Name && value.isConstOf ``CertiLean.CompCert.V318.Concrete.Value &&
      !result.isForall)
    let stored := name == `CertiLean.EndToEnd.StoredGraphRuns
    guard (!stored || arguments.size == 13)
    let after := if stored then body else arguments.back!
    let nested := closureGraph after
    let runtime ← routeRuntime? env (after.getArg! (if nested then 1 else 3))
    let scope := if nested then runtime.closuresScope else runtime.plainScope
    let start := if stored then "the stores of the values returned by the checked cell initializers"
      else "the checked source and Clight initializers"
    let extra := match wordReader? name arguments true with
      | some (reader, _) => wordScope ++ (if reader == ``DecimalBuilderRuns then decimalCallScope else "")
      | none => ""
    return ⟨if nested then #[nestedClosuresPremise] else #[], (scope.dropSuffix ".").toString ++
      s!". The claim covers every finite caller graph over the heap after {start} " ++
      "(HeapGraph.Extended). The construction preserves the initialized tables and supplies " ++
      "the target layout for shared objects, arrays, strings, closures, thunks, references and " ++
      "big numbers with positive single-threaded counts below saturation. " ++
      opaqueGraphScope ++ extra,
      .reached (.graph "HeapGraph" #[routeTiePremise])⟩
  else
  match name with
  -- The contract on the source primitives (the last argument) has a proved instance in the
  -- module that defines it: the fragment contracts at `literalPrimitives`
  -- (`Fragment.contract_literalPrimitives`), the byte laws `ByteTagSound` at the primitives of
  -- the source model (`Source.Model.prims_byteTagSound`).
  | `CertiLean.EndToEnd.TaggedImageRuns => do
      let runtime ← routeRuntime? env (← arguments[1]?)
      closed 5 #["TaggedBelow32 entry"]
        s!"{runtime.plainScope}, on well-formed constructor images \
          placed in any caller memory, including shared fields and roots, with boxed tags below 2^32" .image
  | `CertiLean.EndToEnd.ImageRuns => do
      let runtime ← routeRuntime? env (← arguments[1]?)
      closed 5 #[] s!"{runtime.plainScope}, on every well-formed \
        constructor image placed in any caller memory, including shared fields and roots and full-width \
        boxed scalars" .image
  | `CertiLean.EndToEnd.Refines => some ⟨#[], "every runtime interface", .any⟩
  | `CertiLean.EndToEnd.ObjectRefines =>
      some ⟨#[], "IsScalarRuntimeLayer.extend without lean_is_scalar", .any⟩
  | `CertiLean.EndToEnd.CallRefines | `CertiLean.EndToEnd.ModuleCallRefines =>
      some ⟨#[], dispatcher, .any⟩
  | `CertiLean.EndToEnd.ModuleCallRefinesAt | `CertiLean.Runtime.Header.Inline.Computes =>
      atArg 1 #[]
  | `CertiLean.EndToEnd.EntrySwitch.TagRuns =>
      let tag := #["ObjectTagDiscriminant at entry (a boxed tag below 2^32 or any constructor object)"]
      atArg 2 (if arguments[0]?.any (·.isConstOf ``Bool.false) then tag else tag ++ counts)
  | `CertiLean.EndToEnd.EntryCountedRefines | `CertiLean.EndToEnd.ModuleEntryCountedRefines =>
      some ⟨counts, dispatcher, .any⟩
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith => atArg 1 counts
  | `CertiLean.EndToEnd.OwnedPlacedRuns => do
      guard (arguments.size == 15)
      let runtime ← arguments[1]?
      return ⟨selected, runtimeText runtime ++
        ", with the original callee, pointer, tag and sharing conditions, from CountedPlacement " ++
        "histories with kept roots built by OwnedLayout. Constructors and closures consume " ++
        "their fields. Opaque objects including arrays and strings may be single-threaded " ++
        "with room for increments outside the kept roots, and must be saturated when reached " ++
        "by the release of those roots. Other memories require ArgumentsReady entry, CountsFit " ++
        "entry, CountsReady entry and EmbeddedClosureHeapRelation caller.", .reached .ownedPlaced⟩
  | `CertiLean.EndToEnd.ClosurePlacedRuns => do
      guard (arguments.size == 8)
      let runtime ← arguments[1]?
      return ⟨#[], runtimeText runtime ++
        ", under the same callee and code pointer hypotheses, from CountedPlacement histories " ++
        "at the module's code map, including opaque arrays and strings. Other memories require " ++
        "CountsReady entry and EmbeddedClosureHeapRelation caller.", .reached .closurePlaced⟩
  | `CertiLean.EndToEnd.PlacedRuns => do
      guard (!type.consumeMData.isForall && arguments.size == 7)
      let runtime ← arguments[1]?
      return ⟨#[], runtimeText runtime ++
        ", from CountedPlacement histories extending the initial memory with constructors, " ++
        "closures and fresh blocks with count stores for other objects (including arrays and " ++
        "strings, with opaque payloads). Other memories require CountsReady entry.",
        .reached .placed⟩
  | `CertiLean.EndToEnd.CountedReachedRuns =>
      (reachedRuns arguments).map fun (premises, scope, reached) =>
        ⟨premises, scope ++ countedReachedScopeUnder reached.others, .reached reached⟩
  | `CertiLean.EndToEnd.CountedStaticReachedRuns =>
      staticReachedRuns (arguments[9]?.bind prePremises?) arguments[5]? arguments[1]?
  | `CertiLean.EndToEnd.CountedStaticReachedRunsAt =>
      staticReachedRuns (some #[]) arguments[6]? arguments[2]?
  | `CertiLean.EndToEnd.FreshCellRuns =>
      (arguments[1]?.bind contractReachedScope?).map fun scope =>
        ⟨#[], scope ++ cellsReachedScope ++
          ", for all fresh constructor forests of the declared arity (FreshImage)", .start⟩
  | `CertiLean.EndToEnd.CountedClosedCellRuns | `CertiLean.EndToEnd.AfterStores =>
      match arguments.back?.bind prePremises?, arguments[1]? with
      | some premises, some runtime =>
          let scope? := match routeRuntime? env runtime with
            | some route => some route.plainScope
            | none => contractReachedScope? runtime
          let (later, memories) := if type.isAppOf ``AfterStores then
              (", and from every memory reached thereafter by placing closures and constructors \
                and writing scalar fields without modifying the reserved blocks", ClaimMemories.placed)
            else ("", ClaimMemories.start)
          scope?.map fun scope => ⟨premises, scope ++ cellsReachedScope ++ later, memories⟩
      | _, _ => none
  | ``BuilderRunsOver | ``StartupBuilderRunsOver => do
      let (reader, args) ← wordReader? name arguments false
      let _ ← initializerCells? env args
      let (premises, scope, scalars) ← afterCellsForm? env reader args
      let state := if reader == ``BuilderRuns then evaluatedCellsScope scalars
        else afterCellsScope scalars "constants and once cells" ++
          ". The source initializers run in dependency order."
      let first := if reader == ``DecimalBuilderRuns then decimalCallScope else ""
      return ⟨premises, scope ++ state ++ wordScope ++ first, .placed⟩
  | `CertiLean.EndToEnd.BuilderRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ evaluatedCellsScope scalars ++
        ". Static and newly allocated closures use the same program code pointers.", .placed⟩
  | `CertiLean.EndToEnd.OrderedBuilderRuns | `CertiLean.EndToEnd.DecimalBuilderRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let literal := if name == `CertiLean.EndToEnd.DecimalBuilderRuns then decimalCallScope else ""
      return ⟨premises, scope ++ afterCellsScope scalars "constants and once cells" ++
        ". The source initializers run from the checked static state in dependency order. " ++
        "Their Clight calls and stores use the same program code pointers as the reader." ++ literal,
        .placed⟩
  | `CertiLean.EndToEnd.OrderedRuns | `CertiLean.EndToEnd.EvaluatedOrderedRuns
  | `CertiLean.EndToEnd.NumberInit.Runs
  | `CertiLean.EndToEnd.DecimalStarts | `CertiLean.EndToEnd.DecimalRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let start := if (initializedClaimHeads true).contains name then
          ". The source initializers run from the checked static state in dependency order."
        else ", assuming the source initializers terminate in dependency order."
      let literal := if name == `CertiLean.EndToEnd.DecimalStarts ||
          name == `CertiLean.EndToEnd.DecimalRuns then decimalCallScope
        else if name == `CertiLean.EndToEnd.NumberInit.Runs then numberCallScope else ""
      return ⟨premises, scope ++ afterCellsScope scalars "constants and once cells" ++ start ++
        " Their Clight calls and stores place each value before it is read." ++ literal, .placed⟩
  | `CertiLean.EndToEnd.EvaluatedConstantRuns | `CertiLean.EndToEnd.EvaluatedStaticConstantRuns => do
      let _ ← initializerCells? env arguments true
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let reached := afterCellsScope scalars "constants and once cells"
      return ⟨premises, scope ++ reached ++ ". The direct initializers and then the once \
        initializers run from the initial memory in the source. Their calls and stores place \
        the returned values in C. This does not establish program startup.", .placed⟩
  | `CertiLean.EndToEnd.FilledConstantRuns | `CertiLean.EndToEnd.StaticConstantRuns => do
      let _ ← initializerCells? env arguments true
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      let reached := afterCellsScope scalars "constants and once cells"
      return ⟨premises, scope ++ reached ++ ", for all terminating source runs of the direct \
        initializers followed by the once initializers from the initial memory. Their calls and \
        stores place the returned values. This does not establish program startup.", .placed⟩
  | `CertiLean.EndToEnd.CountedFilledCellRuns | `CertiLean.EndToEnd.FilledCellRuns
  | `CertiLean.EndToEnd.StaticFilledRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ filledCellsScope scalars, .placed⟩
  | `CertiLean.EndToEnd.StaticModuleRunsAt => do
      let runtime ← routeRuntime? env (← arguments[2]?)
      return ⟨#[], runtime.scope ++ staticObjectsScope, .placed⟩
  | `CertiLean.EndToEnd.CountedEvaluatedCellRuns | `CertiLean.EndToEnd.EvaluatedCellRuns
  | `CertiLean.EndToEnd.EvaluatedStaticRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ evaluatedCellsScope scalars, .placed⟩
  | `CertiLean.EndToEnd.CountedNestedCellRuns =>
      match arguments.back?.bind prePremises?, arguments[1]?, arguments[2]? with
      | some premises, some runtime, some initRuntime => do
          let scope ← contractReachedScope? runtime
          let initializers ← initializersScope? initRuntime
          return ⟨premises, scope ++ cellsReachedScope ++ initializers, .start⟩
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
          .reached .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines =>
      atArg 1 (shaped ++ claimed ++ #["ScalarHeapReady caller"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith =>
      atArg 1 (shaped ++ claimed ++ #["ScalarHeapReady caller"] ++ countedAt6)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady and whose memory \
          is CountsReady at the headroom: saturated objects and single-threaded constructors \
          only, one thread", .any⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame and whose memory is CountsReady at the \
          headroom: saturated objects and single-threaded constructors only, one thread", .any⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines =>
      atArg 1 (tables ++ #["CountedArgumentsReady entry", "Persistent statics entry",
        "CountsReady entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines =>
      atArg 1 (tables ++ #["CountedArgumentsReady entry", "ConstructorsTagged entry",
        "ObjectTagDiscriminant arguments", "Persistent statics entry", "CountsReady entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨tables ++ #["CountedArgumentsReady entry", "Persistent statics entry"],
          runtimeText runtime ++ staticReachedScope, .reached .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨tables ++ #["CountedArgumentsReady entry", "ConstructorsTagged entry",
            "ObjectTagDiscriminant arguments", "Persistent statics entry"],
          runtimeText runtime ++ staticReachedScope, .reached .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady: saturated \
          objects and single-threaded constructors only, one thread" ++ staticReachedScope,
        .reached .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame: saturated objects and single-threaded \
          constructors only, one thread" ++ staticReachedScope, .reached .static⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesWith =>
      atArg 1 #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefines =>
      atArg 1 (#["ArgumentsReady entry", "CountsFit entry", "CountsReady entry",
        "EmbeddedClosureHeapRelation caller"] ++ selected)
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefines
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefinesTo =>
      atArg 1 (#["ArgumentsReady entry", "CountsFit entry", "ParametersSpines entry",
        "CountsReady entry", "EmbeddedClosureHeapRelation caller"] ++ selected)
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsRefines =>
      atArg 1 (#["ArgumentsReady entry", "CountsFit entry", "ParametersSpines entry",
        "CountsReady entry", "EmbeddedClosureHeapRelation caller", "MpzTied caller"] ++ selected)
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ParametersSpines entry"] ++ selected,
        runtimeText runtime ++ closureContractsReachedScope,
        .reached (.closure #["CountsFit entry", "MpzTied caller"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsLayoutRefines =>
      arguments[1]?.map fun runtime =>
        if arguments[12]?.any (emptyList env) then
          ⟨selected, runtimeText runtime ++ closureContractsLayoutScope,
            .reached (.layout #["MpzTied caller"])⟩
        else
          ⟨#["ParametersSpines entry"] ++ selected, runtimeText runtime ++ closureContractsSpinesLayoutScope,
            .reached (.layout #["MpzTied caller"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedInitialRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsFit entry",
          "CountsReady entry", "EmbeddedClosureHeapRelation caller"] ++ selected,
        runtimeText runtime ++ closureInitialScope, .any⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesInitialRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsFit entry",
          "ParametersSpines entry", "CountsReady entry", "EmbeddedClosureHeapRelation caller"] ++ selected,
        runtimeText runtime ++ closureInitialScope, .any⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedInitialRefines =>
      arguments[1]?.map fun runtime =>
        ⟨#["CountsReady entry", "EmbeddedClosureHeapRelation caller"],
          runtimeText runtime ++ closureInitialScope, .any⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry"] ++ selected,
        runtimeText runtime ++ closureReachedFitScope, .reached (.closure #["CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ParametersSpines entry"] ++ selected,
        runtimeText runtime ++ closureReachedFitScope, .reached (.closure #["CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines =>
      arguments[1]?.map fun runtime => ⟨selected, runtimeText runtime ++ closureUnkeptScope,
        .reached (.closure #["ArgumentsReady entry", "CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesUnkeptRefines =>
      arguments[1]?.map fun runtime => ⟨#["ParametersSpines entry"] ++ selected,
        runtimeText runtime ++ closureUnkeptScope,
        .reached (.closure #["ArgumentsReady entry", "CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines =>
      arguments[1]?.map fun runtime =>
        ⟨selected, runtimeText runtime ++ closureRootsScope, .reached .layout⟩
  | `CertiLean.EndToEnd.WrapperExecution =>
      arguments[2]?.map fun runtime => ⟨#[], runtimeText runtime ++
        " Source execution determines the forwarded arguments. Selected arguments and retained " ++
        "caller values must be roots of a heap reached by closure and constructor placements.", .placed⟩
  | `CertiLean.EndToEnd.ForwardedRuns =>
      arguments[2]?.map fun runtime => ⟨#[], runtimeText runtime ++ wrapperRootsScope, .placed⟩
  | `CertiLean.EndToEnd.ClosureWrapperRootsRefines =>
      arguments[2]?.map fun runtime => ⟨#["ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ wrapperRootsScope, .placed⟩
  | `CertiLean.EndToEnd.ClosureWrapperRootsUnder => do
      let premises ← forwardedPremises? (← arguments[12]?)
      arguments[2]?.map fun runtime => ⟨premises, runtimeText runtime ++ wrapperRootsScope, .placed⟩
  | `CertiLean.EndToEnd.AccumulatorRuns =>
      arguments[2]?.map fun runtime => ⟨#[], runtimeText runtime ++ accumulatorRootsScope, .placed⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRootsRefines =>
      arguments[2]?.map fun runtime => ⟨#["ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ accumulatorRootsScope, .placed⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRootsUnder => do
      let premises ← forwardedPremises? (← arguments[11]?)
      arguments[2]?.map fun runtime => ⟨premises, runtimeText runtime ++ accumulatorRootsScope,
        .placed⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRefines =>
      arguments[2]?.map fun runtime => ⟨#["ArgumentsReady on forwarded and retained values",
        "CountsFit at the room of the loop claim", "ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ " The loop returns an owned constructor. The caller may inspect " ++
          "its tag and retain a field under the joint ownership and count conditions.", .any⟩
  | `CertiLean.EndToEnd.ScalarWrapperRefines =>
      arguments[2]?.map fun runtime => ⟨#["ClosureEntryPre on forwarded arguments"],
        runtimeText runtime ++ " The wrapper initializes scalar constructors and forwards " ++
          "to a helper under its closure, ownership, spine and reference count conditions.", .any⟩
  | `CertiLean.EndToEnd.ClosureWrapperRefines =>
      arguments[1]?.map fun runtime => ⟨#["ClosureEntryPre on forwarded arguments"],
        runtimeText runtime ++ " The wrapper forwards to a helper under its closure, " ++
          "ownership, spine and reference count conditions.", .any⟩
  | `CertiLean.EndToEnd.LayoutPaths =>
      arguments[1]?.map fun runtime =>
        -- Its runs at the reached heaps have neither of the conditions `selected`, only its first part has them.
        ⟨#[], runtimeText runtime ++ closureRootsScope ++
          " and ParametersSpines entry outside the reached heaps. The original claim is retained.",
          .reached (.layout (#["ParametersSpines entry"] ++ selected))⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines =>
      arguments[1]?.map fun runtime => ⟨#["ParametersSpines entry"] ++ selected,
        runtimeText runtime ++ closureSpinesRootsScope, .reached .layout⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureReachedScope ++
        directApplicationScope type runtime body.appArg!, .reached .closure⟩
  | `CertiLean.EndToEnd.GroundCallRefines => some ⟨#[placedPremise], dispatcher,
      .any⟩
  | `CertiLean.EndToEnd.StaticCallRefines => some ⟨#["StaticValues.Placed caller"], dispatcher,
      .any⟩
  | `CertiLean.EndToEnd.StaticCallRefinesAt =>
      some ⟨#[placedAtPremise], dispatcher, .any⟩
  | `CertiLean.EndToEnd.Closing.Replicated.DirectRuns =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        reader, from program entry with the array marking walk and release, excluding lock acquisition",
        .start⟩
  | `CertiLean.EndToEnd.Closing.Replicated.RecordRuns =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        record initializer and reader, from program entry with both marking walks and releases, \
        excluding lock acquisition", .start⟩
  | `CertiLean.EndToEnd.Closing.Replicated.Runs =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        record initializer, forwarding initializer and reader, from program entry with all \
        three marking walks and releases, excluding lock acquisition", .start⟩
  | `CertiLean.EndToEnd.Closing.Pack.ChainReturns =>
      some ⟨#[], s!"{dispatcher} with the array runtimes for array stages, from initial \
        memory through publication stores to the warm getter, excluding lock acquisition", .start⟩
  | `CertiLean.EndToEnd.Closing.Pack.ReadReturns =>
      some ⟨#[], s!"{dispatcher} with the array runtimes for array stages, from initial \
        memory through publication stores and the module initializer's assignments to the \
        constant, excluding lock acquisition", .start⟩
  | `CertiLean.EndToEnd.Closing.TaggedPublication.Runs =>
      some ⟨#[], s!"{dispatcher}, warm reader after the tagged literal and forwarding \
        initializers run from program entry and publish both cells, excluding lock acquisition",
        .start⟩
  | `CertiLean.EndToEnd.Closing.StaticPublication =>
      some ⟨#[], s!"{dispatcher}, warm reader after the initializer returns an opaque static \
        pointer from program entry and the cell is published, excluding lock acquisition", .start⟩
  | `CertiLean.EndToEnd.OnceCallRefines => some ⟨warm, dispatcher, .any⟩
  | `CertiLean.EndToEnd.OnceNestedCellRuns =>
      (arguments[2]?.bind initializersScope?).map fun initializers =>
        ⟨#[], s!"{dispatcher}, from the initial memory with each once cell holding the value its \
          initializer computes from the cells it reads{initializers}", .start⟩
  | `CertiLean.EndToEnd.OnceInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program", .start⟩
  | `CertiLean.EndToEnd.OnceInitialRefinesAt =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcherAt, from the initial memory of the program", .start⟩
  | `CertiLean.EndToEnd.OnceObjectInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program", .start⟩
  | `CertiLean.EndToEnd.OnceObjectNestedRefines => do
      let argument ← arguments[1]?
      let depth ← argument.rawNatLit? <|> argument.nat?.filter (fun numeral => argument == mkNatLit numeral)
      closed 9 #["stored values at the declared once cells are objects of their IR types"]
        s!"EndToEnd.onceColdDispatcherAt at depth {depth}, \
          from the initial memory with empty source cells; refinement of terminating source runs \
          at matching cold or warm cells" .start
  | `CertiLean.EndToEnd.OnceObjectScalarRefines => do
      let argument ← arguments[1]?
      let depth ← argument.rawNatLit? <|> argument.nat?.filter (fun numeral => argument == mkNatLit numeral)
      closed 10 #["stored values at the declared object once cells are objects of their IR types"]
        s!"EndToEnd.onceColdDispatcherAt at depth {depth}, \
          from the initial memory with empty source cells and the fixed stored values of the claim \
          at its scalar once cells; refinement of terminating source runs at matching cold or warm \
          cells" .start
  | `CertiLean.EndToEnd.OnceCellsCallRefinesWarm =>
      arguments[0]?.map fun premise => ⟨warmPremises env 4 premise ++
          #["typed: GeneratedValueType (value c) τ", "stored: IsObject (value c)",
            "tagged: each static read holds a tagged scalar and has another name than the initializer"],
        "EndToEnd.onceColdDispatcher, with the once cell read cold or warm", .any⟩
  | `CertiLean.EndToEnd.WarmCallRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise, dispatcher, .any⟩
  | `CertiLean.EndToEnd.WarmCountedRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise ++ counts, dispatcher, .any⟩
  | `CertiLean.EndToEnd.WarmCountedRefinesAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime, .any⟩
      | _, _ => none
  | `CertiLean.EndToEnd.WarmCountedStaticReachedAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise, runtimeText runtime ++ staticReachedScope,
            .reached .static⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime => some ⟨warmPremises env 4 premise, runtimeText runtime, .any⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime, .any⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedStaticReachedAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise, runtimeText runtime ++ staticReachedScope,
            .reached .static⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.ReadStatics =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory with checked static objects \
          and every memory reached by placing closures and constructors and writing scalar \
          fields without modifying the pointer globals", .placed⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and source heap of checked \
          closure statics with only boxed scalar captures", .start⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state", .start⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleClosedCellRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state with \
          each once cell holding the value its initializer returns", .start⟩
  | `CertiLean.EndToEnd.GroundInitialRefines | `CertiLean.EndToEnd.GroundStringInitialRefines
  | `CertiLean.EndToEnd.GroundStringInitialRuns
  | `CertiLean.EndToEnd.GroundConstructorInitialRefines
  | `CertiLean.EndToEnd.GroundConstructorInitialRuns
  | `CertiLean.EndToEnd.GroundValueConstructorInitialRuns =>
      some ⟨#[], "EndToEnd.dispatcher at the initial memory", .start⟩
  | `CertiLean.EndToEnd.GroundCallerRefines =>
      some ⟨#[], "EndToEnd.dispatcher after caller allocations extending the initialized world, \
        with all original blocks preserved (PreservesExistingBlocks)", .reached .kept⟩
  | `CertiLean.EndToEnd.ContractCallRefines | `CertiLean.EndToEnd.ContractModuleCallRefines =>
      some ⟨#[], contract, .any⟩
  | `CertiLean.EndToEnd.ContractOnceCallRefines
  | `CertiLean.EndToEnd.ContractOnceModuleCallRefines => some ⟨warm, contract, .any⟩
  | `CertiLean.EndToEnd.ContractTablesModuleCallRefines =>
    some ⟨listTables, contract, .any⟩
  | `CertiLean.EndToEnd.ContractTablesValueInitialRuns =>
    some ⟨#[], s!"{contract}, from the initial memory and the initial source state", .start⟩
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
        {if atClaim then " at the runtime interfaces of the claim" else ""}", .start⟩
  | `CertiLean.EndToEnd.CountedContractCallRefines
  | `CertiLean.EndToEnd.CountedContractModuleCallRefines => some ⟨counts, contract, .any⟩
  | `CertiLean.EndToEnd.CountedDropsModuleCallRefines => some ⟨counts.push big, contract, .any⟩
  | `CertiLean.EndToEnd.CountedDropsTablesModuleCallRefines =>
    some ⟨listTables ++ counts.push big, contract, .any⟩
  | `CertiLean.EndToEnd.CountedMarkedTablesModuleCallRefines =>
    some ⟨listTables ++ counts.push marked, contract, .any⟩
  | `CertiLean.EndToEnd.DeepSetsModuleCallRefines =>
      some ⟨counts.push deep, contract, .any⟩
  | `CertiLean.EndToEnd.ContractCallRefinesTied
  | `CertiLean.EndToEnd.ContractModuleCallRefinesTied =>
      arguments[1]?.map fun runtime => ⟨#[],
        if runtime.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher then contract
        else s!"statement {name} at {runtimeText runtime}", .any⟩
  | `CertiLean.EndToEnd.HeaderContractCallRefines
  | `CertiLean.EndToEnd.HeaderContractModuleCallRefines =>
      some ⟨#[], "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderCountedContractModuleCallRefines =>
      some ⟨counts, "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsModuleCallRefines =>
      some ⟨counts.push big, "generated-main data runtime with the assumed big-number contracts",
          .any⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines =>
      some ⟨counts.push deep,
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderContractOnceCallRefines
  | `CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines =>
      some ⟨warm, "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines =>
      some ⟨shapedAt 2 ++ #["CountsReady caller", "MpzTied caller"] ++ warmAt 1,
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.CoveredContractCallRefines =>
      some ⟨#["CoveredFact entry", "CountsReady caller", "1 + (headroom + budget) < 2 ^ 31",
          "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderContractShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderContractScalarShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderContractMemberCallRefines =>
      some ⟨shapedAt 1 ++
          (if binderTypeIs env head 2 `CertiLean.Simulation.Concrete.Heap.ClaimContext &&
              arguments[2]?.any (emptyContext env ``List.nil) then #[]
            else #["ParametersClaimed entry"]) ++
          #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines =>
      some ⟨shapedAt 2 ++ #["CountsReady caller", "MpzTied caller"] ++
          (if arguments[4]?.any (emptyList env) then #[] else #[placedAtPremise]) ++
          (if arguments[5]?.any (emptyList env) then #[] else warm),
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderWarmShapedStaticInitialRuns =>
      some ⟨shapedAt 5, "generated-main data runtime with the assumed big-number contracts, from \
        the initial memory of the program", .start⟩
  | `CertiLean.EndToEnd.HeaderContractTypedCallRefines =>
      some ⟨ofTypes ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.NatArithDigits => some ⟨#["MpzTied caller"], "LP64 dispatcher projection identifiers and the Nat arithmetic family" ++ digitsScope, .any⟩
  | `CertiLean.EndToEnd.IntArithDigits => some ⟨#["MpzTied caller"], "LP64 dispatcher projection identifiers and the Int arithmetic family" ++ digitsScope, .any⟩
  | `CertiLean.EndToEnd.HeaderNatArithDigits => some ⟨#["MpzTied caller"], "inline closure header projection identifiers and the Nat arithmetic family" ++ digitsScope, .any⟩
  | `CertiLean.EndToEnd.HeaderIntArithDigits => some ⟨#["MpzTied caller"], "inline closure header projection identifiers and the Int arithmetic family" ++ digitsScope, .any⟩
  | `CertiLean.EndToEnd.NatArithCallRefines => some ⟨#[], natArithScope, .any⟩
  | `CertiLean.EndToEnd.NatArithModuleCallRefines =>
      closed 5 #[] (natArithScope ++ ", at the MPZ ghost tied to the entry world and heap")
  | `CertiLean.EndToEnd.NatArithOnceModuleCallRefines => some ⟨warm, natArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedNatArithCallRefines
  | `CertiLean.EndToEnd.CountedNatArithModuleCallRefines => some ⟨counts, natArithScope, .any⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, natArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natArithScope, .any⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatAbsCallRefines =>
      some ⟨counts.push big, natAbsCallScope, .any⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines =>
      some ⟨counts.push big, natArithCallScope, .any⟩
  | `CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, natArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderNatArithCallRefines => some ⟨#[], headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderNatArithModuleCallRefines =>
      closed 5 #[] (headerNatArithScope ++ ", at the MPZ ghost tied to the entry world and heap")
  | `CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines => some ⟨warm, headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderNatArithShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"], headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderNatArithScalarShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderContractShapedModuleCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", .any⟩
  | `CertiLean.EndToEnd.HeaderNatArithShapedModuleCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"], headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, natArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithModuleCallRefines =>
      some ⟨counts, headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithScalarCallRefines =>
      some ⟨(counts.push big).push "ScalarHeapReady caller", headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, headerNatArithScope, .any⟩
  | `CertiLean.EndToEnd.IntArithCallRefines | `CertiLean.EndToEnd.IntArithModuleCallRefines =>
      some ⟨#[], intArithScope, .any⟩
  | `CertiLean.EndToEnd.IntArithOnceCallRefines
  | `CertiLean.EndToEnd.IntArithOnceModuleCallRefines => some ⟨warm, intArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedIntArithCallRefines => some ⟨counts, intArithScope, .any⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines =>
      some ⟨counts.push big, intArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedDropsIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, intArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedNatAbsCallRefines => some ⟨counts, natAbsScope, .any⟩
  | `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natAbsScope, .any⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natArithNatAbsScope, .any⟩
  | `CertiLean.EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natIntArithScope, .any⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines =>
      some ⟨counts.push big, natIntArithScope, .any⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines =>
      some ⟨counts.push big, natCallIntArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderIntArithCallRefines => some ⟨#[], headerIntArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderIntArithOnceCallRefines => some ⟨warm, headerIntArithScope, .any⟩
  | `CertiLean.EndToEnd.IntBuilderCallRefines =>
      arguments[2]?.bind fun base =>
        (contractBaseScope? (mkApp (mkConst `CertiLean.Tactic.Header.IntArithRun.extend) base)).bind
          fun scope => closed 5 (warm ++ counts ++
            #["HeapImage.WellFormed entry", "ImageUnshared entry []"]) scope
  | `CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, headerIntArithScope, .any⟩
  | `CertiLean.EndToEnd.CountedMarkedNatAbsTables =>
      some ⟨listTables ++ counts.push marked, natAbsScope, .any⟩
  | `CertiLean.EndToEnd.CountedMarkedIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push marked, intArithScope, .any⟩
  | `CertiLean.EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push marked, headerIntArithScope, .any⟩
  | `CertiLean.EndToEnd.ArrayCallRefines => some ⟨gatedArrayPremises, gatedArrayScope, .any⟩
  | `CertiLean.EndToEnd.NatCallRefines | `CertiLean.EndToEnd.NatModuleCallRefines =>
      some ⟨#[], natCallScope, .any⟩
  | `CertiLean.EndToEnd.ByteArrayCallRefines | `CertiLean.EndToEnd.ByteArrayModuleCallRefines =>
      some ⟨#[bytesPremise], byteArrayCallScope, .any⟩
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
      some ⟨premises, s!"{base} with read-only runtime contracts and owned releases", .any⟩
  | `CertiLean.EndToEnd.CountedArrayCallRefines =>
      some ⟨gatedArrayPremises.push "CountsReady caller", gatedArrayScope, .any⟩
  | `CertiLean.EndToEnd.ArrayCallRefinesAt =>
      arguments[1]?.map fun runtime =>
        ⟨gatedArrayPremises, s!"{runtimeText runtime}, {gatedTieScope}", .any⟩
  | `CertiLean.EndToEnd.ArrayModuleCallRefines => some ⟨gatedArrayPremises, gatedArrayScope, .any⟩
  | `CertiLean.EndToEnd.CountedArrayModuleCallRefines =>
      some ⟨gatedArrayPremises.push "CountsReady caller", gatedArrayScope, .any⟩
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
          some ⟨premises, s!"EndToEnd.dispatcher{scope}", .any⟩
      | some (some `CertiLean.EndToEnd.headerArrayRuntime) =>
          some ⟨premises, s!"generated-main data runtime{scope}", .any⟩
      | _ => none
  | `CertiLean.EndToEnd.ArrayModuleCallRefinesAt =>
      arguments[1]?.map fun runtime =>
        ⟨gatedArrayPremises, s!"{runtimeText runtime}, {gatedTieScope}", .any⟩
  | `CertiLean.EndToEnd.ArrayContractCallRefines => some ⟨arrayPremises, contractArrayScope, .any⟩
  | `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[marked, readPremise], contractArrayScope, .any⟩
  | `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[marked, readPremise], headerContractArrayScope, .any⟩
  | `CertiLean.EndToEnd.ReleasedModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ releasedPremises ·, contractArrayScope, .any⟩)
  | `CertiLean.EndToEnd.HeaderReleasedModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ releasedPremises ·, headerContractArrayScope, .any⟩)
  | `CertiLean.Tactic.Header.Inline.GraphRefines => do
      -- The field `headerRow` of the report states the platform premise (`headerPlatform`).
      guard ((leadingBinders type).all (CertiLean.Tactic.Header.isPlatformPremise ·.2) && arguments.size == 3)
      -- What the construction of the memory leaves of the tie is about the ghost of the contracts.
      let ghosts ← match arguments[2]!.consumeMData.constName? with
        | some `CertiLean.Tactic.Header.Inline.Untied => some ""
        | some `CertiLean.CompCert.V318.Concrete.Runtime.MpzTied =>
          some ", at every ghost of the route with the MPZ tie at the constructed heap"
        | _ => none
      return ⟨#[], "every program defining the inline function and its calls as in lean.h, " ++
        "with the data layers and contracts of its external calls" ++ ghosts ++
        ", on each source step over a graph of caller objects built from the empty heap " ++
        "(HeapGraph.Extended). The target heap is constructed. No array, scalar array or string " ++
        "of the graph has the linear mark (the bit 0x80 of m_other). " ++ opaqueGraphScope,
        .reached (.graph "HeapGraph.Extended" #[routeTiePremise])⟩
  | `CertiLean.EndToEnd.GraphRuns | `CertiLean.EndToEnd.StaticGraphRuns => do
      let statics := name == `CertiLean.EndToEnd.StaticGraphRuns
      guard (arguments.size == if statics then 9 else 7)
      let start := if statics then "the checked static objects" else "the empty initial world"
      let runtime ← routeRuntime? env arguments[if statics then 4 else 2]!
      return ⟨if runtime.nested && asksCallbacks type then #[nestedClosuresPremise] else #[],
        runtime.scope ++ s!", for every finite source graph built over {start} " ++
          "(HeapGraph.Extended), with sharing, single-threaded counts, constructors, closures, " ++
          "arrays, strings, thunks, references and big numbers. The target heap is " ++
          "constructed. " ++ opaqueGraphScope,
        .reached (.graph "HeapGraph.Extended" #[routeTiePremise])⟩
  | `CertiLean.EndToEnd.BuiltRuns => do
      guard (arguments.size == 9)
      let held := arguments[2]!.consumeMData
      let runtime ← routeRuntime? env arguments[4]!
      guard (held.isAppOfArity ``CertiLean.EndToEnd.Closing.TablesWarm 5 ||
        held.getLambdaBody.isConstOf ``True)
      let premises := warmPremises env 4 held
      let pointed := type.find? (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.CodePointers)
      let premises := if pointed.isSome then premises.push "CodePointers program context codes"
        else premises
      return ⟨if runtime.nested && asksCallbacks type then premises.push nestedClosuresPremise
          else premises,
        runtime.scope ++ ", from and into held heaps (HeapHeld), for terminating typed source runs " ++
          "with related and cast target arguments", .any⟩
  | `CertiLean.EndToEnd.HeaderLinearModuleCallRefines =>
      return ⟨(counts ++ routePremises (← arguments[0]?)).push
        "ArrayLinearCall.Header on every counted array (source or marked byte and writable carrier)",
        (← route?).plainScope, .any⟩
  | `CertiLean.EndToEnd.HeaderRouteModuleCallRefines =>
      return ⟨counts ++ routePremises (← arguments[0]?), (← route?).plainScope, .any⟩
  | `CertiLean.EndToEnd.HeaderReadableTables =>
      -- Stored initializers retain the string bytes and fix the code map to noCode.
      return ⟨listTables ++ counts ++ routePremises (← arguments[0]?),
        (← route?).plainScope ++ ", with readable strings and the code map noCode", .any⟩
  | `CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines
  | `CertiLean.EndToEnd.HeaderRouteBuiltModuleCallRefines =>
      return ⟨listTables ++ counts ++ routePremises (← arguments[0]?), (← route?).plainScope, .any⟩
  | `CertiLean.EndToEnd.HeaderRouteDirectModuleCallRefines => do
      let conditions := listTables ++ counts ++ routePremises (← arguments[0]?)
      return ⟨conditions ++ #[directCallsText, allPointersText],
        (← route?).plainScope ++ " with direct closure applications" ++
          directApplicationsText true ++ symbolPointersText, .any⟩
  | `CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines =>
      return ⟨(listTables ++ counts ++ routePremises (← arguments[0]?)).push nestedClosuresPremise,
        (← route?).closuresScope, .any⟩
  | `CertiLean.EndToEnd.HeaderArrayContractCallRefines =>
      some ⟨arrayPremises, headerContractArrayScope, .any⟩
  | `CertiLean.EndToEnd.ArrayGroundCallRefines =>
      some ⟨arrayPremises.push placedPremise, arrayScope, .any⟩
  | `CertiLean.EndToEnd.ArrayStaticCallRefines =>
      some ⟨arrayPremises.push placedAtPremise, arrayScope, .any⟩
  | `CertiLean.EndToEnd.ArrayStaticModuleCallRefines =>
      some ⟨arrayPremises.push placedAtPremise, arrayScope, .any⟩
  | `CertiLean.EndToEnd.CountedArrayStaticModuleCallRefines =>
      some ⟨(arrayPremises.push placedAtPremise).push "CountsReady caller",
        arrayScope, .any⟩
  | `CertiLean.EndToEnd.ArrayGroundStringInitialRuns
  | `CertiLean.EndToEnd.ArrayGroundValueInitialRuns =>
      some ⟨#[], s!"{arrayScope}, from the initial memory and the initial source state", .start⟩
  | `CertiLean.EndToEnd.Cached.Initialized => do
      let (_, runtime) ← cachedInitialization? env quantifiedType
      some ⟨#[], s!"ordered initializer calls and stores from the initial memory at \
        {runtime.plainScope}, then the getter in every runtime from the resulting memory, \
        excluding lock acquisition", .start⟩
  | `CertiLean.EndToEnd.Cached.WarmTotal =>
      some ⟨#["Warm object cell holding the placed graph of the checked initializer replay"],
        "every runtime interface", .any⟩
  | `CertiLean.Source.Claim.TotalCorrect =>
      some ⟨#[], "statement CertiLean.Source.Claim.TotalCorrect", .any⟩
  | `CertiLean.EndToEnd.IOPublication.Selected => do
      guard (!quantifiedType.consumeMData.isForall && arguments.size == 3)
      let .lit (.strVal slot) := arguments[2]! | none
      some ⟨#[], s!"The emitted initialization section calls the registered action, tests the \
        error result and places the assignment to {slot} on the success path.", .any⟩
  | `CertiLean.EndToEnd.IOPublication.Supplier.Initializes => do
      guard (!quantifiedType.consumeMData.isForall && arguments.size == 2)
      guard (arguments[1]!.isAppOfArity ``Prod.mk 4)
      some ⟨#[], "the registered IO initializer of this global, after the ordered calls from \
        initial memory, for every runtime satisfying its contracts and every foreign answer \
        relation. Every returning execution has a Clight call. The store is proved for \
        eight-byte replies decoding below 2^63, and fitting IO errors return before the store", .start⟩
  | `CertiLean.EmitC.ToClight.GroundRefines => some ⟨#[], groundRefinesScope, .start⟩
  | `CertiLean.EndToEnd.Closing.GroundClaim => some ⟨#[], groundRefinesScope, .start⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigCallRefinesFromAtPrims =>
      let room := ((arguments[0]?.bind (·.consumeMData.nat?)).map toString).getD "headroom"
      arguments[3]?.map fun base =>
        let runtime := match base.consumeMData with
          | .lam _ _ result _ =>
              if result.hasLooseBVars then "every runtime interface" else runtimeText result
          | other => runtimeText other
        ⟨#["OwnedLocalsReady entry", "DropsBig entry", s!"CountsReady {room} caller",
            "MpzTied caller"],
          s!"{runtime} with the assumed big-number contracts", .any⟩
  | _ => none

/-- The stated assumptions (`@[certilean_assumption]`, `Assumption.assumptionsIn`) of the
statements of the theorems `claims`, each once, in the order of `claims`. A name without a constant
has none. -/
def claimAssumptions (env : Environment) (claims : List Name) : Array Name :=
  CertiLean.Assumption.assumptionsIn env <|
    claims.eraseDups.filterMap fun n => (env.find? n).map (·.type)

/-- Each theorem of `claims` whose statement has stated assumptions, with these
(`claimAssumptions`). The report takes for `claims` those that a verdict lists and those that its
certification added (`addedTheorems`), so it says of every theorem what it assumes. Few functions
have such a theorem, so one search through all the statements comes first. -/
def assumingClaims (env : Environment) (claims : List Name) : Array (Name × Array Name) :=
  if (claimAssumptions env claims).isEmpty then #[] else
    claims.eraseDups.toArray.filterMap fun claim =>
      let assumptions := claimAssumptions env [claim]
      if assumptions.isEmpty then none else some (claim, assumptions)

/-- The names of the theorems that one certification added to the certifying environment, read
off the environments `before` and `after` it: every theorem of `after` that `before` lacks, other
than the constants of the module that it copied (`copied`). Its claims, the facts and the claims of
the nested certificates and initializers that it proves (`NestedCells.certifyCell`) and the
grafted claims of a second decision are among them, whatever the step that added them; for
`claimTheorem` and `assumingClaims`. -/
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

/-- Copying a closure takes a code pointer even when the caller supplied it. -/
private def PointerValues (code : Name → CertiLean.CompCert.V318.Concrete.Value) : Prop :=
  ∀ f, ∃ b o, code f = .pointer b o

/-- The premise that the report names for the hypothesis `domain`, for the ones that the head of a
conclusion does not state: `ApplicationsReturnConstructors` (closure applications return
constructors), `ArgumentClosuresRun` and `RouteForeignClosures` (`foreignClosuresPremise`: the calls
of the closures that the module does not build itself are runs of C functions),
`RouteForeignClosuresAt` at each nesting depth up to a bound (`nestedClosuresPremise`: the same for
the calls of each depth), and `BuiltClosuresRun` (`builtClosuresPremise`: so are those of the
closures that it builds of functions that it does not certify), `PointerValues` when the code map
must give a pointer for every name, and of a total claim over every base of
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
  else if domain.isForall &&
      ((template% PointerValues).instance? domain).any (fun args => args[0]?.any Expr.isBVar) then
    some allPointersText
  else if domain.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn 1 &&
      domain.appArg!.isBVar then
    some excludedPremise
  else do
    let ((form, _), _) ← runHypothesis? domain
    if form == ``CertiLean.EndToEnd.RouteForeignDirect then return directCallsText
    guard (form == ``CertiLean.EndToEnd.RouteForeignClosuresAt)
    return nestedClosuresPremise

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
    -- The template compares the complete statement, including the
    -- quantified implementation family and its agreement hypothesis.
    -- Keep both binders unclassified for every other statement.
    else if (domain.getForallBody.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls.Implementation ||
        domain.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls.Imports.Agreement 3) &&
        (OpenScope.form? env type).isSome then
      kind := .named
    else if domain.getForallBody.isAppOfArity
          ``CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess.Callbacks 10 &&
        (ProcessScope.form? env type).isSome then
      kind := .named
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

/-- The premise of a claim that is about one relation between the foreign calls and their answers
(`Answers.fixed`). Its scope says the same (`oneAnswersScope`). -/
def fixedAnswersPremise : String :=
  "one relation of answers (the claim is about one relation between the foreign calls and their answers and \
    not about every one; at a relation without answers it says nothing about a run with such a call)"

/-- The premise for the binder `name` of the type `domain`, for which the report has no text: the name of its head. -/
def unlistedText (name : Name) (domain : Expr) : String :=
  unlistedPremise ++ (domain.getForallBody.consumeMData.getAppFn.constName?.getD name).toString

/-- Claims whose initializer runs have been checked in the source. -/
def evaluatedClaimHeads : List Name :=
  ``CertiLean.EndToEnd.PublicationRuns ::
  ``CertiLean.EndToEnd.CheckedStartup :: (CountedRoute.builderGraphs.map Prod.fst ++ initializedClaimHeads true)

/-- Does this theorem state that the initializers run? Strip only the leading binders. -/
def evaluatedRun (type : Expr) : Bool :=
  evaluatedClaimHeads.any type.consumeMData.getForallBody.consumeMData.isAppOf

/-- The unclassified hypotheses, plus the premise for a fixed answer relation.
A width test is meaningful for a checked initializer run. An unrelated equality
keeps its ordinary unclassified label, even if it mentions the same width. -/
def unlistedPremises (env : Environment) (claim : Name) (type : Expr)
    (fixed : Bool := Answers.fixed env type) : Array String :=
  ((unlistedBinders env claim type).map fun (name, domain) =>
    if CertiLean.Tactic.Header.isPlatformPremise domain &&
        (evaluatedRun type || (lp64Graph? (Answers.opened type)).isSome) then
      "System.Platform.numBits = 64"
    else unlistedText name domain) ++
    if fixed then #[fixedAnswersPremise] else #[]

/-- `form` with the premises `others` at any other memory than its reached ones, in the runtime scope
too, whose text ends with them (`countedReachedScopeUnder`, `staticReachedScopeUnder`). -/
def ClaimForm.withOthers (form : ClaimForm) (others : Array String) : ClaimForm :=
  match form.memories with
  | .reached reached =>
      let under (premises : Array String) := "under " ++ " and ".intercalate premises.toList
      { form with
        scope := form.scope.replace (under reached.others) (under others)
        memories := .reached { reached with others } }
  | _ => form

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
      let name ← ["_reached_complete", "_reached", "_word_graph", "_graph", "_graph_lp64"].findSome? (name.dropSuffix? ·)
      -- A published proof can be the counted decision's theorem verbatim.
      -- Its fallback premises belong to that reader, even when the first
      -- decision stated a different theorem at the same public prefix.
      let parent := match env.find? selected with
        | some (.thmInfo info) =>
          let retry := parent ++ `again
          if info.value.isConstOf (selected.replacePrefix parent retry) then retry else parent
        | _ => parent
      claimForm? env (← env.find? (.str parent name.toString)).type
    match general? with
    | some general => form.withOthers general.premises
    | none => form

/-- The premise that the report gives a claim from the start of the program (`ClaimMemories.start`,
`ClaimMemories.placed`) when the function takes an object that its memories cannot hold
(`ClaimForm.covers`, `ClaimForm.withTaken`). -/
def startPremise : String :=
  "only from the start of the program (its initial memory, or after its initializers), before a \
    caller has made an object of a type that the function takes"

/-- The premise that the report gives a claim on constructor images (`ClaimMemories.image`) when the function
takes an object that no image holds. -/
def imagePremise : String :=
  "every argument is built from constructor objects, boxed scalars and numbers that fit into a tagged \
    word (ImageArguments)"

/-- Whether some memory of the claim can hold what a function that takes `takes` is called with. The
memories of `ClaimMemories.start` hold no object of a caller, those of `ClaimMemories.image` its
constructor objects, those of `ClaimMemories.placed` and most
reached memories its constructor objects and closures, and only the memories of `ClaimMemories.any` and
the reached ones with `ReachedMemories.everyKind` its strings, arrays, thunks and references too. The
report separately checks for tasks. For numbers and scalars this test always passes: the domains
describe the restrictions on big numbers and hidden arrays (`domainsAt`). The `builtMemories` domain
records the layout restrictions of a held heap. -/
def ClaimForm.covers (form : ClaimForm) : Takes → Bool
  | .numbers => true
  | .objects _ => form.memories != .start
  | .arrays => match form.memories with
    | .any => true
    | .reached reached => reached.everyKind
    | .start | .placed | .image => false

/-- The memories that the claim `claim` starts from: those of its form (`claimFormOf?`), and for a
claim from argument trees (`treesForm?`) of the counted route the ones laid out from the initial
world. -/
def claimMemories (env : Environment) (claim : Name) : ClaimMemories :=
  match env.find? claim with
  | none => .any
  | some info => match claimFormOf? env claim info.type with
    | some form => form.memories
    | none =>
        if (withoutLets info.type).getForallBody.consumeMData.isAppOf ``CertiLean.EndToEnd.CountedTreeRuns
        then .placed else .any

/-- `form` for a function that takes `takes`. When its memories cannot hold them
(`ClaimForm.covers`), the claim says nothing there of such a call. Its premises are then those at
any other memory too, and `startPremise` or `imagePremise` when it has no part at another memory. So the report never
takes a claim that covers no such call for one without premises. -/
def ClaimForm.withTaken (form : ClaimForm) (takes : Takes) : ClaimForm :=
  if form.covers takes then form else
    let more := match form.memories with
      | .reached reached => reached.others
      | .image => #[imagePremise]
      | _ => if form.premises.isEmpty then #[startPremise] else #[]
    { form with premises := form.premises ++ more.filter (!form.premises.contains ·) }

/-- What the scope of a claim over `closureRuntime` adds: the claim is at every bound on the nesting
of the calls of the closures that the module builds. Empty for a claim over another runtime. -/
def closureNestingScope (type : Expr) : String :=
  let nested := type.find? (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.closureRuntime)
  if nested.isSome then
    "; at every bound on the nesting of the calls of the closures that the module builds"
  else ""

/-- Whether the statement `type` is about the program of a C file together with the inline function
`lean_uint64_to_nat` of `lean.h` and the declaration of `lean_big_uint64_to_nat`: an input of the
certificate that it names (`certificateInputs`) is `Closing.Input.withWords` of the input of the C
file. -/
def addsWords (env : Environment) (type : Expr) : Bool :=
  (certificateInputs env type).any fun input => ((env.find? input).bind (·.value?)).any
    (·.isAppOf ``CertiLean.EndToEnd.Closing.Input.withWords)

/-- The two entries that such a program adds (`Closing.wordEntries`), in words, with the literals
that Lean's C code gives to the function and those of them that a claim has. -/
def wordsText : String :=
  "the inline function lean_uint64_to_nat of lean.h, which the C code calls for a natural literal \
    n with 2 ^ 32 <= n < 2 ^ 64 (the claim has those with n < 2 ^ 63, on LP64), and the \
    declaration of lean_big_uint64_to_nat, which that function calls for n >= 2 ^ 63"

/-- What the scope of a claim adds when it is about such a program (`addsWords`). Empty for a claim
about the program of the C file alone. -/
def wordsScope (env : Environment) (type : Expr) : String :=
  if addsWords env type then
    s!"; in the program of the C file and {wordsText}"
  else ""

/-- Inspect the statement, including the definitions of its refinement predicates and
runtimes. The size-based number model uses the extent of a block. The Nat call model
allows every answer of its contract. A theorem name alone does not distinguish them. -/
def olderRuntime (env : Environment) (type : Expr) : Bool := Id.run do
  let mut pending := type.getUsedConstants
  let mut seen : NameHashSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if name == ``CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withWord ||
        name == ``CertiLean.EndToEnd.natCallRuntime then return true
    if seen.contains name then continue
    seen := seen.insert name
    unless (`CertiLean.EndToEnd).isPrefixOf name || name.components.contains `certified do continue
    let some (.defnInfo info) := env.find? name | continue
    let result := info.type.getForallBody.consumeMData
    unless result == .sort .zero ||
        result.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.Interface ||
        result.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost do continue
    pending := pending ++ info.value.getUsedConstants
  return false

/-- State the interpretation of contract calls beside each theorem that uses it. -/
def olderScope (env : Environment) (type : Expr) : String :=
  if olderRuntime env type then
    "; in a model that permits every outcome of each number contract"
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
      let fixed := Answers.fixed env info.type
      match (claimFormOf? env selected info.type).map (·.withTaken takes) with
      | some form => ((some (form.premises ++
          (namedRunPremises info.type ++ unlistedPremises env selected info.type fixed).filter
            (!form.premises.contains ·)),
          form.scope ++ closureNestingScope info.type ++ wordsScope env info.type ++ olderScope env info.type ++
            ImportScope.answers env info.type fixed),
          form.reached?)
      | none => match (treesForm? env info.type).orElse fun _ =>
          returnsForm? (isClaimVariable env selected) info.type with
        | some (premises, scope) =>
            ((some (premises ++ namedRunPremises info.type ++
                unlistedPremises env selected info.type fixed),
              scope ++ wordsScope env info.type ++ olderScope env info.type ++ answersScope env info.type fixed), none)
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
