/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.CellInitial
public import CertiLean.EndToEnd.Closing.Warm.CellInitial
public import CertiLean.EndToEnd.Closing.Warm.Initial
public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.Once
public import CertiLean.Tactic.Certify.Once.InitCalls

/-!
# The warm module route of `certilean`

The module route (`Tactic.Certify.Module`) for a module whose members read closed terms through
their once cells or read ground statics. The members are those of the module route, each on the
line route. One table of statics `f.certified.tables_statics` (`Statics.staticReads` of every
member's body) and one table of once cells `f.certified.tables_cells` (`Once.onceReadsWithin` of
every member's body) serve every member. Each member's body is certified at the two tables
(`CalleeBodyReadyWith`) by one kernel evaluation of `BodyModule.validate` over the call table of
the module route with the statics and the once targets of the tables (`BodyModule.validate_sound`).
The members are `WarmModuleCallee`s at the premise `Closing.TablesWarm` of the caller world
(`Closing.Input.LineCalleeReady.tablesCallee`), with the kernel's checks
`Closing.Input.staticTableCheck` and `Closing.Input.onceCellsCheck` of each member and
`Closing.tablesApart` of the module. `f.certified.refines` states, for every map `value` of values of
the IR types of the cells, `Closing.WarmModuleCallRefinesAt` at `Closing.TablesWarm` over the
stored values `Closing.tablesStored`, from `Closing.tablesModuleCallRefines_linked_at` with the
links of the header calls (none without them) and the kernel's check `Closing.tablesUnmapped`.

When the members read no once cell, the table of statics is closed under the fields of its
constructor statics (`Statics.closeReads`), and when the kernel passes the checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck` of the table (each static a
string or a constructor object) and `Closing.Input.tableObjectsCheck` of the members,
`f.certified.refines` states instead the run from the initial memory of the program and the initial
source state with the objects of the statics (`Closing.WarmModuleValueInitialRuns`, from
`Closing.WarmModuleCallRefinesAt.valueInitialRuns` at that claim), with no premise about the caller
world.

When the members read once cells, each of a closed term whose initializer the call route certifies
to compute a scalar or a tagged scalar object `lean_box(p)` (`Once.initializerComputes`, under
`f.certified.init.<c>.certified.*` at the last component `<c>` of the closed term), and the kernel
passes the checks of the statics and of the cells, `f.certified.refines` states instead the run from
the initial memory of the program with the value of each closed term stored in its cell, paired
with the run of each initializer that returns that value (`OnceInitRefines`;
`Closing.WarmModuleClosedCellRuns`, from `Closing.WarmModuleCallRefinesAt.cellInitialRuns` at that
claim, `closedCellsClaim`), with no premise about the caller world.
-/

public meta section

namespace CertiLean.Tactic.Certify.WarmModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `Eq.refl true` at the type `checkE = true`, for the kernel to check `checkE` by reduction. -/
def boolCheck (checkE : Expr) : MetaM Expr := do
  mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (← mkEq checkE (mkConst ``Bool.true))

/-- The body of the definition at the index `j` of the evaluation, if it has one. -/
def codeAt (evaluation : Evaluation) (j : Nat) : Option (Code .impure) :=
  match evaluation.definitions[j]? with
  | some definition => match definition.declaration.value with
    | .code code => some code
    | .extern _ => none
  | none => none

/-- Whether a member in `members` of `evaluation` reads a ground static (`Statics.staticReads`) or a
once cell (`Once.onceReadsWithin` over `recording`) in its body: a candidate of the warm module
route. -/
def readsAny (recording : Recording) (evaluation : Evaluation) (members : List Nat) : Bool :=
  members.any fun j => match codeAt evaluation j with
    | some code => !(Statics.staticReads evaluation.functions code #[]).isEmpty ||
        !(Once.onceReadsWithin recording evaluation.functions code).isEmpty
    | none => false

/-- Whether the search of the body validator without node checks (`Body.search` with
`checkNodes := false`), with the call targets `targetNames` and as statics the ground statics and
the closed terms that `bodies` read (`Statics.staticReads`, `Once.onceReadsWithin` over
`recording`) and the operations of the `Array` table (which the search with node checks takes as
`arrayCall` nodes), leaves no hole in any body of `bodies`, the bodies of the members of a module of
`evaluation`: a module that the warm module route may take with its tables. A hole, for instance
at a call of a function that the C file does not define, is a hole on the warm module route too. -/
def takesBodies (recording : Recording) (evaluation : Evaluation)
    (targetNames : Array (Option Name)) (bodies : List (Code .impure)) : MetaM Bool := do
  let statics := bodies.foldl
    (fun found code => Statics.staticReads evaluation.functions code found) #[]
  let reads := bodies.flatMap fun code =>
    (Once.onceReadsWithin recording evaluation.functions code).map (·.name)
  let arrayNames := Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames,
      checkNodes := false, counted := true,
      staticNames := statics.map (·.1) ++ reads.toArray ++ arrayNames.toArray }
  bodies.allM fun code => do
    let .ok codeE := Quote.quoteCode code | return false
    let (witness, _) ← (Body.search context codeE).run #[]
    return (witness.holes code).isEmpty

/-- The proof of `∀ entry ∈ cells, p entry` at the list literal `cells` of once cells whose element
`k` is `elements[k]`, from the proof `proofs[k]` of `p elements[k]` (`Module.forallMem`). -/
def cellsForall (p : Expr) (elements proofs : List Expr) : MetaM Expr :=
  Module.forallMem Once.cellType p (elements.zip proofs)

/-- The values of the once cells of a module with their initializers and the proofs about them
that the claims from the initial memory with the cells stored take (`closedCells`). -/
structure ClosedCells where
  /-- The value map of the cells (`Once.valueMap`). -/
  valueE : Expr
  /-- The list literal of the initializers: the name of each cell with the identifier of its
  initializer. -/
  initsE : Expr
  /-- The slot chunks of the values (`OnceStatics.slotChunk`). -/
  chunkE : Expr
  /-- The proof that every value is a scalar or a tagged payload below the bound of a small `Nat`
  (`Closing.cellTargets_of_words`). -/
  targetsE : Expr
  /-- The proof that every value is of the type of its cell (`GeneratedValueType`). -/
  typedE : Expr
  /-- The proof of `Closing.CellsInitialized` at the program, the cells, `initsE` and `valueE`,
  or of `CellsInitializedAt` at the runtime map of a counted claim (`closedCells`). -/
  initializedE : Expr

/-- The runtime interface `runtime` with its definition unfolded once; `none` when it has none. A definition by
cases on its arguments, such as `headerRouteBaseAt` at the contracts that a module asks for, gives the case of
these arguments. -/
private def unfoldRuntime? (runtime : Expr) : MetaM (Option Expr) := do
  let some unfolded ← unfoldDefinition? runtime | return none
  return some (← whnfCore unfolded)

/-- The proof of `IsScalarRuntimeLayer.Includes runtime` at a runtime interface `runtime` that adds
rules to the dispatcher of a program or to a `DataRuntime` by `externalUnion`
(`ContractLayer.extend` and the other layer extensions unfold to it): the `lean_is_scalar` layer
of the dispatcher (`Calls.dispatcherIsScalar`) or of the data layers
(`DataRuntimeIncludes.dataRuntime`) lifted through each union
(`IsScalarRuntimeLayer.Includes.lift`). The base runtime of a scope has it (`RouteRuntime.isScalar`). -/
partial def isScalarIncludes (runtime : Expr) : MetaM Expr := do
  let runtime := runtime.headBeta
  if let some own ← Answers.runtime? then
    if runtime.isApp && runtime.appFn! == own.base then
      return mkApp (own.fact ``EndToEnd.RouteRuntime.isScalar) runtime.appArg!
  if runtime.isAppOfArity ``EndToEnd.dispatcher 1 then
    return ← Calls.dispatcherIsScalar runtime.appArg!
  if runtime.isAppOfArity ``CompCert.V318.Concrete.Runtime.DataRuntime 3 then
    return mkApp4 (mkConst ``CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.isScalar)
      runtime (runtime.getArg! 1) (runtime.getArg! 2)
      (mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime)
        runtime.getAppArgs)
  let some unfolded ← unfoldRuntime? runtime
    | throwError "no lean_is_scalar layer in the runtime interface {← ppExpr runtime}"
  unless unfolded.isAppOfArity ``CompCert.V318.Concrete.Runtime.externalUnion 2 do
    return ← isScalarIncludes unfolded
  let base := unfolded.getArg! 0
  let proof := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.lift)
    base (← isScalarIncludes base) (unfolded.getArg! 1)
  mkExpectedTypeHint proof
    (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes) runtime)

/-- The proof of `entry ∈ entries` for a table of contracts `entries` that is the registry
(`Contract.registry`), the contracts of the layer (`Contract.mem_layerRegistry_of_mem_registry`) or
an append with one of them, from the proof `member` of `entry ∈ Contract.registry`; `none` for
another table. -/
partial def registryMember? (entries entry member : Expr) : MetaM (Option Expr) := do
  if entries.isConstOf ``Contract.registry then return some member
  if entries.isConstOf ``Contract.layerRegistry then
    return some (mkApp2 (mkConst ``Contract.mem_layerRegistry_of_mem_registry) entry member)
  unless entries.isAppOfArity ``HAppend.hAppend 6 do return none
  let (left, right) := (entries.getArg! 4, entries.getArg! 5)
  if let some proof ← registryMember? left entry member then
    return some (← mkAppM ``List.mem_append_left #[right, proof])
  let some proof ← registryMember? right entry member | return none
  return some (← mkAppM ``List.mem_append_right #[left, proof])

/-- The ghost of the outermost contract layer of the runtime interface `runtime` whose table has the
registry (`registryMember?`), and the proof that `runtime` has the contracts of the registry at it
(`ContractLayer.Includes`). A contract layer is the union with the calls `ContractLayer.Call` of a
table, to which `ContractLayer.extend` and `contractArrayRuntimeOver` unfold: its contracts are
those of its table (`ContractLayer.includesOf_union`), and each union above it keeps them
(`ContractLayer.IncludesOf.lift`). The base runtime of a scope has the contracts that it is asked for. -/
partial def registryIncludes (runtime : Expr) : MetaM (Expr × Expr) := do
  let runtime := runtime.headBeta
  if let some own ← Answers.runtime? then
    if runtime.isApp && runtime.appFn! == own.base then
      return (runtime.appArg!, mkApp (← own.contracts (mkConst ``Contract.registry)) runtime.appArg!)
  unless runtime.isAppOfArity ``externalUnion 2 do
    let some unfolded ← unfoldRuntime? runtime
      | throwError "no contract layer in the runtime interface {← ppExpr runtime}"
    return ← registryIncludes unfolded
  let (base, added) := (runtime.getArg! 0, runtime.getArg! 1)
  if added.isAppOfArity ``ContractLayer.Call 3 then
    let (entries, ghost) := (added.getArg! 0, added.getArg! 1)
    let sub? ← withLocalDecl `entry .strictImplicit (mkConst ``Contract.Entry) fun entry => do
      withLocalDeclD `member (← mkAppM ``Membership.mem #[mkConst ``Contract.registry, entry])
        fun member => do
          (← registryMember? entries entry member).mapM (mkLambdaFVars #[entry, member])
    if let some sub := sub? then
      return (ghost, ← mkAppM ``ContractLayer.IncludesOf.mono
        #[mkApp3 (mkConst ``ContractLayer.includesOf_union) entries base ghost, sub])
  let (ghost, includes) ← registryIncludes base
  return (ghost, mkApp5 (mkConst ``ContractLayer.IncludesOf.lift) (mkConst ``Contract.registry) base ghost
    includes added)

/-- The stored value and the proof of `OnceInitRefinesAt program runtime function value` at the
runtime map `runtime` of a counted claim (at each entry world and entry heap a runtime with a
contract layer) from the theorem `computes` of `Once.initializerComputes`: at each `entry` and
`entryHeap`, `computes` at `runtime entry entryHeap`, with, when it takes the hypotheses of the
contracts (`Calls.contractRuntimePremises`), the ghost of the contract layer, its contracts
(`registryIncludes`) and the adapted `lean_is_scalar` (`isScalarIncludes`); then
`OnceInitRefinesAt.of_computes_tagged` at the tagged word of `lean_box(p)` with `p` below the
small-number bound of the 64-bit runtime (by `decide`), with the stored value `.tagged p`, or
`OnceInitRefinesAt.of_computes_scalar` at the Clight value of a scalar `s`, with `.scalar s`. The
proof is checked (`Meta.check`). Without `contracts` it throws when `computes` takes these hypotheses. -/
def initRefinesAtProof (program function runtimeMap : Expr) (computes : Name) (contracts : Bool := true) :
    MetaM (Expr × Expr) := do
  withLocalDeclD `entry (mkConst ``BlockAllocation) fun entry => do
  withLocalDeclD `entryHeap (mkConst ``CertiLean.Runtime.Heap) fun entryHeap => do
  let runtime := runtimeMap.beta #[entry, entryHeap]
  let unitE := mkConst ``Unit.unit
  let mut applied := mkConst computes
  let mut statement ← inferType applied
  if let .forallE _ domain body _ := statement then
    if domain.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.Interface then
      applied := mkApp applied runtime
      statement := body.instantiate1 runtime
  if let .forallE _ domain _ _ := statement then
    if domain.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost then
      unless contracts do throwError "{computes} is at the contracts of the functions that the initializer calls"
      let (ghost, contracts) ← registryIncludes runtime
      let contracts ← mkExpectedTypeHint contracts
        (mkApp2 (mkConst ``ContractLayer.Includes) runtime ghost)
      let premises := #[ghost, contracts, ← isScalarIncludes runtime]
      applied := mkAppN applied premises
      statement ← Meta.instantiateForall statement premises
  if let .forallE _ unit body _ := statement then
    if unit.isConstOf ``Unit then
      applied := mkApp applied unitE
      statement := body.instantiate1 unitE
  unless statement.isAppOf ``CertiLean.Runtime.Header.Inline.Computes do
    throwError "{computes} does not state Computes:{indentExpr statement}"
  let returned := statement.getAppArgs.back?.getD unitE
  let computesAt ← mkLambdaFVars #[entry, entryHeap] applied
  let parameters ← mkEqRefl
    (mkApp (mkConst ``CertiLean.CompCert.V318.Clight.Function.parameters) function)
  if let some payload := Calls.taggedNat? returned then
    let fits ← mkDecideProof (← mkAppM ``LT.lt #[payload,
      mkApp (mkConst ``CertiLean.Runtime.smallNatBound)
        (mkConst ``CertiLean.RuntimeLimits.lean64)])
    let proof := mkAppN (mkConst ``OnceInitRefinesAt.of_computes_tagged)
      #[program, runtimeMap, function, payload, fits, parameters, computesAt]
    check proof
    return (mkApp (mkConst ``CertiLean.Runtime.Value.tagged) payload, proof)
  unless returned.isAppOfArity ``scalarValue 1 do
    throwError "{computes} does not compute the Clight value of a scalar:{indentExpr statement}"
  let scalar := returned.appArg!
  let proof := mkAppN (mkConst ``OnceInitRefinesAt.of_computes_scalar)
    #[program, runtimeMap, function, scalar, parameters, computesAt]
  check proof
  return (mkApp (mkConst ``CertiLean.Runtime.Value.scalar) scalar, proof)

/-- The stored value of the once cell of the read `read` of the declaration of `ns`, at the program
`programE`, with the identifier of its initializer, the function `initFunction` of that
initializer and the proof of `OnceInitRefines` (`Once.initRefinesProof`), or with the runtime map
`runtime?` of a counted claim the proof of `OnceInitRefinesAt` there (`initRefinesAtProof`): its
Lean meaning (`Once.closedMeaning?`) and the theorems of the call route on its initializer
(`Once.initializerComputes` under `configName`, with the costs `spent`) under
`ns.init.<c>.certified.*` at the last component `<c>` of the closed term, or with `runtime?`
under `ns.initAt.<c>.certified.*` at its whole name `<c>`, with the contract node of
`lean_nat_to_int`. Where the total theorem fails and the `computes` theorem stands, as for the
initializer of a small `Int` literal, which calls `lean_nat_to_int`, the value is taken from
`computes` (as `Once.intInitRefines` does). Throws when the closed term has no meaning or no
definition or the call route rejects its initializer before its `computes` theorem, with
`runtime?` when its scope is declared already, with the cells `cells` of the claim in the message, and
without `contracts` when the initializer calls a function with a contract. -/
def closedCell (context : Module.Context) (ns configName : Name)
    (spent : IO.Ref (Nat × Array StepCost)) (read : Once.Read) (cells : List Name) (programE : Expr)
    (runtime? : Option Expr) (contracts : Bool := true) : TermElabM (Expr × Expr × Expr × Expr) := do
  let c := read.name
  let lean ← match ← Once.closedMeaning? context.evaluation c with
    | .ok lean => pure lean
    | .error reason => throwError "no Lean meaning of {c}: {reason}"
  let some index := context.evaluation.definitions.findIdx? (·.declaration.name == c)
    | throwError "no C definition of {c}"
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { phase := "once", reason }
  let scope := if runtime?.isSome then ns ++ `initAt ++ c
    else ns ++ `init ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
  let computes := scope ++ `certified ++ `computes
  if runtime?.isSome && (← getEnv).contains (scope ++ `certified ++ `input) then
    throwError "the initializer of {c} is declared already under {scope} (cells {cells})"
  -- The total theorem of the initializer may fail where its `computes` theorem stands; the
  -- value needs `computes` only.
  let names ← match ← ExceptT.run (Once.initializerComputes spent c scope configName
      context.evaluation index context.recordE context.evaluationE context.validE
      context.checksE lean fail (contracts := runtime?.isSome)) with
    | .ok names => pure names
    | .error rejection =>
      unless (← getEnv).contains computes do
        throwError "the call route rejects {c}: {rejection.reason}"
      noteDropped (scope ++ `certified ++ `total) rejection.summary
      pure #[computes]
  unless names.contains computes do throwError "no {computes}"
  let functionE := mkConst (scope ++ `certified ++ `function)
  let (value, proof) ← match runtime? with
    | some runtimeMap => initRefinesAtProof programE functionE runtimeMap computes contracts
    | none => Once.initRefinesProof programE functionE computes
  return (value, Once.identifierE read.initName, functionE, proof)

/-- The proofs about the stored values `values` of the once cells of the list literal `cellsValue`
(one value per cell, in order) that the claims from the initial memory with the cells stored take,
at the value map `valueE` that agrees with them: the slot chunks of the values
(`OnceStatics.slotChunk`); every value is a scalar or a payload below the bound of a small `Nat`
(`Closing.cellTargets_of_words`, the bound by `decide`); every value is of the type of its cell
(`GeneratedValueType.scalar`, or `GeneratedValueType.tagged` at the object type of the cell, whose
emission the kernel checks by `Eq.refl`). Returns the chunk map and the two proofs. -/
def cellFacts (cellsValue valueE : Expr) (values : List Expr) : MetaM (Expr × Expr × Expr) := do
  let some (_, elements) := cellsValue.listLit? | throwError "the cells are no list literal"
  let scalarType := mkConst ``CertiLean.Runtime.Scalar
  let valueType := mkConst ``CertiLean.Runtime.Value
  let natType := mkConst ``Nat
  let boundE := mkApp (mkConst ``CertiLean.Runtime.smallNatBound)
    (mkConst ``CertiLean.RuntimeLimits.lean64)
  let chunkE ← withLocalDeclD `n (mkConst ``Name) fun n => mkLambdaFVars #[n]
    (mkApp (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.slotChunk)
      (mkApp valueE n))
  -- Every value is a scalar or a tagged payload below the bound of a small `Nat`.
  let wordsOf ← withLocalDeclD `entry Once.cellType fun entry => do
    let named := mkApp valueE (← mkAppM ``Prod.fst #[entry])
    let isScalar ← withLocalDeclD `scalar scalarType fun scalar => do
      mkLambdaFVars #[scalar] (← mkEq named (mkApp (mkConst ``CertiLean.Runtime.Value.scalar) scalar))
    let isTagged ← withLocalDeclD `payload natType fun payload => do
      mkLambdaFVars #[payload] (mkAnd
        (← mkEq named (mkApp (mkConst ``CertiLean.Runtime.Value.tagged) payload))
        (← mkAppM ``LT.lt #[payload, boundE]))
    mkLambdaFVars #[entry] (mkOr (mkApp2 (mkConst ``Exists [1]) scalarType isScalar)
      (mkApp2 (mkConst ``Exists [1]) natType isTagged))
  let wordProofs ← (elements.zip values).mapM fun (element, value) => do
    let goal := (mkApp wordsOf element).headBeta
    let (scalarSide, taggedSide) := (goal.appFn!.appArg!, goal.appArg!)
    let stored := value.appArg!
    let reflexive := mkApp2 (mkConst ``Eq.refl [1]) valueType value
    if value.isAppOfArity ``CertiLean.Runtime.Value.scalar 1 then
      return mkApp3 (mkConst ``Or.inl) scalarSide taggedSide
        (mkApp4 (mkConst ``Exists.intro [1]) scalarType scalarSide.appArg! stored reflexive)
    let fits ← mkDecideProof (← mkAppM ``LT.lt #[stored, boundE])
    let body := (taggedSide.appArg!.beta #[stored])
    return mkApp3 (mkConst ``Or.inr) scalarSide taggedSide
      (mkApp4 (mkConst ``Exists.intro [1]) natType taggedSide.appArg! stored
        (mkApp4 (mkConst ``And.intro) body.appFn!.appArg! body.appArg! reflexive fits))
  let targetsE := mkApp3 (mkConst ``Closing.cellTargets_of_words) cellsValue valueE
    (← cellsForall wordsOf elements wordProofs)
  let typedOf ← withLocalDeclD `entry Once.cellType fun entry => do
    mkLambdaFVars #[entry] (← mkAppM ``GeneratedValueType
      #[mkApp valueE (← mkAppM ``Prod.fst #[entry]),
        ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[entry]]])
  -- A scalar is of its own type; a tagged payload is of the object type of its cell, whose
  -- emission is the object pointer (`Eq.refl`, checked by the kernel).
  let typedProofs ← (elements.zip values).mapM fun (element, value) => do
    if value.isAppOfArity ``CertiLean.Runtime.Value.scalar 1 then
      return mkApp (mkConst ``GeneratedValueType.scalar) value.appArg!
    let goal := (mkApp typedOf element).headBeta
    let sourceType := goal.appArg!
    let constructorType ← inferType (mkConst ``GeneratedValueType.tagged)
    let .forallE _ emissionType _ _ ←
        Meta.instantiateForall constructorType #[value.appArg!, sourceType]
      | throwError "unexpected statement of GeneratedValueType.tagged"
    let emission ← mkExpectedTypeHint (← mkEqRefl emissionType.appArg!) emissionType
    return mkApp3 (mkConst ``GeneratedValueType.tagged) value.appArg! sourceType emission
  return (chunkE, targetsE, ← cellsForall typedOf elements typedProofs)

/-- The proof of `∃ init initFunction, inits.lookup c = some init ∧ (init, .function (.internal
initFunction)) ∈ program.input.definitions ∧ p` at the goal `goal` of that form, from the
identifier `initE`, the function `functionE` of the input `firstInput` and the proof `proof` of
`p`: the lookup by `Eq.refl`, the definition by `Closing.Input.lowered_function_mem` at the
kernel's lookup. -/
def initializerProof (goal firstInput initE functionE proof : Expr) : MetaM Expr := do
  let (identifierType, motive) := (goal.getArg! 0, goal.getArg! 1)
  let inner := motive.beta #[initE]
  let (functionType, innerMotive) := (inner.getArg! 0, inner.getArg! 1)
  let conjunction := innerMotive.beta #[functionE]
  let (lookupType, rest) := (conjunction.getArg! 0, conjunction.getArg! 1)
  let (memType, refinesType) := (rest.getArg! 0, rest.getArg! 1)
  let found := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Clight.GlobDef)
    (mkApp (mkConst ``Clight.GlobDef.function) (mkApp (mkConst ``Clight.Fundef.internal) functionE))
  let mem := mkAppN (mkConst ``Closing.Input.lowered_function_mem)
    #[firstInput, initE, functionE, ← mkEqRefl found, ← mkEqRefl (mkConst ``Bool.false)]
  let looked ← mkEqRefl (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Clight.Ident) initE)
  let conjunctionProof := mkApp4 (mkConst ``And.intro) lookupType rest looked
    (mkApp4 (mkConst ``And.intro) memType refinesType mem proof)
  return mkApp4 (mkConst ``Exists.intro [1]) identifierType motive initE
    (mkApp4 (mkConst ``Exists.intro [1]) functionType innerMotive functionE conjunctionProof)

/--
The values of the once cells of the reads `reads` of the declaration of `ns` (the list literal
`cellsValue` of `Once.cellsE`), of the program `programE` of the input `firstInput`: for each
closed term, its stored value with the proof that its initializer returns it (`closedCell`), the
value map of those values (`Once.valueMap`, with no cell the map to `Value.erased`, which no claim
reads) and the facts of `cellFacts` at it. The initializer of
`c` is the definition of the lowered file at the identifier of its C name,
`ns.init.<c>.certified.function` (`initializerProof`): `Closing.CellsInitialized`. Throws when
`closedCell` throws. With the runtime map `runtime?` of a counted claim, the initializers are
those of `ns.initAt.<c>.certified.*` (the dispatcher theorems of `ns.init.<c>` may stand already,
and closed terms of two declarations may share their last component), the proofs are those of
`OnceInitRefinesAt` and the last one that of `CellsInitializedAt` at that map. Without `contracts`
no initializer may call a function with a contract.
-/
def closedCells (context : Module.Context) (ns : Name) (reads : List Once.Read)
    (firstInput programE cellsValue : Expr) (runtime? : Option Expr := none) (contracts : Bool := true) :
    TermElabM ClosedCells := do
  let configName :=
    if ← Module.inputInline firstInput then ``Config.lp64InlineClosure else ``Config.lp64
  let spent ← IO.mkRef ((0 : Nat), (#[] : Array StepCost))
  let mut proved : Array (Name × Expr × Expr × Expr × Expr) := #[]
  -- The object cells first: one whose initializer the call route rejects fails before the route
  -- runs on any scalar cell.
  let objectsFirst := reads.filter (fun read => (Once.scalarKind? read.once).isNone) ++
    reads.filter fun read => (Once.scalarKind? read.once).isSome
  for read in objectsFirst do
    -- A cell read twice has one initializer.
    if proved.any (·.1 == read.name) then continue
    let (value, initE, functionE, proof) ← closedCell context ns configName spent read
      (reads.map (·.name)) programE runtime? contracts
    proved := proved.push (read.name, value, initE, functionE, proof)
  -- The values and initializers in the order of the cells.
  let ordered ← reads.toArray.mapM fun read => match proved.find? (·.1 == read.name) with
    | some entry => pure entry
    | none => throwError "no value of the once cell of {read.name}"
  let valueE := (← Once.valueMap (ordered.toList.map fun entry => (entry.1, entry.2.1))).getD
    (.lam `n (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value.erased) .default)
  let some (_, elements) := cellsValue.listLit? | throwError "the cells are no list literal"
  let (chunkE, targetsE, typedE) ← cellFacts cellsValue valueE (ordered.toList.map (·.2.1))
  -- The initializer of each cell, defined in the program, refines the value of the cell.
  let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]
  let initsE ← mkListLit entryType (← ordered.toList.mapM
    fun entry => mkAppM ``Prod.mk #[toExpr entry.1, entry.2.2.1])
  let initialized ← match runtime? with
    | some runtimeMap => pure (((← getConstInfo ``CellsInitializedAt).instantiateValueLevelParams!
        []).beta #[programE, runtimeMap, cellsValue, initsE, valueE])
    | none => pure (((← getConstInfo ``Closing.CellsInitialized).instantiateValueLevelParams!
        []).beta #[programE, cellsValue, initsE, valueE])
  let initOf ← Module.memPredicate initialized
  let initProofs ← (elements.zip ordered.toList).mapM fun (element, _, _, initE, functionE, proof) =>
    initializerProof (mkApp initOf element).headBeta firstInput initE functionE proof
  return { valueE, initsE, chunkE, targetsE, typedE,
           initializedE := ← cellsForall initOf elements initProofs }

/-- The proof of the premise `fits` of a theorem from the initial memory with the cells stored, of
type `fitsType`: the chunk of each cell is the slot chunk of its value (`Nat.le_refl`). -/
def chunkFits (fitsType : Expr) : MetaM Expr :=
  forallTelescope fitsType fun xs body =>
    mkLambdaFVars xs (mkApp (mkConst ``Nat.le_refl) (body.getArg! 2))

/--
The claim `Closing.WarmModuleClosedCellRuns` of the warm module route for the declaration of `ns`
at the once cells of the reads `reads` (the table `ns.tables_cells`, the list literal `cellsValue`)
and the ground statics `staticsE` of the names `namesE` with the strings `stringsE`, over the
members `membersE` with the declarations `declarationsE`, from the claim `claimValue` at
`Closing.TablesWarm`: `Closing.WarmModuleCallRefinesAt.cellInitialRuns` at the values of the cells
(`closedCells`), with the kernel's decision that the slot and cell identifiers are distinct and
its checks of the statics and the cells (`Eq.refl true`), paired with `Closing.CellsInitialized`.
Returns the type and the proof; throws when `closedCells` throws.
-/
def closedCellsClaim (context : Module.Context) (ns : Name) (reads : List Once.Read)
    (firstInput programE runtimeE recordedE staticsE namesE stringsE membersE cellsValue
      declarationsE claimValue : Expr) : TermElabM (Expr × Expr) := do
  let cells ← closedCells context ns reads firstInput programE cellsValue
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]
  let tableE := mkApp2 (mkConst ``Eq.refl [Level.one])
    (mkApp (mkConst ``List [.zero]) entryType) staticsE
  -- The run from the initial memory, with the chunk premises derived from their statements.
  let functionE := mkConst (ns ++ `function)
  let declarationE := mkConst (ns ++ `declaration)
  let codeE := mkConst (ns ++ `code)
  let leading := #[firstInput, runtimeE, staticsE, namesE, tableE, checked, stringsE, checked,
    membersE, checked, cellsValue, cells.valueE, cells.chunkE]
  let theoremType ← inferType (mkConst ``Closing.WarmModuleCallRefinesAt.cellInitialRuns)
  let .forallE _ fitsType _ _ ← Meta.instantiateForall theoremType leading
    | throwError "unexpected statement of cellInitialRuns"
  let fits ← chunkFits fitsType
  let .forallE _ distinctType _ _ ← Meta.instantiateForall theoremType (leading ++ #[fits, checked])
    | throwError "unexpected statement of cellInitialRuns"
  let distinct ← mkDecideProof distinctType
  let initialProof := mkAppN (mkConst ``Closing.WarmModuleCallRefinesAt.cellInitialRuns)
    (leading ++ #[fits, checked, distinct, checked, cells.targetsE, cells.typedE, declarationsE,
      functionE, declarationE, codeE, claimValue])
  let arguments := #[programE, runtimeE, recordedE, staticsE, stringsE, cellsValue, cells.initsE,
    cells.valueE, declarationsE, functionE, declarationE, codeE]
  let type := mkAppN (mkConst ``Closing.WarmModuleClosedCellRuns) arguments
  let body := ((← getConstInfo ``Closing.WarmModuleClosedCellRuns).instantiateValueLevelParams!
    []).beta arguments
  unless body.isAppOfArity ``And 2 do throwError "unexpected WarmModuleClosedCellRuns"
  return (type, mkApp4 (mkConst ``And.intro) (body.getArg! 0) (body.getArg! 1) initialProof
    cells.initializedE)

/-- The docstring of the claim `Closing.WarmModuleClosedCellRuns` of the warm module route
(`closedCellsClaim`) for the declaration `f` under `ns`, at the tables `staticsName` and
`cellsName`. -/
def closedCellsDoc (ns f staticsName cellsName : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration of `{f}` with the calls of the module of `{f}` and \
    its callees closed, over the ground statics `{staticsName}` and the once cells \
    `{cellsName}`, from the initial memory of the program with the scalar of the Lean meaning of \
    each closed term stored in its cell (`Closing.WarmModuleClosedCellRuns`, compiler IR → C refinement): \
    the program has an initial memory and a world of it that places the statics; the stores of \
    the scalars into the slots of the cells and of the state 1 into the cells make the cells \
    warm and keep every other block; from the memory after them every terminating source run \
    of the body from typed arguments gives a Clight run of the call \
    (`Closing.WarmModuleCallRefinesFrom`); and the initializer of each cell, \
    `{ns ++ `init}.<c>.certified.function` at the last component `<c>` of its closed term, is \
    defined in the program, has no parameter and returns that scalar from every source state \
    (`EndToEnd.OnceInitRefines`, from `{ns ++ `init}.<c>.certified.computes` of the call route). \
    A call refinement from that memory, not the startup of the program."

/--
The warm module route for `f` (see the module docstring), over the recording `recording` of `f`.
It adds the inputs and readiness theorems of the members other than `f`, the tables
`f.certified.tables_statics` and `f.certified.tables_cells`, the `CalleeBodyReadyWith` theorems of the
members' bodies and `f.certified.refines`, and returns the names of the theorems with the kernel's
heartbeats. It throws when the members read no static and no once cell, when a member is not of the
line route or when the search leaves a hole in a member's body.
-/
def certify (hooks : Module.Hooks) (context : Module.Context) (recording : Recording) :
    TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let functionTable := context.evaluation.functions
  -- The tables: the statics and the once reads of the members' bodies, without repetitions.
  let codes := context.members.filterMap (codeAt context.evaluation)
  let statics := codes.foldl (fun found code => Statics.staticReads functionTable code found) #[]
  let reads := codes.foldl (fun reads code =>
      (Once.onceReadsWithin recording functionTable code).foldl
        (fun reads read => if reads.any (·.name == read.name) then reads else reads ++ [read])
        reads) []
  if statics.isEmpty && reads.isEmpty then
    throwError "warm module: the members read no static and no once cell"
  -- With no once cell, the statics closed under the fields of their constructor statics, for the
  -- claim from the initial memory, without the names of the members.
  let memberNames := context.members.filterMap fun j =>
    (context.evaluation.definitions[j]?).map (·.declaration.name)
  let statics := if reads.isEmpty then
      (Statics.closeReads functionTable recording.internalized.declarations statics).filter
        fun entry => !memberNames.contains entry.1
    else statics
  let (callees, calleeCosts) ← Module.addMembers hooks context false
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Module.Member :=
    #[{ name := context.f, input := mkConst (ns ++ `input), ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  let staticsName := ns ++ `tables_statics
  let staticsValue ← Statics.staticsExpr statics
  hooks.addDefinition staticsName (← inferType staticsValue) staticsValue
    s!"The ground statics that the bodies of the members of the module of `{context.f}` read, \
      one table for every member."
  let staticsE := mkConst staticsName
  let cellsName := ns ++ `tables_cells
  let cellsValue ← Once.cellsE reads
  hooks.addDefinition cellsName (← inferType cellsValue) cellsValue
    s!"The once cells of the closed terms that the bodies of the members of the module of \
      `{context.f}` read, one table for every member."
  let cellsE := mkConst cellsName
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let linkType := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Name) (mkConst ``Clight.Function)
  let (linksE, linkedE) ← match context.links? with
    | some links => pure links
    | none => do
      let p ← withLocalDeclD `link linkType fun link => do
        mkLambdaFVars #[link] (mkApp2 (mkConst ``Header.ExternLink)
          (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``Name) (mkConst ``Clight.Function) link)
          (mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``Name) (mkConst ``Clight.Function) link))
      pure (mkApp (mkConst ``List.nil [0]) linkType,
        mkApp2 (mkConst ``List.forall_mem_nil [0]) linkType p)
  let functionsE := mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE linksE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) (members[0]!.input)
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ context.headerTargets program functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ context.headerNames
  let onceNames := (reads.map (·.name)).toArray
  -- The members' bodies at the two tables.
  let mut bodyReadies : Array Expr := #[]
  for member in members do
    let programE := mkApp (mkConst ``Closing.Input.program) member.input
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let profileE ← Module.profileAtInput member.input
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let onceTargetsE ← mkListLit (mkApp (mkConst ``OnceTarget) programE)
      (← liftMetaM (reads.mapM (Once.targetE member.input)))
    let moduleE := mkApp5 (mkConst ``BodyModule.mk) programE functionsE
      (← mkListLit targetType (targets programE)) staticsE onceTargetsE
    let calleeE ← Module.generatedCalleeE true member.input member.ready programE runtimeE
    let codeE := mkApp (mkConst ``Closing.Input.code) member.input
    let searchContext : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
        targetNames, checkNodes := true, onceNames }
    let (witness, holes) ← (Body.search searchContext codeE).run #[]
    unless holes.isEmpty do
      throwError "warm module: the witness {Body.witnessFormat witness} of the member \
        {member.name} has holes"
    let witnessE ← Body.witnessExpr witness
    let valid ← mkAppM ``BodyModule.validate
      #[profileE, moduleE, declarationsE, calleeE, witnessE, codeE]
    let type ← mkAppM ``CalleeBodyReadyWith
      #[certificateE, programE, runtimeE, mkConst ``EndToEnd.dispatcherIds, declarationsE,
        primitivesE, functionsE, ← Body.joinedCallee calleeE, mkConst ``Bool.false, staticsE,
        cellsE, mkConst ``Bool.false, mkConst ``Bool.false, codeE]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId! ``BodyModule.validate_sound
      #[← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        (← mkEq valid (mkConst ``Bool.true))]
    let heartbeats ← hooks.addTheorem member.bodyReady type (← instantiateMVars goal)
      s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified over \
        its generated callee at the statics `{staticsName}` and the once cells `{cellsName}` \
        (`CalleeBodyReadyWith`) in the module of the members and the function map \
        `Closing.moduleLinkedFunctions`: one kernel evaluation of `BodyModule.validate` under \
        the profile `BodyProfile.dispatcher` on the witness `{Body.witnessFormat witness}` \
        (`BodyModule.validate_sound`)."
    costs := costs.push (member.bodyReady, heartbeats)
    bodyReadies := bodyReadies.push (mkConst member.bodyReady)
  -- The claim: for every `value` of values of the IR types of the cells.
  let first := members[0]!
  let firstProgramE := mkApp (mkConst ``Closing.Input.program) first.input
  let idsE := mkConst ``EndToEnd.dispatcherIds
  let programE := mkConst (ns ++ `program)
  let declarationType := mkApp (mkConst ``Lean.Compiler.LCNF.Decl) (mkConst ``Purity.impure)
  let nameOf ← withLocalDeclD `declaration declarationType fun declaration => do
    mkLambdaFVars #[declaration] (← mkProjection declaration `name)
  let namesE ← mkAppM ``List.map #[nameOf, declarationsE]
  let undeclared := mkAppN (mkConst ``Closing.of_tablesApart)
    #[declarationsE, staticsE, cellsE,
      ← boolCheck (mkApp3 (mkConst ``Closing.tablesApart) namesE staticsE cellsE)]
  let unmapped ← boolCheck (mkApp3 (mkConst ``Closing.tablesUnmapped) functionsE staticsE cellsE)
  let codeE := mkConst (ns ++ `code)
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
  let (claimType, claimValue) ← withLocalDeclD `value valueType fun value => do
    let typedOf ← withLocalDeclD `entry Once.cellType fun entry => do
      mkLambdaFVars #[entry] (← mkAppM ``GeneratedValueType
        #[mkApp value (← mkAppM ``Prod.fst #[entry]),
          ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[entry]]])
    let typedType ← Module.forallMemType Once.cellType typedOf cellsE
    withLocalDeclD `typed typedType fun typed => do
      let warmE := mkAppN (mkConst ``Closing.TablesWarm)
        #[membersE, ← mkProjection firstProgramE `input, staticsE, cellsE, value]
      let storedE := mkApp3 (mkConst ``Closing.tablesStored) staticsE cellsE value
      let calleeType (declaration : Expr) : MetaM Expr :=
        mkAppM ``WarmModuleCallee
          #[warmE, firstProgramE, mkApp (mkConst ``EndToEnd.dispatcher) firstProgramE, idsE,
            declarationsE,
            mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
              (mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withWarmCells)
                (mkConst ``CertiLean.Source.Model.prims) storedE) globalsE,
            functionsE, declaration]
      let p ← withLocalDeclD `member inputType fun member => do
        mkLambdaFVars #[member] (mkApp (mkConst ``Nonempty [1])
          (← calleeType (mkApp (mkConst ``Closing.Input.declaration) member)))
      let inputs := members.toList.map (·.input)
      let mut elements : List (Expr × Expr) := []
      for h : index in [0:members.size] do
        let member := members[index]
        let programE := mkApp (mkConst ``Closing.Input.program) member.input
        let calleeE := mkAppN (mkConst ``Closing.Input.LineCalleeReady.tablesCallee)
          #[member.input, membersE, member.ready, ← Module.memOf membersE index,
            mkApp (mkConst ``EndToEnd.dispatcher) programE, idsE, declarationsE, primitivesE,
            functionsE, Module.lookupOf member, staticsE, cellsE,
            ← boolCheck (mkApp2 (mkConst ``Closing.Input.staticTableCheck) member.input staticsE),
            ← boolCheck (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) member.input cellsE),
            unmapped, undeclared, bodyReadies[index]!, value, typed]
        let type ← calleeType (mkApp (mkConst ``Closing.Input.declaration) member.input)
        elements := elements ++ [(member.input, mkApp2 (mkConst ``Nonempty.intro [1]) type calleeE)]
      let calleesProof ← Module.forallMem inputType p elements
      let refinesType ← Meta.instantiateForall
        (← inferType (mkConst ``Closing.tablesModuleCallRefines_linked_at))
        #[first.input, membersE, linksE, linkedE, mkApp (mkConst ``EndToEnd.dispatcher)
          firstProgramE, idsE, staticsE, cellsE, value, calleesProof]
      let .forallE _ notExternType _ _ := refinesType
        | throwError "warm module: unexpected statement {refinesType}"
      let notExtern ← mkDecideProof notExternType
      let tail ← mkListLit inputType (inputs.tail)
      let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
      let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) codeE
      let valueEq := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
      let type := mkAppN (mkConst ``Closing.WarmModuleCallRefinesAt)
        #[warmE, programE, mkApp (mkConst ``EndToEnd.dispatcher) programE, idsE, storedE,
          declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE]
      let proof := mkAppN (mkConst ``Closing.tablesModuleCallRefines_linked_at)
        #[first.input, membersE, linksE, linkedE, mkApp (mkConst ``EndToEnd.dispatcher)
          firstProgramE, idsE, staticsE, cellsE, value, calleesProof, notExtern, unmapped,
          first.input, mem, valueEq, Module.lookupOf first]
      return (← mkForallFVars #[value, typed] type, ← mkLambdaFVars #[value, typed] proof)
  let refinesName := ns ++ `refines
  -- The strings of the statics whose pointer globals hold a string (`pointerGroundValue?` with
  -- fuel 1, as the kernel's checks read them).
  let items := (context.evaluation.fileUnit Config.lp64).items
  let strings := statics.toList.filterMap fun (name, cName) =>
    match EmitC.ToClight.pointerGroundValue? items 1 cName with
    | some (.string data) => some (name, data)
    | _ => none
  let stringsE := toExpr strings
  let recordedE ← mkAppM ``Array.toList #[mkApp
    (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
    (mkApp (mkConst ``Recording.internalized) context.recordE)]
  -- With once cells: the claim from the initial memory of the program with the value of each
  -- closed term stored in its cell (`closedCellsClaim`), when the call route certifies every
  -- initializer and the kernel passes the checks, with half of the heartbeats left and the
  -- environment and the messages of before when it fails. Then the claim below takes the name
  -- `refines`, so a stop is recorded under the name that this claim has beside another `refines`.
  if !reads.isEmpty then
    let bounded := boundedHeartbeats (← IO.getNumHeartbeats) (· / 2)
    let attempt : TermElabM Nat := do
      let (type, value) ← closedCellsClaim context ns reads first.input programE
        (mkApp (mkConst ``EndToEnd.dispatcher) programE) recordedE staticsE
        (toExpr statics.toList) stringsE membersE cellsValue declarationsE claimValue
      hooks.addTheorem refinesName type value (closedCellsDoc ns context.f staticsName cellsName)
    let closed ← attemptOr (some <$> withTheReader Core.Context bounded attempt)
      fun e => do
        claimFails (ns ++ `refines_initial_closed) e
        pure none
    if let some heartbeats := closed then
      costs := costs.push (refinesName, heartbeats)
      return costs
  -- With ground statics and no once cell: the claim from the initial memory of the program
  -- (`Closing.WarmModuleCallRefinesAt.valueInitialRuns` at the claim), when the kernel passes the
  -- checks of the statics.
  if reads.isEmpty then
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]
    let tableE := mkApp2 (mkConst ``Eq.refl [Level.one])
      (mkApp (mkConst ``List [.zero]) entryType) staticsE
    let foundE := mkAppN (mkConst ``Closing.Input.groundValueInitialWorld)
      #[first.input, staticsE, toExpr statics.toList, tableE, checked, stringsE, checked]
    let functionE := mkConst (ns ++ `function)
    let declarationE := mkConst (ns ++ `declaration)
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let initialType := mkAppN (mkConst ``Closing.WarmModuleValueInitialRuns)
      #[programE, runtimeE, recordedE, staticsE, stringsE, declarationsE, functionE, declarationE,
        codeE]
    let initialValue := mkAppN (mkConst ``Closing.WarmModuleCallRefinesAt.valueInitialRuns)
      #[programE, runtimeE, recordedE, staticsE, stringsE, foundE, membersE, checked,
        declarationsE, functionE, declarationE, codeE, claimValue]
    let initial ← attemptOr
      (some <$> hooks.addTheorem refinesName initialType initialValue
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls \
          of the module of `{context.f}` and its callees closed, over the ground statics \
          `{staticsName}`, \
          from the initial memory of the program and the initial source state with the object \
          of every static (`Closing.WarmModuleValueInitialRuns`, compiler IR → C refinement): the program \
          has an initial memory in which, for some source address of each static and some \
          world at the frontier of that memory that avoids the pointer globals of the statics, \
          the statics are placed (`GroundStatics.Placed`), their pointer globals are valid \
          blocks, the source state `GroundStatics.initialSourceOf` of the objects of the \
          statics is in `AllocationStateRelation` with it, the object at the address of each \
          static is its string or its constructor object (`GroundValueAt`) and every source \
          address below the frontier is the address of a static; from that world, memory and \
          state every terminating source run of the body from typed arguments gives a Clight \
          run of the call from related argument values cast to the parameter types \
          (`Closing.WarmModuleCallRefinesFrom`). A call refinement from that world, not the \
          startup of the program.")
      fun error => do
        stepFails (refinesName.appendAfter " (from the initial memory)") error
        return none
    if let some heartbeats := initial then
      costs := costs.push (refinesName, heartbeats)
      return costs
  let heartbeats ← hooks.addTheorem refinesName claimType claimValue
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls of \
      the module of `{context.f}` and its callees closed, from the caller worlds where the \
      statics `{staticsName}` are placed and the once cells `{cellsName}` are warm \
      (`Closing.TablesWarm`), over their stored values (`Closing.tablesStored`), for every map \
      `value` of values of the IR types of the cells (`Closing.WarmModuleCallRefinesAt`, claim \
      compiler IR → C refinement under the premise `Closing.TablesWarm`)."
  costs := costs.push (refinesName, heartbeats)
  return costs

end CertiLean.Tactic.Certify.WarmModule
