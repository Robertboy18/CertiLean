/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.NestedCellInitial
public import CertiLean.EndToEnd.Closing.Once.NestedCells
public import CertiLean.Tactic.Certify.Contract.Module
public import CertiLean.Tactic.Certify.Once.InitNested
public import CertiLean.Tactic.Certify.Once.Total
public import CertiLean.Tactic.Certify.Publication.Inputs

/-!
# Once cells whose initializers read other once cells, on the contract module route

A module with checked drops whose members read once cells has the claim
`f.certified.refines_reached` (`CountedStaticReachedRuns` at the caller premise
`Closing.TablesWarm`), and `ContractCells.addCounted` discharges that premise when the initializer
of every cell reads no cell. Here the initializers may read cells, which may read cells in turn:

* `closure`: the cells read by the members and, transitively, by their initializers, each before
  the cells it reads (`EndToEnd.ReadsBefore`).
* `certifyCell`: the initializer of a cell that reads cells is certified on the contract module
  route itself, as the module of its C definition alone under `f.certified.initAt.<c>`
  (`ContractModule.attempt`), in the C file of `f`, so that its program is that of `f`.
* `cellReached`: its claim at the values of the cells it reads with the source run of its body
  (`Once.runSteps`) gives the run of its call from the reached memories where those cells are warm
  (`ContractOnceCallRefinesOver.initWarm`, `OnceInitWarmAt.initReached`).
* `add`: the claim `f.certified.refines_initial_cells` (`EndToEnd.CountedNestedCellRuns`), which
  `attemptWithRoots` adds after the contract module route: the run
  of `refines_reached` from a reached memory with every cell stored, paired with the run of each
  initializer of the closure, the cells that read no cell by the call route
  (`WarmModule.closedCell`, `OnceInitRefinesAt.initReached`), at the runtime map of the claims of
  the initializers.

The values are small `Int`s and scalars; the claim holds for every module that the routes take,
and the pinned test is an example.
-/

public meta section

namespace CertiLean.Tactic.Certify.NestedCells

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A once cell of the closure of the reads of a module: its read, the index of the C definition
of its closed term, the body of that definition and the once reads of the body. -/
structure Cell where
  read : Once.Read
  index : Nat
  code : Code .impure
  reads : List Once.Read

/-- The cells of `reads` and of the reads of their initializers, transitively, after those of
`seen`, each after the cells it reads. A cell is marked seen only after the cells it reads, so a
cycle of reads would not end. The reads of closed terms form no cycle (a closed term reads only
the closed terms extracted from its own subterms), and the kernel checks the order of the result
(`EndToEnd.ReadsBefore`). -/
partial def visit (recording : Recording) (evaluation : Evaluation) (seen : Array Cell)
    (read : Once.Read) : MetaM (Array Cell) := do
  if seen.any (·.read.name == read.name) then return seen
  let some index := evaluation.definitions.findIdx? (·.declaration.name == read.name)
    | throwError "no C definition of {read.name}"
  let some code := WarmModule.codeAt evaluation index
    | throwError "no body of {read.name}"
  let reads := Once.onceReadsWithin recording evaluation.functions code
  let seen ← reads.foldlM (visit recording evaluation) seen
  return seen.push { read, index, code, reads }

/-- The closure of the once reads `reads` in the evaluation `evaluation` of the recording
`recording`: every cell read, with the cells read by their initializers, each before the cells it
reads (`EndToEnd.ReadsBefore`). -/
def closure (recording : Recording) (evaluation : Evaluation) (reads : List Once.Read) :
    MetaM (List Cell) :=
  return (← reads.foldlM (visit recording evaluation) #[]).toList.reverse

/-- The small `Int` that a body of `let`s of reads of cells (with the `Int`s `ints`) and of steps of
the `Int` arithmetic returns, from the variables `known`; none for any other body. -/
partial def intValue? (ints : List (Name × Int)) (known : List (FVarId × Int)) :
    Code .impure → Option Int
  | .let declaration next => do
    let .fap name arguments := declaration.value | none
    let value ← match ints.lookup name with
      | some i => some i
      | none => do
        let op ← Source.Model.IntOp.all.find? (·.name == name)
        op.eval (← arguments.toList.mapM fun | .fvar id => known.lookup id | _ => none)
    intValue? ints ((declaration.fvarId, value) :: known) next
  | .return id => known.lookup id
  | _ => none

/-- The type `Name × Clight.Ident × Clight.Ident` of the cells `(c, slot, cell)` of a closure. -/
def slotType : Expr :=
  let identifierType := mkConst ``Clight.Ident
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType)

/-- The cell `(c, slot, cell)` of the once read `read`, at the identifiers of `Once.cellsE`. -/
def slotE (read : Once.Read) : Expr :=
  let identifierType := mkConst ``Clight.Ident
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType) (toExpr read.name)
    (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType identifierType
      (Once.identifierE read.cName) (Once.identifierE (read.cName ++ "_once")))

/-- The table of the cells `(c, slot, cell)` of the once reads `reads`. -/
def slotsE (reads : List Once.Read) : MetaM Expr :=
  mkListLit slotType (reads.map slotE)

/-- The type of the entries of a closure: a cell `(c, slot, cell)` with the cells its initializer
reads. -/
def entryType : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) slotType (mkApp (mkConst ``List [.zero]) slotType)

/-- The entries of the closure `cells` (each cell with the cells its initializer reads), their list
literal, and the list literal of the initializers `(c, init)` of the cells. -/
def closureLiterals (cells : List Cell) : MetaM (List Expr × Expr × Expr) := do
  let elements ← cells.mapM fun cell => do
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) slotType
      (mkApp (mkConst ``List [.zero]) slotType) (slotE cell.read) (← slotsE cell.reads)
  let identifierType := mkConst ``Clight.Ident
  let initType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) identifierType
  let initsE ← mkListLit initType (cells.map fun cell =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) identifierType
      (toExpr cell.read.name) (Once.identifierE cell.read.initName))
  return (elements, ← mkListLit entryType elements, initsE)

/-- The claim of the initializer of a cell of a closure: `refines` of the contract once route at
the arguments of `ContractCells.onceArguments?`, or `refines_reached` of the counted route at the
arguments of `ContractCells.reachedArguments?`, with no static. -/
inductive CellClaim where
  | once (refinesName : Name) (kept : Array Expr)
  | counted (reachedName : Name) (kept : Array Expr)

/-- The initializer of the cell `cell` of the closure of the declaration of `ns`, certified as the
module of its C definition alone under `ns.initAt.<c>` in the C file of the declaration
(`Once.preparePublicationInputs`, the header nodes of its body, `ContractModule.certifyWithRoots`
at that namespace): its claim `ns.initAt.<c>.certified.refines` of the contract once route with the
arguments of `ContractCells.onceArguments?` (the base runtime, the projection identifiers, the
declarations of the module, the function, the declaration and the code), or else its claim
`ns.initAt.<c>.certified.refines_reached` of the counted route with no static. Throws when the
route does not take the body. -/
def certifyCell (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (header : Bool) (arrayExternals? : Option (Expr → Expr → TermElabM Expr))
    (recorded : Array (Decl .impure)) (ns : Name) (cell : Cell) :
    TermElabM CellClaim := do
  let c := cell.read.name
  let scope := ns ++ `initAt ++ c
  let scopeNs := scope ++ `certified
  if (← getEnv).contains (scopeNs ++ `input) then
    throwError "the initializer of {c} is declared already under {scope}"
  let facts ← Once.preparePublicationInputs context.evaluation context.recordE
    context.evaluationE context.validE context.checksE #[(scopeNs, cell.index)] header
  for fact in facts do discard <| hooks.addTheorem fact.name fact.type fact.value fact.doc
  let inputE := mkConst (scopeNs ++ `input)
  let headers ← Calls.lineHeaders context.evaluation cell.index inputE
  let (linksE, linkedE) ← Calls.headerLinks headers
  let (linksE, linkedE) ← if headers.isEmpty then
      pure (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
    else do
      hooks.addDefinition (scopeNs ++ `links) (mkApp (mkConst ``List [0]) Calls.linkType) linksE
        s!"The functions of `lean.h` that the body of `{c}` calls, with their Clight functions."
      pure (mkConst (scopeNs ++ `links),
        Calls.externLinked headers (mkConst (scopeNs ++ `links)) linkedE)
  -- The member is the C definition of `c` (the function map is keyed by it); its certificates
  -- live under `scopeNs`.
  let cellContext := { context with
    f := c, members := [cell.index], headerNames := #[], headerTargets := fun _ _ _ => [],
    links? := none }
  attemptOr (limits := false)
    (discard <| ContractModule.certifyWithRoots [] hooks cellContext header headers linksE linkedE
      (ContractModule.moduleReads recording context.evaluation [cell.index]) arrayExternals?
      recorded (shapedOnce := false) (ns? := some scopeNs))
    fun error => do throwError "the contract module route does not take the initializer of {c}: \
      {← error.toMessageData.toString}"
  let refinesName := scopeNs ++ `refines
  if let some info := (← getEnv).find? refinesName then
    trace[CertiLean.kernel] "{refinesName} : {info.type}"
    if let some kept ← ContractCells.onceArguments? info.type then
      return .once refinesName kept
  let reachedName := scopeNs ++ `refines_reached
  if let some info := (← getEnv).find? reachedName then
    trace[CertiLean.kernel] "{reachedName} : {info.type}"
    if let some kept ← ContractCells.reachedArguments? info.type then
      if (← whnfD kept[6]!).isAppOf ``List.nil then return .counted reachedName kept
  throwError "{scopeNs} has no claim of once cells"

/-- The runtime map of `OnceInitWarmAt` at the base runtime `base` of a claim of the contract once
route: `fun entry entryHeap => ContractLayer.extend (base ghost) ghost` at the ghost
`MpzGhost.withWord entry entryHeap` (`ContractOnceCallRefinesOver.initWarm`). -/
def initRuntime (base : Expr) : MetaM Expr :=
  withLocalDeclD `entry (mkConst ``BlockAllocation) fun entry => do
  withLocalDeclD `entryHeap (mkConst ``CertiLean.Runtime.Heap) fun entryHeap => do
    let ghost := mkApp2 (mkConst ``MpzGhost.withWord) entry entryHeap
    mkLambdaFVars #[entry, entryHeap] (← Core.betaReduce
      (mkApp2 (mkConst ``ContractLayer.extend) (mkApp base ghost) ghost))

/-- The runtime map and the projection identifiers of `OnceInitReachedAt` at the claim of an
initializer: `initRuntime` of the base runtime of a claim of the contract once route, the runtime
map of a counted claim. -/
def CellClaim.runtime : CellClaim → MetaM (Expr × Expr)
  | .once _ kept => return (← initRuntime kept[0]!, kept[1]!)
  | .counted _ kept => return (kept[1]!, kept[2]!)

/-- The proof of `OnceInitReachedAt` at the value `stored` of the initializer of the cell `cell`,
certified by `certifyCell` (the claim `refinesName` with the arguments `kept`), which reads the
cells `cell.reads` with the small `Int`s `ints` and the stored values `values`, at the value map
`valueE`: the claim at `valueE` with the types of the cells it reads (`WarmModule.cellFacts`), its
body equation
`ns.initAt.<c>.certified.code_eq` and the source run of its body (`Once.runSteps`), by
`ContractOnceCallRefinesOver.initWarm` then `OnceInitWarmAt.initReached`. -/
def cellReached (hooks : Module.Hooks) (cell : Cell) (refinesName : Name) (kept : Array Expr)
    (ints : List (Name × Int)) (values : List Expr) (valueE stored : Expr) : TermElabM Expr := do
  let c := cell.read.name
  let (base, ids, function, declaration, code) := (kept[0]!, kept[1]!, kept[3]!, kept[4]!, kept[5]!)
  let cellsValue ← Once.cellsE cell.reads
  let (_, _, typedE) ← WarmModule.cellFacts cellsValue valueE values
  let refinesType ← inferType (mkConst refinesName)
  let some arguments ← DropsInitialClaim.unfoldedArguments? ``ContractOnceModuleCallRefinesOver 9
      (← Meta.instantiateForall refinesType #[valueE, typedE])
    | throwError "{refinesName} is no ContractOnceModuleCallRefinesOver"
  let (programE, staticsE) := (arguments[2]!, arguments[4]!)
  let codeE ← match Quote.quoteCode cell.code with
    | .ok codeE => pure codeE
    | .error reason => throwError "the body of {c}: {reason}"
  let codeEq := refinesName.modifyBase Name.getPrefix ++ `code_eq
  discard <| hooks.addTheorem codeEq (← mkEq code codeE) (← mkEqRefl codeE)
    s!"The body of the C definition of `{c}`."
  let theoremName := ``ContractOnceCallRefinesOver.initWarm
  let theoremType ← inferType (mkConst theoremName)
  -- The equations `initFunction.parameters = []` and `declaration.params.toList = []`, by `rfl`.
  let mut leading := #[base, programE, ids, staticsE, function, declaration, code, stored]
  for _ in [0:2] do
    let .forallE _ equation _ _ ← Meta.instantiateForall theoremType leading
      | throwError "unexpected statement of {theoremName}"
    leading := leading.push (← mkEqRefl equation.appFn!.appArg!)
  leading := leading.push (mkApp2 (mkConst refinesName) valueE typedE)
  let .forallE _ runType _ _ ← Meta.instantiateForall theoremType leading
    | throwError "unexpected statement of {theoremName}"
  let scalars := cell.reads.filter (fun read => (ints.lookup read.name).isNone) |>.map (·.name)
  let run ← Once.runProof runType codeEq (← Once.runSteps scalars ints [] cell.code)
  let reached ← mkAppM ``OnceInitWarmAt.initReached #[mkAppN (mkConst theoremName) (leading.push run)]
  check reached
  return reached

/-- The map `fun _ => e` of the names of the cells to `e`. -/
def constantMap (e : Expr) : MetaM Expr :=
  withLocalDeclD `c (mkConst ``Name) fun c => mkLambdaFVars #[c] e

/-- The map `fun c => if c = n₁ then e₁ else …` of the names `nᵢ` of `entries` to their values, at
`default` at any other name, of type `Name → type`; `constantMap default` when every value is
`default` (syntactically: the runtimes of the claims of distinct initializers name distinct
programs, which unification would unfold). -/
def nameMap (type : Expr) (entries : List (Name × Expr)) (default : Expr) : MetaM Expr := do
  if entries.all (·.2 == default) then return ← constantMap default
  withLocalDeclD `c (mkConst ``Name) fun c => do
    let body ← entries.foldrM (init := default) fun (n, e) rest => do
      mkAppOptM ``ite #[type, ← mkEq c (toExpr n), none, e, rest]
    mkLambdaFVars #[c] body

/-- The proof of `OnceInitReachedAt` at the value `stored` of the initializer of the cell `cell`
whose counted claim is `reachedName` (with the arguments `kept` of
`ContractCells.reachedArguments?`), which reads the cells `cell.reads` with the small `Int`s `ints`
and the stored values `values`, at the value map `valueE`: `CountedStaticReachedRuns.initReached`
at the claim at `valueE` with the types of the cells it reads, the premise on no argument by
`True.intro`, the body equation `ns.initAt.<c>.certified.code_eq` and the source run of its body
(`Once.runSteps`). -/
def cellCounted (hooks : Module.Hooks) (cell : Cell) (reachedName : Name) (kept : Array Expr)
    (ints : List (Name × Int)) (values : List Expr) (valueE stored : Expr) : TermElabM Expr := do
  let c := cell.read.name
  let cellsValue ← Once.cellsE cell.reads
  let (_, _, typedE) ← WarmModule.cellFacts cellsValue valueE values
  let codeE ← match Quote.quoteCode cell.code with
    | .ok codeE => pure codeE
    | .error reason => throwError "the body of {c}: {reason}"
  let codeEq := reachedName.modifyBase Name.getPrefix ++ `code_eq
  discard <| hooks.addTheorem codeEq (← mkEq kept[10]! codeE) (← mkEqRefl codeE)
    s!"The body of the C definition of `{c}`."
  let theoremName := ``CountedStaticReachedRuns.initReached
  let theoremType ← inferType (mkConst theoremName)
  let mut leading := #[kept[0]!, kept[1]!, kept[2]!, (mkApp kept[3]! valueE).headBeta, kept[4]!,
    kept[5]!, kept[7]!, valueE, kept[8]!, kept[9]!, kept[10]!, kept[11]!, stored]
  -- The equations `initFunction.parameters = []`, `declaration.params.toList = []` and
  -- `entries [] = []`, by `rfl`.
  for _ in [0:3] do
    let .forallE _ equation _ _ ← Meta.instantiateForall theoremType leading
      | throwError "unexpected statement of {theoremName}"
    leading := leading.push (← mkEqRefl equation.appFn!.appArg!)
  let .forallE _ premiseType _ _ ← Meta.instantiateForall theoremType leading
    | throwError "unexpected statement of {theoremName}"
  let premise ← forallTelescope premiseType fun xs _ => mkLambdaFVars xs (mkConst ``True.intro)
  leading := leading.push (← mkExpectedTypeHint premise premiseType)
  leading := leading.push (mkApp2 (mkConst reachedName) valueE typedE)
  let .forallE _ runType _ _ ← Meta.instantiateForall theoremType leading
    | throwError "unexpected statement of {theoremName}"
  let scalars := cell.reads.filter (fun read => (ints.lookup read.name).isNone) |>.map (·.name)
  let run ← Once.runProof runType codeEq (← Once.runSteps scalars ints [] cell.code)
  let reached := mkAppN (mkConst theoremName) (leading.push run)
  check reached
  return reached

/-- The docstring of the claim `CountedNestedCellRuns` of the declaration `f` under `ns` (`add`), at
the claim `reachedName` and the once cells `cellsName`. -/
def doc (ns f reachedName cellsName : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration of `{f}` with the calls of the module of `{f}` \
    closed, from a memory reached from an initial world with statics with the value of each \
    closed term of the once cells `{cellsName}` stored in its cell \
    (`EndToEnd.CountedNestedCellRuns`, by `EndToEnd.CountedStaticReachedRuns.cellInitialRuns` at \
    `{reachedName}`): some memory reached at every code map by the stores of the cells has the \
    cells warm at those values, and the run of `{reachedName}` from every reached memory where \
    they are warm holds at those values; every cell is in the closure of the cells read by the \
    initializers, each before the cells it reads (`EndToEnd.ReadsBefore`); and the initializer \
    of each cell of the closure, the function of `{ns ++ `initAt}.<c>.certified` at the name \
    `<c>` of its closed term, is defined in the program and returns the value of its cell from \
    every reached memory where the cells it reads are warm (`EndToEnd.OnceInitReachedAt`: from \
    `{ns ++ `initAt}.<c>.certified.computes` of the call route for an initializer that reads no \
    cell, from the claim `{ns ++ `initAt}.<c>.certified.refines` of its body and the source run \
    of its body otherwise). A call refinement from that memory, not the startup of the program."

/-- The small `Int` of the stored value `value` of a cell, a tagged payload `intPayload i` of a small
`Int` `i`; none for any other value. -/
def taggedInt? (value : Expr) : MetaM (Option Int) := do
  unless value.isAppOfArity ``CertiLean.Runtime.Value.tagged 1 do return none
  let some payload ← evalNat value.appArg! | return none
  return some (if payload < 2 ^ 31 then (payload : Int) else (payload : Int) - 2 ^ 32)

/-- The proof of `ReadsBefore closureE` at a list literal `closureE`: at each entry, the kernel's
decision that the cells it reads are cells of the entries after it (`Meta.mkDecideProof`). -/
partial def readsBeforeProof (closureE : Expr) : MetaM Expr := do
  let goal := mkApp (mkConst ``ReadsBefore) closureE
  match (← whnfD goal).consumeMData with
  | .const ``True _ => return mkConst ``True.intro
  | .app (.app (.const ``And _) first) second =>
    let .app (.const ``ReadsBefore _) restE := second.consumeMData
      | throwError "unexpected unfolding of ReadsBefore:{indentExpr second}"
    mkExpectedTypeHint (mkApp4 (mkConst ``And.intro) first second (← mkDecideProof first)
      (← readsBeforeProof restE)) goal
  | unfolded => throwError "unexpected unfolding of ReadsBefore:{indentExpr unfolded}"

/-- The values of the cells of a closure, the cells `leaves` that read no cell and the cells
`nested` that read cells, each after the cells it reads, in the program `programE` of the input
`inputE` of the declaration under `ns`: the value that the call route certifies for the initializer
of a leaf at the runtime map `runtimeE` (`WarmModule.closedCell`), and for a nested cell the small
`Int` computed from the values of the cells it reads (`intValue?`). The value map, the small `Int`s
of the cells, and the proofs of `OnceInitReachedAt` of the initializers of the leaves
(`OnceInitRefinesAt.initReached`), with their identifiers and functions, keyed by the names of
their cells. -/
def cellValues (context : Module.Context) (ns : Name) (inputE programE runtimeE : Expr)
    (leaves nested : List Cell) :
    TermElabM (Expr × List (Name × Expr) × List (Name × Int) ×
      Array (Name × Expr × Expr × Expr)) := do
  let configName :=
    if ← Module.inputInline inputE then ``Config.lp64InlineClosure else ``Config.lp64
  let spent ← IO.mkRef ((0 : Nat), (#[] : Array StepCost))
  let mut values : Array (Name × Expr) := #[]
  let mut ints : List (Name × Int) := []
  let mut leafProofs : Array (Name × Expr × Expr × Expr) := #[]
  for cell in leaves do
    let (value, initE, functionE, proof) ← WarmModule.closedCell context ns configName spent
      cell.read ((leaves ++ nested).map (·.read.name)) programE (some runtimeE)
    values := values.push (cell.read.name, value)
    if let some i ← taggedInt? value then ints := (cell.read.name, i) :: ints
    leafProofs := leafProofs.push (cell.read.name, initE, functionE, proof)
  for cell in nested.reverse do
    let some i := intValue? ints [] cell.code
      | throwError "the initializer of {cell.read.name} returns no small Int"
    unless -2 ^ 31 ≤ i && i < 2 ^ 31 do
      throwError "the initializer of {cell.read.name} returns {i}, no small Int"
    values := values.push (cell.read.name, mkApp (mkConst ``CertiLean.Runtime.Value.tagged)
      (toExpr (Source.Model.intPayload i)))
    ints := (cell.read.name, i) :: ints
  let some valueE ← Once.valueMap values.toList | throwError "no once cell"
  let statics := mkApp2 (mkConst ``OnceStatics.mk) (← slotsE []) valueE
  let proofs := leafProofs.map fun (c, initE, functionE, proof) =>
    (c, initE, functionE, mkAppN (mkConst ``OnceInitRefinesAt.initReached)
      #[programE, runtimeE, functionE, ((values.find? (·.1 == c)).map (·.2)).getD valueE, proof,
        statics])
  return (valueE, values.toList, ints, proofs)

/-- The claim `claim arguments` (`CountedNestedCellRuns` or `OnceNestedCellRuns`) at the closure
`cells` of the reads of the declaration of the input `inputE`, and its proof: the proof
`initialProof` of its run from the memory with the cells stored; the kernel's decision that the
cells read are in the closure and that each cell is after the cells it reads (`readsBeforeProof`);
and the proofs `proofs` of `OnceInitReachedAt` of the initializers, with their identifiers and
functions, keyed by the names of their cells (`WarmModule.initializerProof`). -/
def claimProof (claim : Name) (arguments : Array Expr) (inputE closureE : Expr)
    (elements : List Expr) (cells : List Cell) (proofs : Array (Name × Expr × Expr × Expr))
    (initialProof : Expr) : MetaM (Expr × Expr) := do
  let body := ((← getConstInfo claim).instantiateValueLevelParams! []).beta arguments
  let #[initialType, rest] := body.getAppArgs | throwError "unexpected {claim}"
  let #[inClosure, initialized] := rest.getAppArgs | throwError "unexpected {claim}"
  let #[readsBefore, forallClosure] := (← whnfD initialized).getAppArgs
    | throwError "unexpected CellsInitializedReachedAt"
  let initOf ← Module.memPredicate forallClosure
  let initProofs ← (elements.zip cells).mapM fun (element, cell) => do
    let some (_, initE, functionE, proof) := proofs.find? (·.1 == cell.read.name)
      | throwError "no initializer of {cell.read.name}"
    WarmModule.initializerProof (mkApp initOf element).headBeta inputE initE functionE proof
  let initializedProof := mkApp4 (mkConst ``And.intro) readsBefore forallClosure
    (← readsBeforeProof closureE) (← Module.forallMem entryType initOf (elements.zip initProofs))
  return (mkAppN (mkConst claim) arguments,
    mkApp4 (mkConst ``And.intro) initialType rest initialProof
      (mkApp4 (mkConst ``And.intro) inClosure initialized (← mkDecideProof inClosure)
        (← mkExpectedTypeHint initializedProof initialized)))

/-- The closure `cells` of the reads of a declaration and the scale of the heartbeats of its claim
(`ContractCells.bounded`: one share for each initializer it certifies and one for the claim), when
the initializer of some cell reads cells; none otherwise. It throws when a read has no C definition. -/
def nestedClosure? (recording : Recording) (evaluation : Evaluation) (reads : List Once.Read) :
    MetaM (Option (List Cell × Nat)) := do
  let cells ← closure recording evaluation reads
  let nested := cells.filter (!·.reads.isEmpty)
  if nested.isEmpty then return none
  return some (cells, nested.length + 1)

/--
The claim `f.certified.refines_initial_cells` of the contract module route for the declaration of
`context.f` of the recording `recording` with checked drops whose members read the once cells of
`reads` and no ground static, when the initializer of some cell of their closure (`closure`) reads
once cells, and the claim `f.certified.refines_reached` has the form of
`ContractCells.reachedArguments?`: `CountedNestedCellRuns` at the closure. Each initializer that
reads cells is certified by `certifyCell` (the header `header`, the hook `arrayExternals?`, the
declarations `recorded`), all at one base runtime, whose runtime map `initRuntime` is that of the
initializers; the value of each cell is that of its initializer (`cellValues` at `initRuntime`);
each initializer runs from the reached memories where the cells it reads are warm (`cellReached`,
or `OnceInitRefinesAt.initReached`); the run of `refines_reached` from a reached memory with every
cell stored by `ContractCells.cellInitialProof`. Its name with the kernel's heartbeats; nothing
when the claim exists, `refines_reached` is missing or has another form, every initializer reads
no cell (`ContractCells.addCounted`), or when `ContractCells.bounded` fails at the reading or at
the scale of `nestedClosure?`. The reading of the form of `refines_reached` and of the closure is
an attempt of `ContractCells.bounded` of its own, before that of the claim, so that a failure of
either, the end of its heartbeats included, adds nothing and throws nothing but an interrupt.
-/
def add (hooks : Module.Hooks) (context : Module.Context) (recording : Recording) (header : Bool)
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr)) (recorded : Array (Decl .impure))
    (reads : List Once.Read) : TermElabM (Array (Name × Nat)) := do
  let ns := context.f ++ `certified
  let reachedName := ns ++ `refines_reached
  let cellsName := ns ++ `refines_initial_cells
  if reads.isEmpty || (← getEnv).contains cellsName then return #[]
  let some info := (← getEnv).find? reachedName | return #[]
  let reading : TermElabM (Option (Array Expr × List Cell × Nat)) := do
    let some (cells, scale) ← nestedClosure? recording context.evaluation reads | return none
    let some kept ← ContractCells.reachedArguments? info.type
      | noteOtherForm cellsName (toString reachedName) info.type [``CountedStaticReachedRuns]
        return none
    unless (← whnfD kept[6]!).isAppOf ``List.nil do return none
    return some (kept, cells, scale)
  let some (some (kept, cells, scale)) ← ContractCells.bounded cellsName reading (whole := true)
    | return #[]
  let (leaves, nested) := cells.partition (·.reads.isEmpty)
  let attempt : TermElabM Nat := do
    let inputE := mkConst (ns ++ `input)
    let programE := mkConst (ns ++ `program)
    -- The initializers that read cells, certified at one base runtime.
    let certified ← nested.mapM fun cell => do
      match ← certifyCell hooks context recording header arrayExternals? recorded ns cell with
      | .once refinesName kept => pure (refinesName, kept)
      | .counted reachedName _ => throwError "{reachedName} is at the counted runtime"
    let some (_, first) := certified.head? | throwError "no initializer reads a once cell"
    let (base, initIds) := (first[0]!, first[1]!)
    for (refinesName, kept) in certified do
      unless (← isDefEq kept[0]! base) && (← isDefEq kept[1]! initIds) do
        throwError "{refinesName} is at another base runtime"
    unless ← isDefEq initIds (mkConst ``dispatcherIds) do
      throwError "the initializers are at the projection identifiers {initIds}"
    let runtimeE ← initRuntime base
    let (valueE, values, ints, leafProofs) ← cellValues context ns inputE programE runtimeE
      leaves nested
    let storedOf (c : Name) : Expr := (values.lookup c).getD valueE
    -- The run of each initializer from the reached memories where the cells it reads are warm.
    let mut proofs := leafProofs
    for cell in nested, (refinesName, kept) in certified do
      let reached ← cellReached hooks cell refinesName kept ints
        (cell.reads.map (storedOf ·.name)) valueE (storedOf cell.read.name)
      proofs := proofs.push (cell.read.name, Once.identifierE cell.read.initName, kept[3]!, reached)
    let (elements, closureE, initsE) ← closureLiterals cells
    let cellsValue ← Once.cellsE reads
    let (chunkE, targetsE, typedE) ← WarmModule.cellFacts cellsValue valueE
      (reads.map (storedOf ·.name))
    let initialProof ← ContractCells.cellInitialProof #[] [] inputE kept reachedName cellsValue
      valueE chunkE targetsE typedE
    let arguments := #[programE, kept[1]!, ← constantMap runtimeE, kept[2]!,
      ← constantMap initIds] ++ kept.extract 3 7 ++
      #[cellsValue, closureE, initsE, valueE] ++ kept.extract 8 12
    let (type, value) ← claimProof ``CountedNestedCellRuns arguments inputE closureE elements cells
      proofs initialProof
    hooks.addTheorem cellsName type value (doc ns context.f reachedName (ns ++ `cells))
  let some beats ← ContractCells.bounded cellsName attempt scale | return #[]
  return #[(cellsName, beats)]

/-- The docstring of the claim `OnceNestedCellRuns` of the declaration `f` under `ns` (`addOnce`), at
the claim `refinesName` and the once cells `cellsName`. -/
def onceDoc (ns f refinesName cellsName : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration of `{f}` from the initial memory of the program \
    with the value of each closed term of the once cells `{cellsName}` stored in its cell \
    (`EndToEnd.OnceNestedCellRuns`, by `EndToEnd.OnceCallRefines.cellInitialRuns` at \
    `{refinesName}`); every cell is in the closure of the cells read by the initializers, each \
    before the cells it reads (`EndToEnd.ReadsBefore`); and the initializer of each cell of the \
    closure, the function of `{ns ++ `initAt}.<c>.certified` at the name `<c>` of its closed \
    term, is defined in the program and returns the value of its cell from every reached memory \
    where the cells it reads are warm (`EndToEnd.OnceInitReachedAt`, at the runtime map of its own \
    claim). A call refinement from that memory, not the startup of the program."

/--
The claim `f.certified.refines_initial_cells` of the once route for the declaration of `context.f`
of the recording `recording` whose claim `f.certified.refines` is `∀ value typed, OnceCallRefines`
at the once cells of `reads`, when the initializer of some cell of their closure (`closure`) reads
once cells: `OnceNestedCellRuns` at the closure. Each initializer that reads cells is certified by
`certifyCell` (the header `header`, the hook `arrayExternals?`, the declarations `recorded`) and
runs at the runtime map of its own claim (`CellClaim.runtime`: `cellReached` for a claim of the
contract once route, `cellCounted` for a counted one), the initializers that read no cell at that of
the first (`cellValues`); the run of `refines` from the initial memory with every cell stored by
`OnceCallRefines.cellInitialRuns`. Its name with the kernel's heartbeats; nothing when the claim
exists, `refines` has another form, every initializer reads no cell, or `ContractCells.bounded`
fails at the reading or at the scale of `nestedClosure?`. The reading of the form of `refines` and
of the closure is an attempt of `ContractCells.bounded` of its own, before that of the claim, so
that a failure of either, the end of its heartbeats included, adds nothing and throws nothing but
an interrupt.
-/
def addOnce (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (header : Bool) (arrayExternals? : Option (Expr → Expr → TermElabM Expr))
    (recorded : Array (Decl .impure)) (reads : List Once.Read) :
    TermElabM (Array (Name × Nat)) := do
  let ns := context.f ++ `certified
  let refinesName := ns ++ `refines
  let cellsName := ns ++ `refines_initial_cells
  if reads.isEmpty || (← getEnv).contains cellsName then return #[]
  let some info := (← getEnv).find? refinesName | return #[]
  let reading : TermElabM (Option ((Expr × Expr × Expr) × List Cell × Nat)) := do
    let some (cells, scale) ← nestedClosure? recording context.evaluation reads | return none
    let some (function, declaration, code) ← forallBoundedTelescope info.type (some 2)
        fun binders body => do
          let body := body.consumeMData
          unless binders.size == 2 && body.isAppOfArity ``OnceCallRefines 5 do return none
          let arguments := body.getAppArgs
          let reads (e : Expr) := e.hasAnyFVar fun id => binders.any (·.fvarId! == id)
          if [arguments[0]!, arguments[2]!, arguments[3]!, arguments[4]!].any reads then
            return none
          return some (arguments[2]!, arguments[3]!, arguments[4]!)
      | noteOtherForm cellsName (toString refinesName) info.type [``WarmCallRefines, ``WarmCountedRefines]
        return none
    return some ((function, declaration, code), cells, scale)
  let some (some ((function, declaration, code), cells, scale)) ←
      ContractCells.bounded cellsName reading (whole := true)
    | return #[]
  let (leaves, nested) := cells.partition (·.reads.isEmpty)
  let attempt : TermElabM Nat := do
    let inputE := mkConst (ns ++ `input)
    let programE := mkConst (ns ++ `program)
    let claims ← nested.mapM (certifyCell hooks context recording header arrayExternals?
      recorded ns)
    let some first := claims.head? | throwError "no initializer reads a once cell"
    let (leafRuntime, _) ← first.runtime
    let idsE := mkConst ``dispatcherIds
    let (valueE, values, ints, leafProofs) ← cellValues context ns inputE programE leafRuntime
      leaves nested
    let storedOf (c : Name) : Expr := (values.lookup c).getD valueE
    -- The run of each initializer from the reached memories where the cells it reads are warm.
    let mut proofs := leafProofs
    let mut runtimes : Array (Name × Expr) := #[]
    let mut identifiers : Array (Name × Expr) := #[]
    for cell in nested, claim in claims do
      let c := cell.read.name
      let (runtime, ids) ← claim.runtime
      runtimes := runtimes.push (c, runtime)
      identifiers := identifiers.push (c, ids)
      let reads := cell.reads.map (storedOf ·.name)
      let (reached, functionE) ← match claim with
        | .once name kept =>
          pure (← cellReached hooks cell name kept ints reads valueE (storedOf c), kept[3]!)
        | .counted name kept =>
          pure (← cellCounted hooks cell name kept ints reads valueE (storedOf c), kept[8]!)
      proofs := proofs.push (c, Once.identifierE cell.read.initName, functionE, reached)
    let runtimeE ← nameMap (← inferType leafRuntime) runtimes.toList leafRuntime
    let initIds ← nameMap (← inferType idsE) identifiers.toList idsE
    -- The closure, its initializers and the run of the reader.
    let (elements, closureE, initsE) ← closureLiterals cells
    let cellsValue ← Once.cellsE reads
    let (chunkE, targetsE, typedE) ← WarmModule.cellFacts cellsValue valueE
      (reads.map (storedOf ·.name))
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let theoremName := ``OnceCallRefines.cellInitialRuns
    let theoremType ← inferType (mkConst theoremName)
    let leading := #[inputE, checked, checked, cellsValue, valueE, chunkE]
    let .forallE _ fitsType _ _ ← Meta.instantiateForall theoremType leading
      | throwError "unexpected statement of {theoremName}"
    let fits ← WarmModule.chunkFits fitsType
    let .forallE _ distinctType _ _ ←
        Meta.instantiateForall theoremType (leading ++ #[fits, checked])
      | throwError "unexpected statement of {theoremName}"
    let initialProof := mkAppN (mkConst theoremName) (leading ++ #[fits, checked,
      ← mkDecideProof distinctType, checked, targetsE, typedE, function, declaration, code,
      mkConst refinesName])
    let initialArguments := (← whnfR (← inferType initialProof)).getAppArgs
    let arguments := #[programE, initialArguments[1]!, runtimeE, initIds, cellsValue, closureE,
      initsE, valueE, function, declaration, code]
    let (type, value) ← claimProof ``OnceNestedCellRuns arguments inputE closureE elements cells
      proofs initialProof
    hooks.addTheorem cellsName type value (onceDoc ns context.f refinesName (ns ++ `cells))
  let some beats ← ContractCells.bounded cellsName attempt scale | return #[]
  return #[(cellsName, beats)]

/-- The claim with no premise of the once route for the declaration of `context.f`: that of
`noPremise` at the closed terms `names` read (`Once.addNoPremiseClaim`), else, when it adds neither
`refines_initial_closed` nor `refines_initial_nested`, that of `addOnce` at the once reads of the
members of `context` (`ContractModule.moduleReads`), whose heartbeats the cost adds. -/
def addNoPremise (noPremise : List Name → TermElabM KernelCost) (hooks : Module.Hooks)
    (context : Module.Context) (recording : Recording) (header : Bool)
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr)) (names : List Name) :
    TermElabM KernelCost := do
  let cost ← noPremise names
  let ns := context.f ++ `certified
  let env ← getEnv
  if let some init := [ns ++ `refines_initial_closed, ns ++ `refines_initial_nested].find? env.contains then
    -- Try source correctness only after the kernel accepts the initializer.
    let total := ns ++ `total_warm
    let some beats ← ContractCells.bounded total (do
        let some proof ← Once.scalarTotal? context init | return 0
        hooks.addTheorem total (← inferType proof) proof
          s!"From the program's initial memory a call of `{context.f}` returns the Lean value. \
             A compatible initialized memory exists. From every such memory, all executions \
             at the dispatcher terminate and return that value.")
      | return cost
    return { cost with heartbeats := cost.heartbeats + beats }
  let added ← addOnce hooks context recording header arrayExternals?
    recording.internalized.declarations
    (ContractModule.moduleReads recording context.evaluation context.members)
  return { cost with heartbeats := added.foldl (· + ·.2) cost.heartbeats }

/-- `ContractModule.attemptWithRoots`, then, when the route takes the module, the claim of `add` at
the once reads `reads` of the recording `recording`, which keeps the costs of the route: `add`
throws nothing but an interrupt. -/
def attemptWithRoots (recording : Recording) (memberRoots : List Name) (hooks : Module.Hooks)
    (context : Module.Context) (header : Bool) (headers : List Calls.HeaderNode)
    (linksE linkedE : Expr) (reads : List Once.Read)
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr))
    (recorded : Array (Decl .impure)) :
    TermElabM (Except String (Array (Name × Nat))) := do
  match ← ContractModule.attemptWithRoots memberRoots hooks context header headers linksE linkedE
      reads arrayExternals? recorded with
  | .ok costs => return .ok (costs ++
      (← add hooks context recording header arrayExternals? recorded reads))
  | .error error => return .error error

end CertiLean.Tactic.Certify.NestedCells
