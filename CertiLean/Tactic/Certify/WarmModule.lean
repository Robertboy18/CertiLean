/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.WarmTables
import CertiLean.EndToEnd.Closing.WarmInitial
import CertiLean.Tactic.Certify.Module
import CertiLean.Tactic.Certify.Once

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
-/

namespace CertiLean.Tactic.Certify.WarmModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The proof of `elements[index] ∈ elements` for the elements `elements` of the type `type`
(`List.mem_cons_self`, `List.mem_cons_of_mem`). -/
def memE (type : Expr) : List Expr → Nat → MetaM Expr
  | [], _ => throwError "memE: no element at the index"
  | element :: rest, 0 => do
      return mkApp3 (mkConst ``List.mem_cons_self [0]) type element (← mkListLit type rest)
  | element :: rest, index + 1 => do
      let target := rest[index]!
      return mkAppN (mkConst ``List.mem_cons_of_mem [0])
        #[type, element, target, ← mkListLit type rest, ← memE type rest index]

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
  let ns := context.f ++ `certified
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
        primitivesE, functionsE, calleeE, mkConst ``Bool.false, staticsE, cellsE,
        mkConst ``Bool.false, mkConst ``Bool.false, codeE]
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
          #[member.input, membersE, member.ready, ← memE inputType inputs index,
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
  -- With ground statics and no once cell: the claim from the initial memory of the program
  -- (`Closing.WarmModuleCallRefinesAt.valueInitialRuns` at the claim), with the strings of the
  -- statics whose pointer globals hold a string (`pointerGroundValue?` with fuel 1, as the
  -- kernel's checks read them), when the kernel passes those checks.
  if reads.isEmpty then
    let items := (context.evaluation.fileUnit Config.lp64).items
    let strings := statics.toList.filterMap fun (name, cName) =>
      match EmitC.ToClight.pointerGroundValue? items 1 cName with
      | some (.string data) => some (name, data)
      | _ => none
    let stringsE := toExpr strings
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]
    let tableE := mkApp2 (mkConst ``Eq.refl [Level.one])
      (mkApp (mkConst ``List [.zero]) entryType) staticsE
    let recordedE ← mkAppM ``Array.toList #[mkApp
      (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
      (mkApp (mkConst ``Recording.internalized) context.recordE)]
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
    let initial ← tryCatchRuntimeEx
      (some <$> hooks.addTheorem refinesName initialType initialValue
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls \
          of the module of `{context.f}` and its callees closed, over the ground statics \
          `{staticsName}`, \
          from the initial memory of the program and the initial source state with the object \
          of every static (`Closing.WarmModuleValueInitialRuns`, claim level 1): the program \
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
      fun _ => pure none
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
      level 1 under the premise `Closing.TablesWarm`)."
  costs := costs.push (refinesName, heartbeats)
  return costs

end CertiLean.Tactic.Certify.WarmModule
