/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.Static.ClosureWorld

public import CertiLean.EndToEnd.Closing.Counted.ReadInitial
public import CertiLean.EndToEnd.Closing.Counted.ReadStatics
public import CertiLean.Tactic.Certify.Counted
public import CertiLean.Tactic.Certify.Static.Initial
public import CertiLean.Tactic.Certify.Warm.Module

/-!
# The counted read route of `certilean`

The warm module route (`Tactic.Certify.WarmModule`) for a module whose members read ground statics
or closed terms through their once cells, with the members of the counted route on the module route:
`f` may be of the line route or of the line route after partial applications (`members?`), and a
member of the validator route or of the line route after partial applications
(`Module.addMemberReady`), whose body may partially apply functions of the C file and of other
modules. One table of statics `f.certified.tables_statics` and one table of once cells
`f.certified.tables_cells` serve every member, as on the warm module route. Each member's body is
certified at the two tables over the generated callee of its readiness
(`Closing.Input.CalleeEntryReady.callee`), with the partial applications at the arities of the
members and of the functions they partially apply (`Module.memberPapTargets`,
`Counted.tablePapTargets`), by one kernel evaluation of `BodyModule.validateAt` at `counted = true`
(`BodyModule.validateAt_sound`). `f.certified.refines` states, for every map `value` of values of the
IR types of the cells, `Closing.WarmModuleCountedRefinesAt` at `Closing.TablesWarm` over the stored
values `Closing.tablesStored`, from `Closing.tablesCountedRefines_linked` with the callees of
`Closing.Input.CalleeEntryReady.exists_tablesCallee`, the kernel's checks
`Closing.Input.staticTableCheck` and `Closing.Input.onceCellsCheck` of each member, and
`Closing.tablesUnmapped` of the module.

* `CountedRead.members?`: the members of the route.
* `CountedRead.certify`: the route.
* `CountedRead.certifyWarm`: the warm module route, and this route for a module that the warm
  module route does not take.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedRead

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The members of the counted read route for the definition `index` of `evaluation`
(`Module.members?`): for a body of the line route (`line`), with the module of the definition alone
when it calls itself (`Module.callsItself`); for a body of the line route after partial applications
(`papLine`) that applies no closure (`appliesClosure`, the closure route of the counted route's),
with the module of the definition alone when it reaches no other definition; none otherwise. -/
def members? (evaluation : Evaluation) (index : Nat) (line papLine : Bool) : Option (List Nat) :=
  if line then Module.members? evaluation index (Module.callsItself evaluation index)
  else if papLine && !(evaluation.definitions[index]?.any fun definition =>
      match definition.declaration.value with
      | .code code => appliesClosure code
      | .extern _ => false) then
    Module.members? evaluation index true
  else none

/--
The counted read route for `f` (see the module docstring), over the recording `recording` of `f`,
with `f` of the route of its readiness `f.certified.ready` (the line route or the line route after
partial applications). It adds the inputs and readiness theorems of the members other than `f`
(`Module.addMemberReady`, of the line route, the validator route or the line route after partial
applications), the tables `f.certified.tables_statics` and `f.certified.tables_cells`, the
`CalleeBodyReadyWith … true` theorems of the members' bodies and `f.certified.refines`, and returns
the names of the theorems with the kernel's heartbeats. It throws when the members read no static
and no once cell, when `f` or a member is of none of these routes, when the search leaves a hole in
a member's body or when the kernel rejects a check.
-/
def certify (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (entryName? : Option Name := none) :
    TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let functionTable := context.evaluation.functions
  -- The tables: the statics and the once reads of the members' bodies, without repetitions.
  let codes := context.members.filterMap (WarmModule.codeAt context.evaluation)
  let statics := codes.foldl (fun found code => Statics.staticReads functionTable code found) #[]
  let reads := codes.foldl (fun reads code =>
      (Once.onceReadsWithin recording functionTable code).foldl
        (fun reads read => if reads.any (·.name == read.name) then reads else reads ++ [read])
        reads) []
  if statics.isEmpty && reads.isEmpty then
    throwError "counted read: the members read no static and no once cell"
  let mut costs : Array (Name × Nat) := #[]
  -- The members with the readiness structure of each: `f` is of the route of the type of
  -- `f.certified.ready` (`Closing.Input.LineCalleeReady` or `Closing.Input.PapLineCalleeReady`), the
  -- others of one of the routes of `Module.addMemberReady`.
  let route := (← inferType (mkConst (ns ++ `ready))).getAppFn.constName
  unless route == ``Closing.Input.LineCalleeReady || route == ``Closing.Input.PapLineCalleeReady do
    throwError "counted read: {context.f} is of neither the line route nor the line route after \
      partial applications"
  let mut members : Array Module.Member :=
    #[{ name := entryName?.getD context.f, input := mkConst (ns ++ `input), ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }]
  -- A forwarding initializer may need the inline header for its literal. All the helpers
  -- must refer to that same checked program, including its header.
  let inline ← Module.inputInline members[0]!.input
  let mut routes : Array Name := #[route]
  for j in context.members.tail do
    let (member, route, heartbeats) ← Module.addMemberReady hooks context inline true j
    costs := costs.push (member.ready.constName, heartbeats)
    members := members.push member
    routes := routes.push route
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
  -- The arities of the partial applications: those of the members and of the other functions that
  -- the members partially apply.
  let globalsE ← Counted.aritiesE declarationsE
    (Counted.memberTargetsE? context.evaluation context.evaluationE context.members)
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
  -- The members' bodies at the two tables, with counts, over the generated callees of their
  -- readiness: the entry facts, the facts of the body and the body theorem of each.
  let mut bodies : Array (Expr × Expr × Expr) := #[]
  for h : position in [0:members.size] do
    let member := members[position]
    let programE := mkApp (mkConst ``Closing.Input.program) member.input
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let memberCertificateE := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let profileE ← Module.profileAtInput member.input
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let profileE ← if inline then Once.profileInline member.input profileE else pure profileE
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let onceTargetsE ← mkListLit (mkApp (mkConst ``OnceTarget) programE)
      (← liftMetaM (reads.mapM (Once.targetE member.input)))
    let moduleE := mkApp5 (mkConst ``BodyModule.mk) programE functionsE
      (← mkListLit targetType (targets programE)) staticsE onceTargetsE
    let route := routes[position]!
    let entryReadyE := mkApp2 (mkConst (route ++ `toCalleeEntryReady)) member.input member.ready
    let bodyE := mkApp2 (mkConst (route ++ `calleeBody)) member.input member.ready
    let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
      #[member.input, entryReadyE, bodyE, programE, runtimeE,
        ← Module.sameInputE member.input programE]
    let codeE := mkApp (mkConst ``Closing.Input.code) member.input
    let search : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
        targetNames, checkNodes := false, counted := true, onceNames }
    let (witness, holes) ← (Body.search search codeE).run #[]
    unless holes.isEmpty do
      throwError "counted read: the witness {Body.witnessFormat witness} of the member \
        {member.name} has holes"
    let witnessE ← Body.witnessExpr witness
    let valid ← mkAppM ``BodyModule.validateAt
      #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeE]
    let type ← mkAppM ``CalleeBodyReadyWith
      #[memberCertificateE, programE, runtimeE, mkConst ``EndToEnd.dispatcherIds, declarationsE,
        primitivesE, functionsE, ← Body.joinedCallee calleeE, mkConst ``Bool.true, staticsE, cellsE,
        mkConst ``Bool.false, mkConst ``Bool.false, codeE]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId! ``BodyModule.validateAt_sound #[← WarmModule.boolCheck valid]
    let heartbeats ← hooks.addTheorem member.bodyReady type (← instantiateMVars goal)
      s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified with \
        counts over the generated callee of its readiness at the statics `{staticsName}` and the \
        once cells `{cellsName}` (`CalleeBodyReadyWith … true`) in the module of the members and \
        the function map `Closing.moduleLinkedFunctions`: one kernel evaluation of \
        `BodyModule.validateAt` at `counted = true` under the profile `BodyProfile.dispatcher` \
        on the witness `{Body.witnessFormat witness}` (`BodyModule.validateAt_sound`).{Once.inlineDoc inline}"
    costs := costs.push (member.bodyReady, heartbeats)
    bodies := bodies.push (entryReadyE, bodyE, mkConst member.bodyReady)
  -- The claim: for every `value` of values of the IR types of the cells, at the statement of
  -- `Closing.tablesCountedRefines_linked`, whose `checkedProgramInput` holds by `rfl`.
  let first := members[0]!
  let firstProgramE := mkApp (mkConst ``Closing.Input.program) first.input
  let idsE := mkConst ``EndToEnd.dispatcherIds
  let leading := #[first.input, membersE, firstProgramE,
    mkApp (mkConst ``EndToEnd.dispatcher) firstProgramE, idsE]
  let statement ← inferType (mkConst ``Closing.tablesCountedRefines_linked)
  let .forallE _ checkedType _ _ ← Meta.instantiateForall statement leading
    | throwError "counted read: unexpected statement {statement}"
  let some (checkedSort, _, checkedRight) := checkedType.eq?
    | throwError "counted read: unexpected statement {checkedType}"
  let checked := mkApp2 (mkConst ``Eq.refl [← getLevel checkedSort]) checkedSort checkedRight
  let unmapped ← WarmModule.boolCheck
    (mkApp3 (mkConst ``Closing.tablesUnmapped) functionsE staticsE cellsE)
  let codeE := mkConst (ns ++ `code)
  let programE := mkConst (ns ++ `program)
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
  let (claimType, claimValue) ← withLocalDeclD `value valueType fun value => do
    let typedOf ← withLocalDeclD `entry Once.cellType fun entry => do
      mkLambdaFVars #[entry] (← mkAppM ``GeneratedValueType
        #[mkApp value (← mkAppM ``Prod.fst #[entry]),
          ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[entry]]])
    let typedType ← Module.forallMemType Once.cellType typedOf cellsE
    withLocalDeclD `typed typedType fun typed => do
      let arguments := leading ++
        #[checked, linksE, linkedE, mkConst ``Bool.true, globalsE, staticsE, cellsE, value]
      let refinesStatement ← Meta.instantiateForall statement arguments
      let .forallE _ calleesType (.forallE _ notExternType (.forallE _ nodupType _ _) _) _ :=
          refinesStatement
        | throwError "counted read: unexpected statement {refinesStatement}"
      let .forallE memberName memberType (.forallE _ _ calleeType _) _ := calleesType
        | throwError "counted read: unexpected statement {calleesType}"
      if calleeType.hasLooseBVar 0 then
        throwError "counted read: unexpected statement {calleesType}"
      let p := Expr.lam memberName memberType (calleeType.lowerLooseBVars 1 1) .default
      let inputs := members.toList.map (·.input)
      let mut elements : List (Expr × Expr) := []
      for h : index in [0:members.size] do
        let member := members[index]
        let some (entryReadyE, bodyE, bodyReadyE) := bodies[index]?
          | throwError "counted read: no body theorem of the member {member.name}"
        let calleeProof := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.exists_tablesCallee)
          #[member.input, entryReadyE, bodyE, membersE, ← Module.memOf membersE index,
            declarationsE, primitivesE, functionsE, mkConst ``Bool.true, Module.lookupOf member,
            staticsE, cellsE,
            ← WarmModule.boolCheck
              (mkApp2 (mkConst ``Closing.Input.staticTableCheck) member.input staticsE),
            ← WarmModule.boolCheck
              (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) member.input cellsE),
            unmapped, bodyReadyE, value]
        elements := elements ++ [(member.input, calleeProof)]
      let calleesProof ← Module.forallMem inputType p elements
      let notExtern ← Module.notExterns notExternType (inputs.zip (bodies.toList.map (·.1)))
      let nodup ← mkDecideProof nodupType
      let tail ← mkListLit inputType inputs.tail
      let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
      let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) codeE
      let valueEq := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
      let warmE := mkAppN (mkConst ``Closing.TablesWarm)
        #[membersE, ← mkProjection firstProgramE `input, staticsE, cellsE, value]
      let storedE := mkApp3 (mkConst ``Closing.tablesStored) staticsE cellsE value
      let type := mkAppN (mkConst ``Closing.WarmModuleCountedRefinesAt)
        #[warmE, programE, mkApp (mkConst ``EndToEnd.dispatcher) programE, idsE, globalsE,
          storedE, declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE]
      let proof := mkAppN (mkConst ``Closing.tablesCountedRefines_linked)
        (arguments ++ #[calleesProof, notExtern, nodup, unmapped, typed,
          ← Counted.trueImpliesProof
            (mkApp2 (mkConst ``CertiLean.Runtime.declsGuarded) (mkConst ``Bool.true)
              declarationsE),
          first.input, mem, valueEq, Module.lookupOf first])
      return (← mkForallFVars #[value, typed] type, ← mkLambdaFVars #[value, typed] proof)
  let refinesName := ns ++ `refines
  let heartbeats ← hooks.addTheorem refinesName claimType claimValue
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls of \
      the module of `{context.f}` and its callees closed and the partial applications at the \
      arities of the members and of the functions they partially apply, from the caller worlds \
      where the statics `{staticsName}` are placed and the once cells `{cellsName}` are warm \
      (`Closing.TablesWarm`) and whose memory has the counts, over their stored values \
      (`Closing.tablesStored`), for every map `value` of values of the IR types of the cells \
      (`Closing.WarmModuleCountedRefinesAt` from headroom 0 to headroom 0, compiler IR → C refinement under \
      the premise `Closing.TablesWarm` and {Counted.premise})."
  costs := costs.push (refinesName, heartbeats)
  -- For a table of closure globals with boxed captures the initial heap supplies placement and counts.
  -- Keep the open theorem and add its specialization only when the kernel checks the readback.
  if reads.isEmpty && entryName?.isNone then
    let items := (context.evaluation.fileUnit Config.lp64).items
    let closures := statics.all fun (_, name) =>
      match ToClight.pointerGroundValue? items 1 name with
      | some (.closure _ arity fixed) => fixed.length < arity && Closing.boxedCaptures fixed
      | _ => false
    if closures then
      let initialName := ns ++ `refines_initial_closures
      let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let initialArgs := #[declarationsE, mkConst (ns ++ `function),
        mkConst (ns ++ `declaration), codeE]
      let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
      let initialType := mkAppN (mkConst ``Closing.WarmModuleCountedInitialRuns)
        (#[programE, runtimeE, globalsE, staticsE] ++ initialArgs)
      let initialValue := mkAppN (mkConst ``Closing.WarmModuleCountedRefinesAt.initialRuns)
        (#[first.input, runtimeE, globalsE, staticsE, toExpr statics.toList, ← mkEqRefl staticsE,
           checked, checked, membersE, checked] ++ initialArgs ++ #[mkConst refinesName])
      let initial ← attemptOr
        (some <$> hooks.addTheorem initialName initialType initialValue
          s!"The counted call of `{context.f}` from the initial memory with the checked \
            closure objects of `{staticsName}` in the initial source heap, for every decoding \
            of the stored code symbols (`Closing.WarmModuleCountedInitialRuns`).")
        fun e => do
          claimFails initialName e
          pure none
      if let some heartbeats := initial then
        costs := costs.push (initialName, heartbeats)
        let later := initialName.appendAfter "_reached"
        -- Use the positions of this header's file. The kernel checks the same plan
        -- against the actual program certificate and reads back each code symbol.
        let attempt : TermElabM Nat := do
          let .ok tables := StaticInitial.planFor items context.evaluation recording statics
            | throwError "no plan for the closure statics"
          let itemsE ← mkAppM ``Surface.TranslationUnit.items
            #[← mkAppM ``Program.Certificate.surfaceUnit
              #[mkApp (mkConst ``Closing.Input.programCertificate) first.input]]
          let plan := mkAppN (mkConst ``StaticPlan.ofTables)
            #[itemsE, toExpr tables.positions, toExpr tables.splits, toExpr tables.functions]
          let sound := mkAppN (mkConst ``StaticPlan.sound_of_check)
            #[plan, itemsE, ← mkEqRefl (mkApp (mkConst ``ToClight.shapeTable) itemsE), checked]
          let named := mkApp3 (mkConst ``StaticPlan.named_of_check) plan
            (mkApp (mkConst ``Closing.Input.directContext) first.input) checked
          let proof := mkAppN (mkConst ``Closing.WarmModuleCountedRefinesAt.readStatics)
            (#[first.input, runtimeE, globalsE, plan, toExpr statics.toList, staticsE, membersE,
              ← mkEqRefl staticsE, sound, named, checked, checked] ++ initialArgs ++ #[mkConst refinesName])
          hooks.addTheorem later (← inferType proof) proof
            "The checked static image supplies the closure pointers and counts from the initial \
              memory through caller placements of closures and constructor objects."
        if let some cost ← attemptOr (some <$> attempt) (fun e => do
            claimFails later e
            return none) then
          costs := costs.push (later, cost)
  return costs

/-- The warm module route for `f` (`WarmModule.certify`), and the counted read route (`certify`)
when the warm module route throws, from the environment before it. -/
def certifyWarm (hooks : Module.Hooks) (context : Module.Context) (recording : Recording) :
    TermElabM (Array (Name × Nat)) := do
  attemptOr (limits := false) (WarmModule.certify hooks context recording) fun error => do
    stepFails ((certileanNamespace (← getEnv) context.f).str "warm module route") error
    certify hooks context recording

end CertiLean.Tactic.Certify.CountedRead
