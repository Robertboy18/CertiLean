/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.RouteCallee
import CertiLean.Tactic.Certify.ClosureForward
import CertiLean.Tactic.Certify.ContractCells
import CertiLean.Tactic.Certify.ContractModule.Table
import CertiLean.Tactic.Certify.RouteClaim

/-!
# The counted route of certify

`CountedRoute.build` certifies a declaration whose module has reference-count steps that are not
persistent beside `cases`, join points, resets, reuses, contract calls, calls of the module and reads
of closed terms (`Reads`), at the inline-closure header. It finds the witness of every body
(`witness`), whose check is one evaluation of `RouteWitness.check` by the kernel, and states the
claim `HeaderRouteModuleCallRefines`, or with closed terms `HeaderRouteTablesModuleCallRefines`, with
its form at the reached memories (`CountedReachedRuns.of_route`, `CountedStaticReachedRuns.of_route`).
A node that the route has no case for is the reason of the rejection. It is meta code and states no
theorem itself.
-/

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The closed terms that the bodies of a module read: the ground statics, each with its C name, and
the once cells. -/
structure Reads where
  statics : Array (Name × String)
  cells : List Once.Read

/-- Whether the module reads no closed term. -/
def Reads.isEmpty (reads : Reads) : Bool := reads.statics.isEmpty && reads.cells.isEmpty

/-- The closed terms that the bodies of the definitions `members` of `evaluation` read, by the
recording `recording` (`ContractModule.moduleReads`), with the statics closed under the fields of the
constructor statics (`Statics.closeReads`). -/
def readsOf (recording : Recording) (evaluation : Evaluation) (members : List Nat) : Reads :=
  let definitions := members.filterMap (evaluation.definitions[·]?)
  let found := definitions.foldl (init := #[]) fun found definition =>
    match definition.declaration.value with
    | .code code => Statics.staticReads evaluation.functions code found
    | .extern _ => found
  { statics := (Statics.closeReads evaluation.functions recording.internalized.declarations
      found).filter fun entry => !definitions.any (·.declaration.name == entry.1)
    cells := ContractModule.moduleReads recording evaluation members }

/-- The certificate of a use of the constant or function `name` of a module with the closed terms
`reads`, alone: the read of a static or of a once cell, or a call with the index of its call target
by `target?`. -/
def Reads.node? (reads : Reads) (target? : Name → Option Nat) (name : Name) : Option BodyWitness :=
  if reads.statics.any (·.1 == name) then some (.read .leaf)
  else match reads.cells.findIdx? (·.name == name) with
    | some index => some (.once index .leaf)
    | none => (target? name).map (.call · .leaf)

/-- The certificate of the `let` `declaration` alone, with that of a use of a name by `node?`. -/
def letNode (node? : Name → Option BodyWitness) (declaration : LetDecl .impure) :
    Except String BodyWitness :=
  match declaration.value with
  | .fap name _ =>
      match node? name with
      | some node => .ok node
      | none => .error s!"the counted route has no call target for `{name}`"
  | .pap .. => .ok (.pap .leaf)
  | .isShared _ => .ok (.isShared .leaf)
  | _ => .ok (.value .leaf)

/-- Whether `declaration` before `next` is a call of `self` in tail position. -/
def selfTail (self : Name) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value, next with
  | .fap name _, .return result => name == self && result == declaration.fvarId
  | _, _ => false

/-- The witness of `code` for `RouteWitness.check` in the body of `self`, whose locals have the names
`names`, with the nodes `node?` of the uses of names: one node per construct, or the first node that
the route has no case for. -/
partial def witness (node? : Name → Option BodyWitness) (self : Name) (names : List (FVarId × Name)) :
    Code .impure → Except String RouteWitness
  | .return _ | .unreach _ => .ok .leaf
  | .let declaration next => do
      if selfTail self declaration next then return .tail
      match declaration.value with
      | .box .. | .unbox _ => return .plain (← witness node? self names next)
      | _ => return .step (← letNode node? declaration) (← witness node? self names next)
  | .inc _ _ _ false next | .dec _ _ _ false none next =>
      return .step (.rc .leaf) (← witness node? self names next)
  | .inc _ _ _ true next | .dec _ _ _ _ _ next | .setTag _ _ next | .sset _ _ _ _ _ next
  | .uset _ _ _ next | .del _ next => return .plain (← witness node? self names next)
  | .oset _ _ _ next => return .step (.objectSet .leaf) (← witness node? self names next)
  | .jp declaration next =>
      return .join (← witness node? self names declaration.value)
        (← witness node? self names next)
  | .jmp _ _ => .ok .jump
  | .cases cases =>
      return .cases (← cases.alts.toList.mapM fun alternative =>
        witness node? self names alternative.getCode)
  | code => .error s!"the counted route has no case for the node: {codeText names code}"

/-- The expression of a witness. -/
partial def witnessExpr : RouteWitness → MetaM Expr
  | .leaf => return mkConst ``RouteWitness.leaf
  | .tail => return mkConst ``RouteWitness.tail
  | .step node next =>
      return mkApp2 (mkConst ``RouteWitness.step) (← Body.witnessExpr node) (← witnessExpr next)
  | .plain next => return mkApp (mkConst ``RouteWitness.plain) (← witnessExpr next)
  | .join body next =>
      return mkApp2 (mkConst ``RouteWitness.join) (← witnessExpr body) (← witnessExpr next)
  | .jump => return mkConst ``RouteWitness.jump
  | .cases arms =>
      return mkApp (mkConst ``RouteWitness.cases)
        (← mkListLit (mkConst ``RouteWitness) (← arms.mapM witnessExpr))

/-- The first node of `code` of which `p` holds, in join bodies and arms too. -/
partial def firstNode? (p : Code .impure → Bool) (code : Code .impure) : Option (Code .impure) :=
  if p code then some code else match code with
    | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
    | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next =>
        firstNode? p next
    | .jp declaration next => firstNode? p declaration.value <|> firstNode? p next
    | .cases cases =>
        cases.alts.toList.findSome? fun alternative => firstNode? p alternative.getCode
    | _ => none

/-- `p` holds of a node of `code`, in join bodies and arms too. -/
def anyNode (p : Code .impure → Bool) (code : Code .impure) : Bool := (firstNode? p code).isSome

/-- What the bodies read of the memory: `drops` with a decrement that is not persistent, `tags` with
a `cases` on another type than `Bool`. -/
def needsOf (bodies : List (Code .impure)) : RouteNeeds where
  drops := bodies.any (anyNode fun | .dec _ _ _ false _ _ => true | _ => false)
  closures := false
  tags := bodies.any (anyNode fun | .cases cases => cases.typeName != ``Bool | _ => false)
  scalars := false
  arrays := false

/-- The expression of the switches. -/
def needsExpr (need : RouteNeeds) : Expr :=
  mkAppN (mkConst ``RouteNeeds.mk)
    #[toExpr need.drops, toExpr need.closures, toExpr need.tags, toExpr need.scalars,
      toExpr need.arrays, toExpr need.bytes]

/-- `Eq.refl false`. -/
def falseE : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- The names of the parameters, joins and `let`s of `code`, for the text of a node. -/
partial def namesOf : Code .impure → List (FVarId × Name)
  | .let declaration next => (declaration.fvarId, declaration.binderName) :: namesOf next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next | .uset _ _ _ next
  | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next => namesOf next
  | .jp declaration next =>
      (declaration.fvarId, declaration.binderName) ::
        (declaration.params.toList.map fun parameter => (parameter.fvarId, parameter.binderName)) ++
          namesOf declaration.value ++ namesOf next
  | .cases cases => cases.alts.toList.flatMap fun alternative => namesOf alternative.getCode
  | _ => []

/-- The names of all locals of `declaration` with the body `code`. -/
def localNames (declaration : Decl .impure) (code : Code .impure) : List (FVarId × Name) :=
  (declaration.params.toList.map fun parameter => (parameter.fvarId, parameter.binderName)) ++
    namesOf code

/-- The module of `f` in `evaluation` when the route may take it, as the indices of its definitions
with that of `f` first: every member has a body with no join point outside the arms of its `cases`
(`topJoinFree`, `joinEntries`), each node has a case (`witness`), each `let` is an exclusiveness
test, a box, an unbox or passes `ContractLine.checkValue`, each call is one of a member, of a
function of `lean.h` with a header row, of the contract registry or of the Nat or the `Int`
arithmetic, or the read of a closed term (`readsOf` at the recording `recording`), and the module
passes the checks of the setters and of the deletions (`declsInPlace`); else the reason. The kernel
decides the rest. -/
def candidate (f : Name) (recording : Recording) (evaluation : Evaluation) :
    Except String (List Nat) := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | throw s!"no definition of {f}"
  let members := (Module.members? evaluation index true).getD [index]
  let declarations := members.filterMap fun j => (evaluation.definitions[j]?).map (·.declaration)
  let reads := readsOf recording evaluation members
  let known (name : Name) : Bool :=
    let call : Code .impure := .let ⟨⟨.anonymous⟩, .anonymous, ImpureType.object, .fap name #[]⟩
      RouteWitness.stop
    declarations.any (·.name == name) || (Source.rowOf? name).isSome ||
      (Contract.contractCallee? call).isSome || (Calls.natArithCall? call).isSome ||
      (Calls.intArithCall? call).isSome
  unless joinEntries 16 declarations do
    throw "a member with join points has a void parameter or more than 16 parameters"
  for declaration in declarations do
    let .code code := declaration.value | throw s!"{declaration.name} has no body"
    unless Closing.topJoinFree code do
      throw s!"{declaration.name} has a join point outside the arms of its `cases`"
    let names := localNames declaration code
    discard <| witness (reads.node? fun name => if known name then some 0 else none) declaration.name
      names code
    if let some node := firstNode? (fun
        | .let node _ => !(node.value matches .isShared _ | .box .. | .unbox _) &&
            !ContractLine.checkValue [] [] node.value
        | _ => false) code then
      throw s!"the counted route has no case for a `let` of {declaration.name}: \
        {codeText names node}"
    if joinsOf declaration && anyNode (fun
        | .let node next => selfTail declaration.name node next
        | _ => false) code then
      throw s!"{declaration.name} calls itself in tail position beside join points"
  unless CertiLean.Runtime.declsInPlace declarations do
    throw "a member stores a scalar field of an object, or deletes an object, that the checks of the \
      module do not find exclusive"
  return members

/-- `code` with `RouteWitness.stop` after its first node. -/
def alone : Code .impure → Code .impure
  | .let declaration _ => .let declaration RouteWitness.stop
  | .inc object count check persistent _ => .inc object count check persistent RouteWitness.stop
  | .dec object count check persistent objects _ =>
      .dec object count check persistent objects RouteWitness.stop
  | .oset object index value _ => .oset object index value RouteWitness.stop
  | .setTag object tag _ => .setTag object tag RouteWitness.stop
  | .sset object index offset value type _ =>
      .sset object index offset value type RouteWitness.stop
  | .uset object index value _ => .uset object index value RouteWitness.stop
  | .del object _ => .del object RouteWitness.stop
  | .jp declaration _ =>
      .jp (.mk declaration.fvarId declaration.binderName declaration.params declaration.type
        RouteWitness.stop) RouteWitness.stop
  | .cases (.mk typeName resultType discriminant alternatives) =>
      .cases (.mk typeName resultType discriminant
        (alternatives.map (·.updateCode RouteWitness.stop)))
  | code => code

/-- The nodes of `code` that the check `accepts` of the route rejects each on its own, with
`RouteWitness.stop` after it, under the join declarations in scope: the reason of a rejection. -/
partial def rejectedNodes
    (accepts : RouteWitness → List (FunDecl .impure) → Code .impure → MetaM Bool) :
    RouteWitness → List (FunDecl .impure) → Code .impure → MetaM (List (Code .impure))
  | witness, env, code => do
    let node (single : RouteWitness) : MetaM (List (Code .impure)) := do
      return if ← accepts single env (alone code) then [] else [code]
    match witness, code with
    | .step step next, .let _ rest | .step step next, .inc _ _ _ _ rest
    | .step step next, .dec _ _ _ _ _ rest | .step step next, .oset _ _ _ rest =>
        return (← node (.step step .leaf)) ++ (← rejectedNodes accepts next env rest)
    | .plain next, .let _ rest | .plain next, .inc _ _ _ _ rest
    | .plain next, .dec _ _ _ _ _ rest | .plain next, .setTag _ _ rest
    | .plain next, .sset _ _ _ _ _ rest
    | .plain next, .uset _ _ _ rest | .plain next, .del _ rest =>
        return (← node (.plain .leaf)) ++ (← rejectedNodes accepts next env rest)
    | .join body next, .jp declaration rest =>
        return (← node (.join .leaf .leaf)) ++
          (← rejectedNodes accepts body env declaration.value) ++
          (← rejectedNodes accepts next (declaration :: env) rest)
    | .cases arms, .cases cases =>
        let inside ← (arms.zip cases.alts.toList).mapM fun (arm, alternative) =>
          rejectedNodes accepts arm env alternative.getCode
        return (← node (.cases (arms.map fun _ => .leaf))) ++ inside.flatten
    | _, _ => return if ← accepts witness env code then [] else [code]

/-- The body certificate of the member `member` with the body `code`: `RouteBodyReady` of its
generated callee at every entry world and entry heap, from one evaluation of `RouteWitness.check` by
the kernel, with the reads `reads` of the tables of closed terms of `table`. -/
def addBodyReady (hooks : Module.Hooks) (plan : ContractModule.Plan) (table : ContractModule.Table)
    (reads : Reads) (needE : Expr) (member : Module.Member) (declaration : Decl .impure)
    (code : Code .impure) : TermElabM Unit := do
  let names := localNames declaration code
  let target? (name : Name) := table.targetNames.findIdx? (· == some name)
  let witness ← match witness (reads.node? target?) member.name names code with
    | .ok witness => pure witness
    | .error reason => throwError "{member.name}: {reason}"
  let programM := mkApp (mkConst ``Closing.Input.program) member.input
  let certificateM := mkApp (mkConst ``Closing.Input.programCertificate) member.input
  let declarationM := mkApp (mkConst ``Closing.Input.declaration) member.input
  let targetsM ← mkListLit (mkApp2 (mkConst ``CallTarget) programM table.functionsE)
    (table.targets programM)
  let moduleE := mkApp5 (mkConst ``BodyModule.mk) programM table.functionsE targetsM table.staticsE
    (← mkListLit (mkApp (mkConst ``OnceTarget) programM)
      (← reads.cells.mapM fun read => Once.targetE member.input read))
  let joinsE := mkApp (mkConst ``EndToEnd.joinsOf) declarationM
  let tailsE := mkApp (mkConst ``Bool.not) joinsE
  let declarationType := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
  let excludedE ← mkListLit (mkConst ``Name) []
  let checkedE ← mkListLit declarationType []
  let (type, value) ←
    withLocalDeclD `entry ContractModule.blockAllocation fun entry =>
    withLocalDeclD `entryHeap ContractModule.heapType fun entryHeap => do
      let some nodupE ← plan.arrayNodup? member.input | throwError "no distinct definition names"
      let ghostE := mkApp (mkConst ``MpzGhost.headed)
        (mkApp2 (mkConst ``MpzGhost.withMalloc) entry entryHeap)
      let runtimeE := mkApp2 (mkConst ``contractArrayRuntimeOver)
        (mkApp2 (mkConst ``routeBase) programM ghostE) ghostE
      let profileE := mkAppN (mkConst ``RouteProfile.header)
        #[member.input, RunCheck.trueRefl, plan.globalsE, ghostE, nodupE]
      let idsE := (← inferType profileE).getAppArgs[2]!
      let calleeE := mkAppN (mkConst ``Closing.Input.RouteCalleeReady.callee)
        #[member.input, member.ready, programM, runtimeE, ← Module.sameInputE member.input programM]
      let codeE ← mkAppM ``GeneratedCallee.code #[calleeE]
      let switch (field : Name) := mkApp (mkConst field) needE
      let dropsE := switch ``RouteNeeds.drops
      let tagsE := switch ``RouteNeeds.tags
      let funDeclType := mkApp (mkConst ``FunDecl) (mkConst ``Purity.impure)
      let checkOf (witnessE envE codeE : Expr) : MetaM Expr := mkAppM ``RouteWitness.check
        #[profileE, moduleE, plan.declarationsE, calleeE, tailsE, joinsE, dropsE, tagsE, excludedE,
          checkedE, witnessE, envE, codeE]
      let check ← checkOf (← witnessExpr witness) (← mkListLit funDeclType []) codeE
      unless ← Body.kernelTrue check do
        let quoted (code : Code .impure) : MetaM Expr := do
          match Quote.quoteCode code with
          | .ok codeE => return codeE
          | .error reason => throwError "cannot quote a node: {reason}"
        let accepts (single : RouteWitness) (env : List (FunDecl .impure)) (code : Code .impure) :
            MetaM Bool := do
          let envE ← mkListLit funDeclType
            (← env.mapM fun declaration => return (← quoted (.jp declaration code)).getAppArgs[1]!)
          Body.kernelTrue (← checkOf (← witnessExpr single) envE (← quoted code))
        let nodes ← rejectedNodes accepts witness [] code
        throwError "the check of the counted route rejects in the body of {member.name}: \
          {"; ".intercalate (nodes.map (codeText names))}"
      let type ← mkAppM ``RouteBodyReady
        #[certificateM, programM, runtimeE, idsE, plan.declarationsE, plan.primitivesE,
          table.functionsE, calleeE, table.staticsE, table.cellsE, tailsE, joinsE, dropsE, tagsE,
          excludedE, checkedE, mkConst ``JoinEnv.empty, codeE]
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId! ``RouteWitness.check_sound
        #[← mkExpectedTypeHint RunCheck.trueRefl (← mkEq check (mkConst ``Bool.true))]
      return (← mkForallFVars #[entry, entryHeap] type,
        ← mkLambdaFVars #[entry, entryHeap] (← instantiateMVars goal))
  discard <| hooks.addTheorem member.bodyReady type value
    s!"The body of `{member.name}` passes the check of the counted route at every entry world and \
      entry heap (`RouteWitness.check`, evaluated by the kernel): each node is one that the route \
      simulates (`RouteBodyReady`)."

/-- The premise `callees` of `CalleeEntryReady.routeTablesModuleCallRefinesOver_linked` at the member
at the position `index` of `inputs`, from its body certificate at the entry world `entry` and the
entry heap `entryHeap` (`RouteCalleeReady.tablesCallee`), with the checks of the tables of `table` by
the kernel. -/
def tablesCallee (plan : ContractModule.Plan) (table : ContractModule.Table) (inputs : List Expr)
    (index : Nat) (member : Module.Member) (entry entryHeap : Expr) : MetaM Expr := do
  let ready := mkApp2 (mkConst member.bodyReady) entry entryHeap
  -- From the program on: the runtime, the identifiers, the module, the primitives, the function map,
  -- the callee, the tables, the switches and the lists of names.
  let arguments := (← inferType ready).getAppArgs
  let arguments := arguments.extract (arguments.size - 17) (arguments.size - 2)
  let check (name : Name) (tableE : Expr) : MetaM Expr :=
    WarmModule.boolCheck (mkApp2 (mkConst name) member.input tableE)
  return mkAppN (mkConst ``Closing.Input.RouteCalleeReady.tablesCallee)
    (#[member.input, member.ready, plan.membersE, ← WarmModule.memE plan.inputType inputs index] ++
      arguments.extract 0 2 ++ #[← Module.sameInputE member.input arguments[0]!] ++
      arguments.extract 2 6 ++ arguments.extract 7 15 ++
      #[Module.lookupOf member, ← check ``Closing.Input.staticTableCheck table.staticsE,
        ← check ``Closing.Input.onceCellsCheck table.cellsE, ready])

/-- The certificates of the module of `context` with the input `inputE` of its first definition, by
the recording `recording`: the readiness and the body certificate of every member,
`f.certified.refines` with the claim `HeaderRouteModuleCallRefines`, and `f.certified.refines_reached`,
the claim from every reached memory with no premise on the arguments; when every parameter is an
object also `f.certified.refines_trees`, which builds the caller memory and the arguments from
argument trees (`EndToEnd.CountedTreeRuns`). A module that reads closed terms has the claim
`HeaderRouteTablesModuleCallRefines` at every value of its once cells of their types, its reached
form at the memories where the statics are placed and the cells filled, and
`f.certified.refines_initial_cells` at a memory where they are, with the values of the initializers,
when `ContractCells.addCounted` takes them. It throws at the first node that the route does not
take. -/
def certify (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (inputE : Expr) : TermElabM Unit := do
  let { f, evaluation, .. } := context
  let ns := certileanNamespace (← getEnv) f
  let inputType := mkConst ``Closing.Input
  let programE := mkConst (ns ++ `program)
  let some index := context.members.head? | throwError "no definition of {f}"
  let definitions := context.members.filterMap (evaluation.definitions[·]?)
  let declarations := definitions.map (·.declaration)
  let bodies := declarations.filterMap fun declaration => match declaration.value with
    | .code code => some code
    | .extern _ => none
  unless bodies.length == context.members.length do throwError "a member of the module has no body"
  -- The members with the entry facts of their generated callees.
  let mut members : Array Module.Member := #[]
  for j in context.members do
    let (name, memberNs, input) ← if j == index then pure (f, ns, inputE)
      else Module.addMemberInput hooks context true j
    let ready := memberNs ++ `ready
    discard <| hooks.addTheorem ready (mkApp (mkConst ``Closing.Input.RouteCalleeReady) input)
      (mkAppN (mkConst ``Closing.Input.of_routeCalleeCheck_of_evaluation_eq)
        #[input, context.evaluationBits, context.evaluationBitsEq, RunCheck.trueRefl])
      s!"The body of `{name}` passes the entry checks of a generated callee whose join points are \
        inside `cases` arms (`Closing.Input.routeCalleeCheck`)."
    members := members.push
      { name, input, ready := mkConst ready, bodyReady := memberNs ++ `body_ready }
  let first := members[0]!
  let inputs := members.toList.map (·.input)
  let membersE ← mkListLit inputType inputs
  let declarationOf := mkConst ``Closing.Input.declaration
  let declarationsE ← mkAppM ``List.map #[declarationOf, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let nodupOf (input : Expr) : MetaM Expr :=
    mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) input]
  let namesNodupE ← nodupOf inputE
  -- The functions of `lean.h` with a header row, and the kinds of the Nat and the `Int` arithmetic
  -- that a body calls, in join bodies too.
  let headers ← Calls.lineHeaders evaluation index inputE
  let (linksE, linkedE) ← Calls.headerLinks headers
  let linkedE := Calls.externLinked headers linksE linkedE
  let natArithNodes ← (EmitC.NatArithClight.Kind.all.filter fun kind =>
      bodies.any (anyNode fun node => (Calls.natArithCall? node).any (·.1 == kind))).filterMapM
    fun kind => Calls.natArithNode? evaluation inputE namesNodupE true kind
  let (natSelectedE, natSlicedE) ← Calls.natArithSelection inputE natArithNodes
  let intArithNodes ← (EmitC.IntArithClight.Kind.all.filter fun kind =>
      bodies.any (anyNode fun node => (Calls.intArithCall? node).any (·.1 == kind))).filterMapM
    fun kind => Calls.intArithNode? evaluation inputE namesNodupE true kind
  let (arithSelectedE, arithSlicedE) ← Calls.intArithSelection inputE intArithNodes (core := true)
  let reads := readsOf recording evaluation context.members
  let tables := !reads.isEmpty
  let request : ContractModule.Request :=
    { memberRoots := [], hooks, context, header := true, headers, linksE, linkedE,
      arrayExternals? := none, recorded := #[], ns? := none, released := false, beside := true }
  let plan : ContractModule.Plan := { (default : ContractModule.Plan) with
    declarations, declarationsE, bodies, ns, inputType, inputE, programE, first, members, membersE,
    globalsE, primitivesE, namesNodupE, arrayNodup? := fun input => some <$> nodupOf input
    array := true, counted := true, drops := true, natArith := true, natArithNodes, natSelectedE,
    natSlicedE, intArith := true, intArithNodes, arithSelectedE, arithSlicedE,
    statics := reads.statics, reads := reads.cells, tables }
  let table ← ContractModule.table request plan
  let need := needsOf bodies
  let needE := needsExpr need
  for (member, declaration, code) in members.toList.zip (declarations.zip bodies) do
    addBodyReady hooks plan table reads needE member declaration code
  -- The arguments of the claim theorem.
  let claimTheorem := if tables then
      ``Closing.Input.CalleeEntryReady.routeTablesModuleCallRefinesOver_linked
    else ``Closing.Input.CalleeEntryReady.routeModuleCallRefinesOver_linked
  let claimType ← inferType (mkConst claimTheorem)
  let entryOf (member : Module.Member) : Expr :=
    mkProj ``Closing.Input.JoinLineCalleeReady 0
      (mkApp2 (mkConst ``Closing.Input.RouteCalleeReady.toJoinLineCalleeReady) member.input
        member.ready)
  let idsE := (← ContractModule.headerRuntime programE)[1]!
  let atProgram (name : Name) : Expr := mkApp (mkConst name) programE
  let baseE := atProgram ``routeBase
  let excludedE ← mkListLit (mkConst ``Name) []
  let checkedE ← mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) []
  let mut arguments := #[inputE, entryOf first, membersE, linksE, linkedE, baseE,
    atProgram ``routeBase_isScalar, atProgram ``routeBase_intArith, idsE, table.selectionE,
    table.slicedE, Calls.natToIntIdsE, natSelectedE, natSlicedE, arithSelectedE, arithSlicedE, needE,
    falseE]
  for _ in [0:2] do
    arguments := arguments.push (← mkDecideProof (← ContractModule.binderAt claimType arguments))
  let recorded ← Module.memPredicate (← ContractModule.binderAt claimType arguments)
  arguments := arguments.push (← Module.forallMem inputType recorded
    (inputs.map fun input => (input, mkApp (mkConst ``Closing.Input.declaration_mem) input)))
  arguments := arguments ++ #[RunCheck.trueRefl, RunCheck.trueRefl]
  if tables then
    arguments := arguments ++ #[table.staticsE, table.cellsE]
    arguments := arguments.push (← mkDecideProof (← ContractModule.binderAt claimType arguments))
  arguments := arguments ++ #[excludedE, checkedE]
  let calleesType ← ContractModule.binderAt claimType arguments
  let callees ←
    withLocalDeclD `entry ContractModule.blockAllocation fun entry =>
    withLocalDeclD `entryHeap ContractModule.heapType fun entryHeap => do
      let p ← Module.memPredicate (← Meta.instantiateForall calleesType #[entry, entryHeap])
      let pMember ← withLocalDeclD `member inputType fun member =>
        mkLambdaFVars #[member] (mkApp p (mkApp declarationOf member)).headBeta
      let proofs ← members.toList.mapIdxM fun position member => do
        let proof ← if tables then tablesCallee plan table inputs position member entry entryHeap
          else
            Module.existsCallee (mkApp pMember member.input).headBeta (Module.lookupOf member)
              (mkApp2 (mkConst member.bodyReady) entry entryHeap)
        return (member.input, proof)
      let mapped ← mkAppOptM ``List.forall_mem_map
        #[none, none, some declarationOf, some membersE, some p]
      mkLambdaFVars #[entry, entryHeap]
        (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType pMember proofs])
  let declarationE := mkApp declarationOf inputE
  let tail ← mkListLit (← inferType declarationE)
    (inputs.tail.map fun input => mkApp declarationOf input)
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) (← inferType declarationE) declarationE tail
  let value := mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) inputE (entryOf first)
  let memberArguments := #[declarationE, mem, mkApp (mkConst ``Closing.Input.code) inputE, value,
    mkApp (mkConst ``Closing.Input.function) inputE, Module.lookupOf first]
  arguments := arguments.push callees
  let refines := ns ++ `refines
  let claimArguments := #[declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration),
    mkConst (ns ++ `code)]
  let summary := s!"The Clight function `{ns ++ `function}` refines the impure LCNF body \
    `{ns ++ `code}` of `{f}` with the calls of its module closed, under the counts, the tie of the \
    counted route and the contracts of the registry comparisons and of the Nat and the `Int` \
    arithmetic of `lean.h`"
  let reachedSummary := s!"The claim `{refines}` holds from every memory reached from the initial \
    memory of the program by emitted closure placements and constructor objects"
  if tables then
    -- For every map `values` of the closed terms to source values and every proof `typed` of their
    -- types.
    let atValues (body : Expr → Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
      withLocalDeclD `value (← ContractModule.binderAt claimType arguments) fun values => do
      withLocalDeclD `typed (← ContractModule.binderAt claimType (arguments.push values)) fun typed => do
        let (type, proof) ← body values typed
        return (← mkForallFVars #[values, typed] type, ← mkLambdaFVars #[values, typed] proof)
    let (type, proof) ← atValues fun values typed =>
      return (mkAppN (mkConst ``HeaderRouteTablesModuleCallRefines)
          (#[needE, programE, membersE, table.staticsE, table.cellsE, values] ++ claimArguments),
        mkAppN (mkConst claimTheorem) (arguments ++ #[values, typed] ++ memberArguments))
    discard <| hooks.addTheorem refines type proof
      s!"{summary}, over the values `value` of its closed terms, from the callers whose memory has \
        the ground statics placed and the once cells filled with these values \
        (`EndToEnd.HeaderRouteTablesModuleCallRefines`)."
    let (type, proof) ← atValues fun values typed => do
      let proof ← mkAppOptM ``CountedStaticReachedRuns.of_route
        (#[needE, baseE, programE, idsE, membersE, table.staticsE, table.cellsE, values] ++
          claimArguments ++ #[falseE, mkApp2 (mkConst refines) values typed] |>.map some)
      return (← instantiateMVars (← inferType proof), proof)
    discard <| hooks.addTheorem (refines.appendAfter "_reached") type proof
      s!"{reachedSummary} where the once cells are filled with the values `value` \
        (`EndToEnd.CountedStaticReachedRuns`), with no premise on the arguments: the counts, the \
        statics and every part of the tie hold there (`EndToEnd.ClosureStaticReached.routeTie`)."
    -- The strings of the statics whose pointer globals hold one, as the checks of the kernel read them.
    let items := (evaluation.fileUnit Config.lp64InlineClosure).items
    let strings := reads.statics.toList.filterMap fun (name, cName) =>
      match EmitC.ToClight.pointerGroundValue? items 1 cName with
      | some (.string data) => some (name, data)
      | _ => none
    discard <| ContractCells.addCounted hooks context reads.cells reads.statics strings inputE
  else
    let type := mkAppN (mkConst ``HeaderRouteModuleCallRefines) (#[needE, programE] ++ claimArguments)
    discard <| hooks.addTheorem refines type
      (mkAppN (mkConst claimTheorem) (arguments ++ memberArguments))
      s!"{summary} (`EndToEnd.HeaderRouteModuleCallRefines`)."
    let reached ← mkAppOptM ``CountedReachedRuns.of_route
      (#[needE, baseE, programE, idsE] ++ claimArguments ++ #[falseE, mkConst refines]
        |>.map some)
    discard <| hooks.addTheorem (refines.appendAfter "_reached")
      (← instantiateMVars (← inferType reached)) reached
      s!"{reachedSummary} (`EndToEnd.CountedReachedRuns`), with no premise on the arguments: the \
        counts and every part of the tie hold there (`EndToEnd.ClosureEntryReached.routeTie`)."
    -- When every parameter is an object, also the claim that builds the caller memory itself.
    discard <| Counted.addTrees hooks (refines.appendAfter "_reached")
      (mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE) ``CountedReachedRuns.treeRuns

/-- Whether the route may take `f` at its recording (`candidate`), at the inline-closure header. -/
def takes (f : Name) (recording : Recording) : Bool :=
  match evaluate Config.lp64InlineClosure recording with
  | .ok evaluation => (candidate f recording evaluation).toBool
  | .error _ => false

/-- The verdict of the counted route on `f` at its recording `recording`: its certificates at the
inline-closure header (`certify`), over the module of the definitions that it reaches. -/
def build (f : Name) (recording : Recording) : DecisionM Certified := do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "the counted route: the evaluation at the inline-closure \
        header fails"
  let members ← match candidate f recording evaluation with
    | .ok members => pure members
    | .error reason => reject "S (selection)" s!"the counted route: {reason}"
  let nodes := ((members.head?.bind (evaluation.definitions[·]?)).map fun definition =>
    match definition.declaration.value with
    | .code code => code.size
    | .extern _ => 0).getD 0
  let ns := certileanNamespace (← getEnv) f
  let (axioms, kernelHeartbeats, costs) ←
    Forward.checkMembers f ns "G (counted route)" evaluation members fun hooks _ context input =>
      certify hooks context recording input
  -- With closed terms, the claim at a memory where they are placed and filled, when it is stated.
  let cells := ns ++ `refines_initial_cells
  return {
    fragment := "contract", returns? := none,
    refines := if (← getEnv).contains cells then cells else ns ++ `refines,
    totalReason? := some s!"the counted route states no total; {ns ++ `refines} holds under the \
      counts, the contracts of the registry comparisons and of the Nat and the `Int` arithmetic and \
      the tie of the route (`EndToEnd.HeaderRouteModuleCallRefines`, with closed terms \
      `EndToEnd.HeaderRouteTablesModuleCallRefines`)",
    axioms, kernelHeartbeats, nodes, costs }

end CertiLean.Tactic.Certify.CountedRoute
