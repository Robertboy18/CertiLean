/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.OwnedCalls
public import CertiLean.EndToEnd.Concrete.Closure.OwnedPapCases
public import CertiLean.Tactic.Certify.Apply.Cases
public import CertiLean.Tactic.Certify.Apply.Releases
public import CertiLean.Tactic.Certify.Contract.Prefix
public import CertiLean.Tactic.Certify.Counted.InitialClaim
public import CertiLean.Tactic.Certify.Counted.Pointed
public import CertiLean.Tactic.Certify.Counted.Scans
public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.MemberReady
public import CertiLean.Tactic.Certify.PapHead
public import CertiLean.Tactic.Certify.Paths.Head
public import CertiLean.Tactic.Certify.SpinesClaim

/-!
# The data and the module route of the counted route of `certilean`

The data of the counted route (`Counted.Context`) and its theorems (`Counted.Outcome`), with the
premise of its claim (`Counted.premise`), the members of a module (`Counted.addMembers`), the
inline-closure theorem (`Counted.addInlineClosure`) and the module route (`Counted.certifyModule`);
the route itself is `Counted.certify?` (`Tactic/Certify/Counted.lean`).

On the module route (`module?`, `certifyModule`), for a body of the line route that calls other
definitions of the C file, whose members have a nonpersistent increment or a partial application,
no nonpersistent decrement and calls the search covers (`takesCalls`), the call targets are one per
member of the module (`Module.memberTargets`) and the header rows after them, the function map is
`Closing.moduleFunctions` of the members (`Closing.moduleLinkedFunctions` with the links), and the
route adds the inputs and readiness of the other members, of the line route or else of the validator
route (a member that partially applies a function, `addMembers`), the `CalleeBodyReadyAt … true`
theorem of the body of every member, and `f.certified.refines`: `EndToEnd.ModuleEntryCountedRefines`
at headroom 0, the refinement of the body with the calls of the module closed, from
`Closing.moduleEntryCountedRefines` or `Closing.moduleEntryCountedRefines_linked` (the calls of the
members are counted runs at headroom 0 by the knot of `ReadySignaturesAt.countedCallsRefine`), with
the same premise. When the members partially apply definitions of the C file that are not members
(`Module.memberPapTargets`) or functions of other modules that the C file declares
(`tablePapTargets`), the partial applications are at the arities of the members and of these
(as `papTargetsE?` for one declaration), and `f.certified.refines` is
`EndToEnd.ModuleEntryCountedRefinesWith` at these arities, from
`Closing.moduleEntryCountedRefinesWith_linked` (with no links when the bodies call no header row).

At the inline-closure header (`Context.header`), for a module whose bodies project or unbox objects
(`Module.projects`), whose facts `BodyProfile.dispatcher` lacks, the module of a body of the line
route that calls no other definition of the C file is the declaration alone (`Module.members?` at
`alone`), as for `ForInStep.value` (`let x := oproj[0] s; inc x; ret x`); the inputs of `f` and of
the members are evaluated with that header, the bodies are certified under the profile
`BodyProfile.header` over the generated callees `Closing.Input.LineCalleeReady.callee` at
`Closing.Input.headerProgram` and `Closing.Input.headerRuntime`, the function map is
`Closing.moduleLinkedFunctions` (with no links when the bodies call no header row), and
`f.certified.refines` is `EndToEnd.ModuleEntryCountedRefinesAt` at the header program, runtime and
projection identifiers (`Closing.moduleEntryCountedRefinesAt_linked`).
-/

public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The proof of the equation `equation` by `Eq.refl` of its right side, which the kernel checks. -/
def reflProof (equation : Expr) : MetaM Expr := do
  let some (sort, _, right) := equation.eq?
    | throwError "counted: unexpected equation {equation}"
  mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right) equation

/-- The functions of the function table of `evaluation` (`Resolve.FunctionTable.lookup`) that are
not its definitions and that the body of the definition `index` partially applies
(`Module.codePartialApplications`), in order, without repetitions: the functions of other modules
that the C file declares, such as the boxed wrapper `Nat.add._boxed` of `Nat.add`. -/
def tablePapTargets (evaluation : Evaluation) (index : Nat) : List Name :=
  let names := evaluation.definitions.map (·.declaration.name)
  match evaluation.definitions[index]? with
  | some definition => match definition.declaration.value with
    | .code code =>
        ((Module.codePartialApplications code).filterMap fun declaration =>
          match declaration.value with
          | .pap name _ =>
              if names.contains name then none
              else (evaluation.functions.lookup name).map fun _ => name
          | _ => none).eraseDups
    | .extern _ => []
  | none => []

/-- The declarations of the definitions at the positions `positions` (`Evaluation.declarationsAt`),
then of the entries of the function table named by `names` (`Evaluation.tableDeclarations`), of the
evaluation `evaluationE`, a `List (Decl .impure)`; `none` when both lists are empty. -/
def targetDeclarationsE? (evaluationE : Expr) (positions : List Nat) (names : List Name) :
    Option Expr :=
  let definitionsE? := match positions with
    | [] => none
    | positions =>
        some (mkApp2 (mkConst ``Evaluation.declarationsAt) evaluationE (toExpr positions))
  let tableE? := match names with
    | [] => none
    | names => some (mkApp2 (mkConst ``Evaluation.tableDeclarations) evaluationE (toExpr names))
  match definitionsE?, tableE? with
  | some definitionsE, some tableE =>
      some (mkApp3 (mkConst ``List.append [Level.zero])
        (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) definitionsE tableE)
  | some targetsE, none | none, some targetsE => some targetsE
  | none, none => none

/-- The declarations of the functions of the C file other than the definition `index` of
`evaluation` that its body partially applies, over the constant `evaluationE` of `evaluation`
(`Context.papTargetsE?`): `targetDeclarationsE?` of the other definitions (`Module.papTargets`)
and of the functions of other modules (`tablePapTargets`); `none` when the body partially
applies none. -/
def papTargetsE? (evaluation : Evaluation) (evaluationE : Expr) (index : Nat) : Option Expr :=
  targetDeclarationsE? evaluationE (Module.papTargets evaluation index)
    (tablePapTargets evaluation index)

/-- The declarations of the functions that the definitions `members` of `evaluation` partially apply
and that are not among them, over the constant `evaluationE` of `evaluation`:
`targetDeclarationsE?` of the other definitions (`Module.memberPapTargets`) and of the functions of
other modules (`tablePapTargets`); `none` when there are none. -/
def memberTargetsE? (evaluation : Evaluation) (evaluationE : Expr) (members : List Nat) :
    Option Expr :=
  targetDeclarationsE? evaluationE (Module.memberPapTargets evaluation members)
    (members.flatMap (tablePapTargets evaluation)).eraseDups

/-- The arities of the partial applications of a module (`GlobalInfo.ofDecls`): those of its
declarations `declarationsE` and of the declarations `targetsE?` of the other functions that it
partially applies, if there are any. -/
def aritiesE (declarationsE : Expr) (targetsE? : Option Expr) : MetaM Expr := do
  let declarationsE ← match targetsE? with
    | none => pure declarationsE
    | some targetsE => mkAppM ``List.append #[declarationsE, targetsE]
  return mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE

/-- The premise of the claim of the counted route (`Heap.CountsReady 0` of the source state and
the memory at the entry), as the report states it. -/
def premise : String :=
  "CountsReady 0 at the entry: for every object of the source heap, of any kind, the m_rc word at \
    byte 0 of its block encodes its count, a stuck count (RefCount.stuck) by a word of the drop \
    band, and the word is a writable int32 location; no room for increments is asked. The steps are \
    those of the calling thread, and docs/TRUST.md (Other threads) says why other threads can change \
    a shared count between them"

/-- The data of the route for `f`. The constants `input`, `ready`, `program`, `function`,
`declaration` and `code` under `f.certified` exist, and `ready` is the `LineCalleeReady` of `input`
when `line` holds and its `CalleeReady` otherwise. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- Whether the body is on the line route. -/
  line : Bool
  /-- `f.certified.input`. -/
  inputE : Expr
  /-- `f.certified.program`. -/
  programE : Expr
  /-- `f.certified.function`. -/
  functionE : Expr
  /-- `f.certified.declaration`. -/
  paramsE : Expr
  /-- `f.certified.code`. -/
  codeE : Expr
  /-- `f.certified.ready`. -/
  readyName : Name
  /-- `f.certified.body_ready`. -/
  bodyReadyName : Name
  /-- `f.certified.refines`. -/
  refinesName : Name
  /-- The names of the header-table call targets (`Calls.lineHeaders`). -/
  headerNames : Array (Option Name) := #[]
  /-- Their `CallTarget`s over a program, a function map and the distinct definition names of the
  program. -/
  headerTargets : Expr → Expr → Expr → List Expr := fun _ _ _ => []
  /-- With header targets, the links `f.certified.links` of `Closing.Input.linkedFunctions`, a
  `List (Name × Clight.Function)`, and the proof of `∀ link ∈ links, Header.ExternLink link.1
  link.2`. -/
  links? : Option (Expr × Expr) := none
  /-- On the module route, for a body of the line route whose calls of other definitions of the C
  file the route may take (`takesCalls`), the data of `Module.certify`: the route then certifies
  the bodies of all members of the module at `counted = true` (`certifyModule`). -/
  module? : Option Module.Context := none
  /-- On the module route, whether `f.certified.input` and the inputs of the members are evaluated
  with the inline-closure header (`Config.lp64InlineClosure`): `certifyModule` then certifies the
  bodies under the profile `BodyProfile.header`, which has the facts of the projections and
  unboxings (`Module.projects`) that `BodyProfile.dispatcher` lacks, and states the claim at
  `Closing.Input.headerProgram` and `Closing.Input.headerRuntime`. -/
  header : Bool := false
  /-- The declarations of the other functions of the C file that the body partially applies, a
  `List (Decl .impure)` (`papTargetsE?`: `Evaluation.declarationsAt` at `Module.papTargets` for the
  other definitions, `Evaluation.tableDeclarations` at `tablePapTargets` for the functions of other
  modules that the C file declares), or `none` when it applies none: the route states its claims
  with the partial applications at the arities of the declaration and of these. -/
  papTargetsE? : Option Expr := none
  /-- Whether the body is on the line route after partial applications: `f.certified.ready` is its
  `Closing.Input.PapLineCalleeReady`, and only the closure route (`certifyClosure`) takes it. -/
  papLine : Bool := false
  /-- Whether the decision is at the pass `Verdict.Last.applied`, after every other decision
  rejected the body: only then `certify?` runs `certifyApplied` and the closure route takes calls
  after partial applications and callees that partially apply. -/
  applies : Bool := false
  /-- The functions that the bodies of the module partially apply (`builtClosures`): the closures
  that the module builds. -/
  built : List Name := []
  /-- At the pass `Verdict.Last.applied`, the module with the functions of the C file that it
  partially applies as members (`builtMembers`), when it partially applies one of its members
  (`buildsMember`), also one that it calls too. -/
  closed? : Option Module.Context := none
  /-- Whether every parameter has a scalar type (`EndToEnd.scalarParameters`; `addClaims`). -/
  scalar : Bool := false
  /-- On the line route at the inline-closure header, the comparison nodes of the lowered file
  that the given callees name, with the contract selection of those comparisons over
  `Closing.Input.program` at the given distinct definition names and its slices: the closure
  route then takes a body whose owned head has comparisons of the contract functions
  (`headerEntryClosureContractsRefines`). -/
  comparisons? : Option (List Name → Expr → MetaM (List Calls.ContractNode × Expr × Expr)) :=
    none

/-- The theorems of the route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- The number of nonpersistent increments of the body. -/
  increments : Nat
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)
  /-- The premises of the claim, as the report states them. -/
  premise : String := Counted.premise

/--
The inputs and readiness theorems of the members of the module of `f` other than `f`, as
`Module.addMembers`, each with the route of its readiness: a member that is not of the line route
(`Closing.lineValueCheck` rejects a partial application) gets the readiness of the validator
route, `f.certified.callee.g.ready : Closing.Input.CalleeReady`, whose bodies may partially apply
functions (`ProjectedLineReady`), from the kernel's reduction of `Closing.Input.calleeCheck` to
`true` (`Closing.Input.of_calleeCheck_of_evaluation_eq`), and at `papLine` else that of the line
route after partial applications (`Closing.Input.PapLineCalleeReady`, `Module.addMemberReady`).
It throws when a member is of none of these routes.
-/
def addMembers (hooks : Module.Hooks) (module : Module.Context) (inline : Bool)
    (papLine : Bool := false) : TermElabM (Array (Module.Member × Name) × Array (Name × Nat)) := do
  let mut costs : Array (Name × Nat) := #[]
  let mut members : Array (Module.Member × Name) := #[]
  Module.checkMemberBodies module papLine
  for j in module.members.tail do
    let (member, route, heartbeats) ← Module.addMemberReady hooks module inline papLine j
    costs := costs.push (member.ready.constName, heartbeats)
    members := members.push (member, route)
  return (members, costs)

/-- The generated callee of the member `member` of the module of `f` over the program `programE` and
the runtime interface `runtimeE` at the route `route` of its readiness (`Module.addMemberReady`):
`Module.generatedCalleeE` on the line route; else `Closing.Input.CalleeReady.callee` or
`Closing.Input.PapLineCalleeReady.callee` at the instance `SameInput programE` of the program of
its input, whose equation of the inputs is `Eq.refl`, checked by the kernel. -/
def memberCalleeE (route : Name) (member : Module.Member) (programE runtimeE : Expr) :
    MetaM Expr := do
  if route == ``Closing.Input.LineCalleeReady then
    return ← Module.generatedCalleeE true member.input member.ready programE runtimeE
  let sameE := mkApp3 (mkConst ``Closing.Input.SameInput.mk) programE
    (mkApp (mkConst ``Closing.Input.program) member.input)
    (← mkEqRefl (mkApp (mkConst ``Concrete.CheckedProgram.input) programE))
  return mkAppN (mkConst (if route == ``Closing.Input.PapLineCalleeReady then
      ``Closing.Input.PapLineCalleeReady.callee else ``Closing.Input.CalleeReady.callee))
    #[member.input, member.ready, programE, runtimeE, sameE]

/-- The theorem `f.certified.inline_closure` that the input of `f` is evaluated with the
inline-closure header (`Closing.Input.inlineClosure … = true`, by `rfl`), and its cost; it throws
when `f` is neither of the line route nor of the line route after partial applications. -/
def addInlineClosure (hooks : Module.Hooks) (context : Context) : TermElabM (Name × Nat) := do
  -- Several public wrappers can share the same recursive declaration.
  let ns := context.refinesName.modifyBase Name.getPrefix
  unless context.line || context.papLine do
    throwError "counted: {context.f} is not of the line route"
  let inlineName := ns ++ `inline_closure
  let heartbeats ← hooks.addTheorem inlineName
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) context.inputE) (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure \
      header (`Config.lp64InlineClosure`)."
  return (inlineName, heartbeats)

/--
The counted route on the module route for `f` (see the module documentation), with `increments`
nonpersistent increments in the bodies of the members: it adds the inputs and readiness theorems
of the members other than `f` (`addMembers`, of the line or the validator route), the
`CalleeBodyReadyAt … true` theorem of the body of every member over the generated callee
`Closing.Input.CalleeEntryReady.callee` of its readiness, in the module of the members with the
function map `Closing.moduleFunctions` (or `Closing.moduleLinkedFunctions` with the links), one call
target per member and the header targets after them, by one kernel evaluation of
`BodyModule.validateAt` at `counted = true` each (`BodyModule.validateAt_sound`), and
`f.certified.refines`, `EndToEnd.ModuleEntryCountedRefines` at headroom 0
(`Closing.moduleEntryCountedRefines` or `Closing.moduleEntryCountedRefines_linked`); when the
members partially apply functions of the C file that are not members (`Module.memberPapTargets`,
`tablePapTargets`), the bodies are certified under the partial applications at the arities of the
members and of these, and `f.certified.refines` is `EndToEnd.ModuleEntryCountedRefinesWith` at
these arities (`Closing.moduleEntryCountedRefinesWith_linked`). It throws when a member is of
neither route or, at the inline-closure header, not of the line route, when the search leaves a
hole in the body of a member or when the kernel rejects a check. At the inline-closure header
(`context.header`), it adds `f.certified.inline_closure` and states the claims at the header program,
runtime and projection identifiers under the profile `BodyProfile.header`
(`Closing.moduleEntryCountedRefinesAt_linked`).
-/
def certifyModule (hooks : Module.Hooks) (context : Context) (module : Module.Context)
    (increments : Nat) : TermElabM Outcome := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let (callees, calleeCosts) ← addMembers hooks module context.header
  let mut theorems : Array (Name × Nat) := calleeCosts
  -- At the inline-closure header (`context.header`), its proof `f.certified.inline_closure`.
  let inline? ← if context.header then pure (some (← addInlineClosure hooks context))
    else pure none
  if let some inline := inline? then theorems := theorems.push inline
  let inline? := inline?.map fun (inlineName, _) => mkConst inlineName
  let members : Array Module.Member :=
    #[{ name := context.f, input := context.inputE, ready := mkConst context.readyName,
        bodyReady := context.bodyReadyName }] ++ callees.map (·.1)
  -- Whether each member is of the line route: `f` when `context.line` holds.
  let lines : Array Bool := #[context.line] ++
    callees.map (·.2 == ``Closing.Input.LineCalleeReady)
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  -- The functions that the members partially apply and that are not members: with some, the arities
  -- are those of the members and of these, and the claim is `ModuleEntryCountedRefinesWith`
  -- (`Closing.moduleEntryCountedRefinesWith_linked`).
  let targetsE? := memberTargetsE? module.evaluation module.evaluationE module.members
  let globalsE ← aritiesE declarationsE targetsE?
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  -- At the header or with pap targets, the links are those of `module.links?` or none, at the
  -- statement of `Closing.moduleEntryCountedRefinesAt_linked` or
  -- `Closing.moduleEntryCountedRefinesWith_linked`.
  let linkPair? ← match module.links? with
    | some links => pure (some links)
    | none =>
      if inline?.isNone && targetsE?.isNone then pure none else do
        let nilE ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Function]) []
        pure (some (nilE, mkApp2 (mkConst ``Header.externLinks_of_headerLinks) nilE
          (mkConst ``Header.headerLinks_nil)))
  let functionsE := match linkPair? with
    | some (linksE, _) => mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE linksE
    | none => mkApp (mkConst ``Closing.moduleFunctions) membersE
  let functionsText := if linkPair?.isSome then "Closing.moduleLinkedFunctions"
    else "Closing.moduleFunctions"
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) context.inputE
  -- The program, runtime, projection identifiers and profile of the bodies: at the header, those
  -- of `BodyProfile.header` of the certificate of `f`; else those of `EndToEnd.dispatcher` of the
  -- program of each member (that of `f` up to unfolding).
  let headerProfile? ← match inline? with
    | some inlineE => do
      let profileE ← mkAppM ``BodyProfile.header
        #[certificateE, ← mkListLit (mkConst ``String) [], ← mkAppM ``inlineHeader_eq #[inlineE],
          globalsE]
      let arguments := (← inferType profileE).getAppArgs
      unless arguments.size == 5 do throwError "counted: unexpected type of BodyProfile.header"
      pure (some (mkApp2 (mkConst ``Closing.Input.headerProgram) context.inputE inlineE,
        mkApp2 (mkConst ``Closing.Input.headerRuntime) context.inputE inlineE, arguments[2]!,
        profileE))
    | none => pure none
  let profileText := if inline?.isSome then "BodyProfile.header" else "BodyProfile.dispatcher"
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  -- The call table over a program: one target per member, then the header targets.
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ module.headerTargets program functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ module.headerNames
  let mut calleeProofs : List (Expr × Expr) := []
  -- At the header: the input, generated callee, lookup and body theorem of each member.
  let mut headerCallees : Array (Expr × Expr × Expr × Expr) := #[]
  for position in [0:members.size] do
    let member := members[position]!
    -- The member's program, runtime and certificate: those of `f` up to unfolding.
    let (programE, runtimeE, idsE, profileE) ← match headerProfile? with
      | some header => pure header
      | none => do
        let programE := mkApp (mkConst ``Closing.Input.program) member.input
        pure (programE, mkApp (mkConst ``EndToEnd.dispatcher) programE,
          mkConst ``EndToEnd.dispatcherIds,
          ← Module.profileAtInput member.input
            (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE))
    let memberCertificateE := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    -- The inline-closure header has no filtered input (`Closing.Input.unfiltered_of_inline`).
    let filteredText ← if inline?.isSome then pure "" else
      pure (Module.profileDoc (← Module.inputFiltered member.input) "BodyProfile.dispatcher")
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE) (targets programE))
    let line := lines[position]!
    if inline?.isSome && !line then
      throwError "counted: the member {member.name} is not of the line route at the \
        inline-closure header"
    let (entryReadyE, bodyE) := if line then
        (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) member.input
          member.ready,
          mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) member.input member.ready)
      else
        (mkApp2 (mkConst ``Closing.Input.CalleeReady.toCalleeEntryReady) member.input
          member.ready,
          mkApp2 (mkConst ``Closing.Input.CalleeReady.calleeBody) member.input member.ready)
    -- At the header, the generated callee of the line route at the header program.
    let calleeE ← if inline?.isSome then
        Module.generatedCalleeE true member.input member.ready programE runtimeE
      else pure (mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
        #[member.input, entryReadyE, bodyE, programE, runtimeE,
          ← Module.sameInputE member.input programE])
    let codeE := mkApp (mkConst ``Closing.Input.code) member.input
    let search : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
        targetNames, checkNodes := false, counted := true }
    let (witness, holes) ← (Body.search search codeE).run #[]
    unless holes.isEmpty do
      throwError "the witness {Body.witnessFormat witness} of the member {member.name} has holes"
    let witnessE ← Body.witnessExpr witness
    let valid ← mkAppM ``BodyModule.validateAt
      #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeE]
    let validEq ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq valid (mkConst ``Bool.true))
    let type ← mkAppM ``CalleeBodyReadyAt
      #[memberCertificateE, programE, runtimeE, idsE, declarationsE,
        primitivesE, functionsE, calleeE, mkConst ``Bool.true,
        (← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []), codeE]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId! ``BodyModule.validateAt_sound #[validEq]
    let value ← instantiateMVars goal
    let heartbeats ← hooks.addTheorem member.bodyReady type value
      s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified over \
        the generated callee of its readiness with counts (`CalleeBodyReadyAt … true`) in the \
        module of the declarations `{ns ++ `callee}`s with `{context.f}` and the function map \
        `{functionsText}`: one kernel evaluation of `BodyModule.validateAt` at `counted = true` \
        under the profile `{profileText}` on the witness \
        `{Body.witnessFormat witness}` (`BodyModule.validateAt_sound`).{filteredText}"
    theorems := theorems.push (member.bodyReady, heartbeats)
    if inline?.isSome then
      headerCallees := headerCallees.push
        (member.input, calleeE, Module.lookupOf member, mkConst member.bodyReady)
    else
      calleeProofs := calleeProofs ++ [(member.input,
        mkAppN (mkConst ``Closing.Input.CalleeEntryReady.exists_countedCallee)
          #[member.input, entryReadyE, bodyE, declarationsE, primitivesE, functionsE,
            mkConst ``Bool.true, Module.lookupOf member, mkConst member.bodyReady])]
  -- `callees`, `notExtern` from the entry facts and `nodup` decided by the kernel, at the statement of
  -- `Closing.moduleEntryCountedRefines` or, with links, `Closing.moduleEntryCountedRefines_linked`.
  -- At the header, `Closing.moduleEntryCountedRefinesAt_linked` at the header program, runtime
  -- and projection identifiers, whose `checkedProgramInput` holds by `rfl`.
  -- With pap targets, `Closing.moduleEntryCountedRefinesWith_linked` at the header program,
  -- runtime and projection identifiers, or at `input.program`, `EndToEnd.dispatcher input.program`
  -- and `EndToEnd.dispatcherIds` for the input `input` of `f`.
  let first := members[0]!
  let claimAt? := match headerProfile? with
    | some (programE, runtimeE, idsE, _) => some (programE, runtimeE, idsE)
    | none =>
      if targetsE?.isNone then none else
        let programE := mkApp (mkConst ``Closing.Input.program) first.input
        some (programE, mkApp (mkConst ``EndToEnd.dispatcher) programE,
          mkConst ``EndToEnd.dispatcherIds)
  let atConst := if targetsE?.isNone then ``Closing.moduleEntryCountedRefinesAt_linked
    else ``Closing.moduleEntryCountedRefinesWith_linked
  let (refinesConst, linkArguments) ← match claimAt?, linkPair? with
    | some (programE, runtimeE, idsE), some (linksE, linkedE) => do
      let leading := #[first.input, membersE, programE, runtimeE, idsE]
      let atStatement ← inferType (mkConst atConst)
      let .forallE _ checkedType _ _ ← Meta.instantiateForall atStatement leading
        | throwError "counted: unexpected statement of {atConst}"
      let some (checkedSort, _, checkedRight) := checkedType.eq?
        | throwError "counted: unexpected statement of {atConst}"
      let checked := mkApp2 (mkConst ``Eq.refl [← getLevel checkedSort]) checkedSort checkedRight
      pure (atConst, leading.extract 2 leading.size ++ #[checked, linksE, linkedE])
    | _, some (linksE, linkedE) =>
      pure (``Closing.moduleEntryCountedRefines_linked, #[linksE, linkedE])
    | _, none => pure (``Closing.moduleEntryCountedRefines, #[])
  -- `counted := true`, then `globals` for `Closing.moduleEntryCountedRefinesWith_linked`.
  let countedArguments := if targetsE?.isNone then #[mkConst ``Bool.true]
    else #[mkConst ``Bool.true, globalsE]
  let refinesStatement ← Meta.instantiateForall (← inferType (mkConst refinesConst))
    (#[first.input, membersE] ++ linkArguments ++ countedArguments)
  let .forallE _ calleesType (.forallE _ notExternType (.forallE _ nodupType _ _) _) _ :=
      refinesStatement
    | throwError "unexpected statement {refinesStatement}"
  let .forallE memberName memberType (.forallE _ _ calleeType _) _ := calleesType
    | throwError "unexpected statement {calleesType}"
  if calleeType.hasLooseBVar 0 then throwError "unexpected statement {calleesType}"
  let p := Expr.lam memberName memberType (calleeType.lowerLooseBVars 1 1) .default
  -- At the header, `⟨callee, rfl, rfl, lookup, bodyReady⟩` for each member, at the statement.
  for (input, calleeE, lookupE, bodyReadyE) in headerCallees do
    let .app (.app (.const ``Exists levels) generatedType) exists_ := (mkApp p input).headBeta
      | throwError "counted: unexpected statement {calleesType}"
    let body := exists_.beta #[calleeE]
    let some (declarationEq, rest) := body.and?
      | throwError "counted: unexpected statement {calleesType}"
    let some (contextEq, rest') := rest.and?
      | throwError "counted: unexpected statement {calleesType}"
    let some (lookupType, readyType) := rest'.and?
      | throwError "counted: unexpected statement {calleesType}"
    let reflOf (equation : Expr) : MetaM Expr := do
      let some (sort, _, right) := equation.eq?
        | throwError "counted: unexpected statement {calleesType}"
      return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right
    let proof := mkApp4 (mkConst ``And.intro) declarationEq rest (← reflOf declarationEq)
      (mkApp4 (mkConst ``And.intro) contextEq rest' (← reflOf contextEq)
        (mkApp4 (mkConst ``And.intro) lookupType readyType lookupE bodyReadyE))
    calleeProofs := calleeProofs ++
      [(input, mkApp4 (mkConst ``Exists.intro levels) generatedType exists_ calleeE proof)]
  let calleesProof ← Module.forallMem inputType p calleeProofs
  let notExtern ← Module.notExterns notExternType (members.toList.map fun member => (member.input, member.ready))
  let nodup ← mkDecideProof nodupType
  let tail ← mkListLit inputType (members.toList.tail.map (·.input))
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
  let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) context.codeE
  let valueProof := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
  let refinesType := match headerProfile?, targetsE? with
    | some (programE, runtimeE, idsE, _), none =>
      mkAppN (mkConst ``ModuleEntryCountedRefinesAt)
        #[programE, runtimeE, idsE, declarationsE, context.functionE, context.paramsE,
          context.codeE, mkNatLit 0]
    | some (programE, runtimeE, idsE, _), _ =>
      mkAppN (mkConst ``ModuleEntryCountedRefinesWith)
        #[programE, runtimeE, idsE, globalsE, declarationsE, context.functionE, context.paramsE,
          context.codeE, mkNatLit 0]
    | none, none =>
      mkAppN (mkConst ``ModuleEntryCountedRefines)
        #[context.programE, declarationsE, context.functionE, context.paramsE, context.codeE,
          mkNatLit 0]
    | none, _ =>
      mkAppN (mkConst ``ModuleEntryCountedRefinesWith)
        #[context.programE, mkApp (mkConst ``EndToEnd.dispatcher) context.programE,
          mkConst ``EndToEnd.dispatcherIds, globalsE, declarationsE, context.functionE,
          context.paramsE, context.codeE, mkNatLit 0]
  let refinesValue := mkAppN (mkConst refinesConst)
    (#[first.input, membersE] ++ linkArguments ++ countedArguments ++
      #[calleesProof, notExtern, nodup, first.input, mem, valueProof, Module.lookupOf first,
        ← trueImpliesProof
          (mkApp2 (mkConst ``CertiLean.Runtime.declsGuarded) (mkConst ``Bool.true)
            declarationsE)])
  let callsText := if module.links?.isSome then
      "whose calls of a member run its body, and whose calls of the functions of lean.h with a \
        header row run their Clight functions `" ++ toString (ns ++ `links) ++ "`"
    else "whose calls of a member run its body"
  let callsText := if targetsE?.isNone then callsText else
    callsText ++ ", and whose partial applications allocate closures at the arities of the \
      members and of the functions of the C file they partially apply"
  let (programText, claimText, modelText) := if inline?.isSome then
      ("the program of its C file checked against the inline-closure header",
        if targetsE?.isNone then "EndToEnd.ModuleEntryCountedRefinesAt"
        else "EndToEnd.ModuleEntryCountedRefinesWith",
        s!"`clightModel (Closing.Input.headerProgram {ns ++ `input} {ns ++ `inline_closure}) \
          (Closing.Input.headerRuntime {ns ++ `input} {ns ++ `inline_closure})`, over the data \
          runtime layers over `EndToEnd.dispatcherBase` at the generated-main projection \
          identifiers,")
    else (s!"the program `{context.f}.certified.program`",
      if targetsE?.isNone then "EndToEnd.ModuleEntryCountedRefines"
      else "EndToEnd.ModuleEntryCountedRefinesWith",
      s!"`clightModel {context.f}.certified.program (EndToEnd.dispatcher \
        {context.f}.certified.program)`")
  let claims ← addClaims hooks context.refinesName context.scalar context.inputE inline?
    context.paramsE refinesType refinesValue
    s!"The Clight function `{context.f}.certified.function` of {programText} refines the impure \
      LCNF body `{context.f}.certified.code` of \
      the declaration of `{context.f}` with the calls of the module of `{context.f}` and its \
      callees closed, from every caller whose memory has the counts, stuck counts accepted, \
      with no room asked for the {increments} nonpersistent increment(s) of the bodies of the \
      module (`{claimText}` at headroom 0, compiler IR → C refinement with the premise \
      {premise}): in the model of the top-half primitives {callsText}, every terminating run of \
      the body entered with arguments of the parameter types is an `EntryCountedCallRun` of the \
      function in {modelText} whose result has the generated type of the declaration's \
      result type."
  return { increments, theorems := theorems ++ claims }

end CertiLean.Tactic.Certify.Counted
