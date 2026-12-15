/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosureOwnedCalls
import CertiLean.Simulation.Concrete.Closure.OwnedPapCases
import CertiLean.Tactic.Certify.ApplyCases
import CertiLean.Tactic.Certify.ApplyReleases
import CertiLean.Tactic.Certify.ClosureSteps
import CertiLean.Tactic.Certify.CountedInitialClaim
import CertiLean.Tactic.Certify.CountedScans
import CertiLean.Tactic.Certify.Decision
import CertiLean.Tactic.Certify.MemberReady
import CertiLean.Tactic.Certify.PapHead
import CertiLean.Tactic.Certify.PathsHead

/-!
# The counted route of `certilean`

A body of the validator route (`Closing.Input.CalleeReady`) or of its line route
(`Closing.Input.LineCalleeReady`) with a nonpersistent increment `inc x n c false` anywhere in it,
which `BodyModule.validate` rejects, is certified at claim level 1 with a premise on the caller's
memory when it passes `BodyModule.validateAt` at `counted = true`: each nonpersistent increment
adds at most `LEAN_RC_INC_MAX` (`n ≤ 0x10000`) and every other node passes the check of the
validator. `certify?` searches the witness of the whole body (`Body.search` with
`counted := true`) and adds

* `f.certified.body_ready`: `CalleeBodyReadyAt … true` of the body, for the runtime
  `EndToEnd.dispatcher f.certified.program` and the profile `BodyProfile.dispatcher`, whose counts
  are the reference-count layer of the runtime (`DataRuntimeIncludes.refCount`) and the increment
  declarations of the LP64 header (`EndToEnd.lp64OwnershipHeader`), by one kernel evaluation of
  `BodyModule.validateAt` (`BodyModule.validateAt_sound`);
* `f.certified.refines`: `EndToEnd.EntryCountedRefines` at headroom 0, whatever the counts of the
  nonpersistent increments (`CalleeReady.entryCountedRefines` or
  `LineCalleeReady.entryCountedRefines`): the increments ask no room, since a count without room
  ends `RefCount.stuck`, and the calls of the model are primitive calls of modeled externs,
  which the function map of the input does not map (`CountedCallsRefine.of_eq_none`).

When the body calls functions of `lean.h` with a header row (`Calls.lineHeaders`), they are the
call targets of the search, as on the callee route, the function map is
`Closing.Input.linkedFunctions f.certified.input f.certified.links`, and `refines` comes from
`CalleeEntryReady.entryCountedRefines_linked` or `LineCalleeReady.entryCountedRefines_linked`:
the calls of the linked rows and narrow conversions (`Header.ExternLink`) are counted runs that
keep the counts of the caller (`Header.countedCallsRefine_externLinks`).

The premise of the claim is `premise`: the entry `CountsReady 0`, which asks no room beyond the
encoding (`RefCount.Encodes.incrementFits_zero`) and accepts stuck counts. The route states no
total. It returns `none`, with the environment restored, when the body has no nonpersistent
increment and partially applies no function of the C file (`countedIncs`, `papTargetsE?`: the
validator route takes it, `CalleeBodyReady.persistentInc`, with a claim without premise) or when the search leaves a hole or the check fails; the validator route
then decides the body. Without `module?`, the search has no call target other than the header
rows, so a body with another call (of an external primitive or of a function of the module) leaves
a hole and the route declines.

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

On the line route, a body that starts with closure applications
`let x := f a₁ … aₙ` of a variable `f` to 1 to `closureMaxArgs` arguments, with natural literals
below `UInt32.size`, boxes, constructors with a field, scalar stores and nonpersistent increments
before them (`closureApplications`), is certified by `certifyClosure`:
`f.certified.body_ready` is, for every call relation `call`, `ClosureBodyReady` of the body over the
generated callee `Closing.Input.LineCalleeReady.callee` in `ClosureApplicationRuntimeLayer.extend`
of `EndToEnd.dispatcher`, one `ClosureBodyReady.apply` per application at the header
`EndToEnd.lp64ApplicationHeader` of its arity, one `ClosureBodyReady.natural` per literal, one
`ClosureBodyReady.box` per box, one `ClosureBodyReady.constructor` per constructor, one
`ClosureBodyReady.scalarSet` per scalar store, one `ClosureBodyReady.increment` per increment
and one `ClosureBodyReady.scalarLiteral` per unboxed scalar literal before an application or right
after one, then `CalleeBodyReadyAt … true` of the body after the applications (`closureTail`) by
one kernel evaluation of `BodyModule.validateAt` under `BodyProfile.closureApplication`, or, when
the steps end with a `cases` block on the C `if` route whose arms apply closures, one
`ClosureBodyReady.scalarIf` of the block with each arm certified the same way (a failure there
leaves the body to the routes after this one). A partial application `let x := pap g ys` of a
function of the C file before an application is one `ClosureBodyReady.pap`
(`ClosureBodyReady.ofCheckPap`, one kernel evaluation of `BodyProfile.checkPap`, at the arities of
the declaration, the members and the functions of `papTargetsE?`); then the claim is
`Closing.Input.CalleeEntryReady.entryClosurePapRefines` at the list of those `g` and the generated
callee of `Closing.Input.PapLineCalleeReady`, the readiness of a body of the line route after
partial applications (`Context.papLine`, which only this route takes), whose premise that the code
map points each `g` to its emitted C function stays a premise of `f.certified.refines`.
A call `let y := g ys` of a member `g` of the module whose body starts with closure applications
(`closureTail?`) ends the steps (`ClosureStep.call`): it is one `ClosureBodyReady.ofCheckCall`
(one kernel evaluation of `BodyModule.checkCall` over the module of those members and of
`ordinaryCall`), the body of each such `g` is certified the same way as that of `f`, and the claim
is `Closing.Input.CalleeEntryReady.entryClosureCalleesRefines` at the closure map
`Closing.moduleFunctions` of those members. When such a `g` releases owned parameters before its
closure applications and the body of `f` at the inline-closure header is that one call, the call
is one `ClosureOwnedBodyReady.ofCheckCall`, the body of each such `g` is certified by
`ClosureCasesReady` on the parameters that it releases, and the claim is
`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines` on the parameters of `f`
that the call passes to them.
`f.certified.refines` is
`EndToEnd.ModuleEntryClosureCountedRefinesWith` at headroom 0 and the closure applications
`MatchedApplyClosure call`, from `Closing.Input.LineCalleeReady.entryClosureCountedRefines`, with
the premises `closurePremise`. When the body calls other definitions of the C file (`module?`),
they are the members of a module, of the line route (`Module.addMembers`), one call target each,
whose bodies are certified by `CalleeBodyReadyAt … true` under the same profile, and the claim
closes their calls; otherwise the module is empty. The `lean.h` functions with a header row that
the body after the applications calls (`Calls.lineHeaders`) are call targets after the members,
the function map is `Closing.moduleLinkedFunctions` of the members at the links `links?` (`[]`
without header rows), and the claims take the links and their proof
`∀ link ∈ links, Header.ExternLink link.1 link.2`. At the inline-closure header (`Context.header`,
for a body that `takesClosure` takes), the head may also project fields of objects
(`ClosureBodyReady.projection`) and unbox `UInt8`, `UInt16` and `UInt32` values before an
application or right after one (`ClosureBodyReady.unbox`, so that the `Bool` result of a closure
is read back by the head), the runtime is `ClosureApplicationRuntimeLayer.extend` of
`Closing.Input.headerRuntime` over `Closing.Input.headerProgram`, the certificates are those of the
build of that header (`EndToEnd.inlineApplicationHeader` for the applications), the profile is
`BodyProfile.closureHeader`, which has the facts of the projections and unboxings of the body after
the head, and `f.certified.refines` is from the same claims at that program
(`Closing.Input.sameInput_headerProgram`), runtime and the generated-main projection identifiers;
with partial applications, the profile of their `BodyProfile.checkPap` is
`BodyProfile.closurePapHeader`; with releases of owned parameters before the applications, the
claim is `Closing.Input.LineCalleeReady.headerEntryClosureCasesRefines`, or
`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines` after partial applications.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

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

/-- The premise of the claim of the counted route (`Heap.CountsReady 0` of the source state and
the memory at the entry), as the report states it. -/
def premise : String :=
  "CountsReady 0 at the entry: for every object of the source heap, of any kind, the m_rc word at \
    byte 0 of its block encodes its count, a stuck count (RefCount.stuck) by a word of the drop \
    band, and the word is a writable int32 location; no room for increments is asked. The claim \
    is about one thread: the semantics has no interleaving, so updates of a shared count by other \
    threads are not modeled"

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
  /-- Whether every parameter has a scalar type (`EndToEnd.scalarParameters`; `addClaims`). -/
  scalar : Bool := false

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
  for j in module.members.tail do
    let (member, route, heartbeats) ← Module.addMemberReady hooks module inline papLine j
    costs := costs.push (member.ready.constName, heartbeats)
    members := members.push (member, route)
  return (members, costs)

/-- The theorem `f.certified.inline_closure` that the input of `f` is evaluated with the
inline-closure header (`Closing.Input.inlineClosure … = true`, by `rfl`), and its cost; it throws
when `f` is neither of the line route nor of the line route after partial applications. -/
def addInlineClosure (hooks : Module.Hooks) (context : Context) : TermElabM (Name × Nat) := do
  let ns := context.f ++ `certified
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
  let ns := context.f ++ `certified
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
  -- The functions of the C file that the members partially apply and that are not members
  -- (`Module.memberPapTargets`): with some, the arities are those of the members and of these,
  -- and the claim is `ModuleEntryCountedRefinesWith`
  -- (`Closing.moduleEntryCountedRefinesWith_linked`).
  let papTargets := Module.memberPapTargets module.evaluation module.members
  -- The functions of other modules that the members partially apply (`tablePapTargets`).
  let tableTargets := (module.members.flatMap (tablePapTargets module.evaluation)).eraseDups
  let targetsE? := targetDeclarationsE? module.evaluationE papTargets tableTargets
  let globalsE ← match targetsE? with
    | none => pure (mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE)
    | some targetsE => do
      pure (mkApp (mkConst ``GlobalInfo.ofDecls)
        (← mkAppM ``List.append #[declarationsE, targetsE]))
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
  -- `callees`, and `notExtern` and `nodup` decided by the kernel, at the statement of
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
  let notExtern ← mkDecideProof notExternType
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
      #[calleesProof, notExtern, nodup, first.input, mem, valueProof, Module.lookupOf first])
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
      module (`{claimText}` at headroom 0, claim level 1 with the premise \
      {premise}): in the model of the top-half primitives {callsText}, every terminating run of \
      the body entered with arguments of the parameter types is an `EntryCountedCallRun` of the \
      function in {modelText} whose result has the generated type of the declaration's \
      result type."
  return { increments, theorems := theorems ++ claims }

/-- The premises of the claim of the counted route for a body that applies closure parameters
(`certifyClosure`), as the report states them. -/
def closurePremise : String :=
  premise ++ "; the memory at the entry also relates every closure object of the source heap to \
    its block at the code map code (EmbeddedClosureHeapRelation); the closure applications are \
    the matched saturating applications of a call relation call (MatchedApplyClosure call), whose \
    every call is the counted run at headroom 0, from the entry state, of the internal function \
    that code points to, of the callee type of lean_apply_n at its number of arguments \
    (CalleesRun), keeps the locals of the caller and returns an object"

/-- The parameters that the releases among `steps` (an owned head of the body of `f`, the arms
of a head `cases` block included) release, by name in the order of their first release, then the
parameters among `consumed` (the locals that the closure applications of the head consume,
`headConsumed`) that no release releases, and whether one of them is a closure. Each such
parameter of `params` is of a constructor type (`constructorParam`), or a closure
(`closureParam`) when `closuresAllowed`, or of any other type when it is among `applied` (the
locals that closure applications consume, by default `consumed`), since the premise of the claim
on the arguments of the kept parameters (`ArgumentsReady`) is on their values, whatever their
type (it holds of every scalar); otherwise it throws. -/
def releasedParams (f : Name) (params : Array Expr) (closuresAllowed : Bool)
    (steps : Array ClosureStep) (consumed : Array Expr := #[]) (applied : Array Expr := consumed) :
    MetaM (Array Name × Bool) := do
  let some type ← monoType? f | throwError "counted: {f} has no mono type"
  let appliedNames ← applied.filterMapM fun objectId =>
    Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
  let flat := steps.foldl (init := #[]) fun steps step => match step with
    | .branch _ _ _ _ arms => arms.foldl (fun steps arm => steps ++ arm.2.2.1) steps
    | step => steps.push step
  let released := flat.filterMap fun | .decrement objectId _ _ _ => some objectId | _ => none
  let mut names : Array Name := #[]
  let mut closures := false
  for objectId in released ++ consumed, index in [0:released.size + consumed.size] do
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
      | throwError "counted: a release or a closure application of {objectId} in {f}"
    for param in params, index' in [0:params.size] do
      let paramName ←
        Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]])
      if paramName == some name && !names.contains name then
        let some binderName ← Body.decodeName (← mkAppM ``Param.binderName #[param])
          | throwError "counted: a parameter of {f} without a binder name"
        unless ← constructorParam type binderName (some (index', params.size)) do
          let closure := closureParam type binderName (some (index', params.size))
          unless closure && closuresAllowed || !closure && appliedNames.contains name do
            throwError "counted: {f} {if index < released.size then "releases" else
              "applies"} its parameter {binderName}, which is not of a constructor type"
          if closure then closures := true
        names := names.push name
  return (names, closures)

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

/-- The premise among `premises`, the binders of the telescope of a claim, whose binder is named
`name`: the claims of the closure route keep their premise of the code pointers of the partially
applied functions under the name `pointers`, at a place that depends on the claim. Throws when no
binder has the name. -/
def namedPremise (premises : Array Expr) (name : Name) : MetaM Expr := do
  for premise in premises do
    if (← premise.fvarId!.getUserName) == name then return premise
  throwError "counted: the claim has no premise `{name}`"

/--
The counted route for `f` on the line route when its body starts with closure applications
`let x := f y₁ … yₙ` at `1 ≤ n ≤ closureMaxArgs` arguments and natural literals, boxes,
constructors with a field, scalar stores and nonpersistent increments before them
(`closureApplications`, the steps
`applications` before the body `tail`), with `increments` nonpersistent increments.
When `f` calls other definitions of the C file (`context.module?`), the members of its module other
than `f` are those of `Module.addMembers`, of the line route, with their inputs and readiness;
otherwise there are none. It adds

* `f.certified.callee.g.body_ready` for every member `g`: for every call relation `call`,
  `CalleeBodyReadyAt … true` of the body of `g` over its generated callee
  `Closing.Input.LineCalleeReady.callee` in the runtime `ClosureApplicationRuntimeLayer.extend` of
  `EndToEnd.dispatcher` of the program of `f`, for the module of the members, the function map
  `Closing.moduleLinkedFunctions` of the members and the primitives with the closure applications
  `MatchedApplyClosure call` and the partial applications at the arities of `f` and the members:
  one kernel evaluation of `BodyModule.validateAt` at `counted = true` under the profile
  `BodyProfile.closureApplication`, one call target per member and one per `lean.h` function with
  a header row that the body calls (`context.headerTargets`) at the links `context.links?`
  (`BodyModule.validateAt_sound`);
* `f.certified.body_ready`: for every call relation `call`, `ClosureBodyReady` of the body over the
  generated callee `Closing.Input.LineCalleeReady.callee` in the same runtime, module, function map
  and primitives: one `ClosureBodyReady.apply` per application (`applicationReady`), one
  `ClosureBodyReady.natural` per natural literal (`naturalReady`), one `ClosureBodyReady.box` per
  box (`boxReady`), one `ClosureBodyReady.constructor` per constructor (`constructorReady`), one
  `ClosureBodyReady.scalarSet` per scalar store (`scalarSetReady`), one
  `ClosureBodyReady.increment` per increment (`incrementReady`) and, for `tail`,
  `ClosureBodyReady.counted` of one kernel evaluation of `BodyModule.validateAt` at
  `counted = true` under the same profile and call targets; when the steps end with a `cases`
  block on the C `if` route (`ClosureStep.branch`), `ClosureBodyReady.scalarIf` of the block, each
  arm by the same steps and `ClosureBodyReady.counted`, the discriminant type, the route and the
  join points of the arms by `Eq.refl`;
* `f.certified.refines`: for every call relation `call` and code map `code` whose calls are counted
  runs of the functions `code` points to (`CalleesRun`), keep the locals and return objects,
  `EndToEnd.ModuleEntryClosureCountedRefinesWith` at headroom 0 and the module of the members, from
  `Closing.Input.LineCalleeReady.entryClosureCountedRefines`, with the premise `closurePremise`;
  the premise on the members is the theorems `f.certified.callee.g.body_ready` at `call`
  (`Module.forallMem`), and their names are distinct and not modeled externs by `decide`. When the
  steps partially apply functions of the C file (`ClosureStep.pap`, one `ClosureBodyReady.pap` each,
  `papReady`), the claim is `Closing.Input.CalleeEntryReady.entryClosurePapRefines` at the list of
  those functions, with its premise `pointers` (the code map points each of them to the block of
  its emitted C function) as a premise of the theorem.

The members among `calleeNames`, whose bodies start with closure applications, are the callees
`others` of the closure map `Closing.moduleFunctions others` instead: a call `let y := g ys` of one
of them (`ClosureStep.call`) ends the steps by `ClosureBodyReady.ofCheckCall` (`callReady`: one
kernel evaluation of `BodyModule.checkCall` over the module of one call target per callee and of
`ordinaryCall`, by `Eq.refl`, and `CalleeBodyReadyAt … true` of the body after it), the body of
each callee `g` is `f.certified.callee.g.body_ready`, `ClosureBodyReady` by the same steps over its
generated callee (`stepsReadyAt`), and the claim is
`Closing.Input.CalleeEntryReady.entryClosureCalleesRefines` with the premises `closureCallees`
from these theorems and `unlinked` by `Eq.refl`; it throws when the steps also release or
partially apply. At the inline-closure header, when a callee releases owned parameters before its
applications (`ownedPrefix`) and the steps of `f` are one call and release nothing
(`ownedCalls`), each callee's theorem is `ClosureCasesReadyWith.owned` of `ownedReady` of its owned
head on the parameters that it releases (or of `ClosureOwnedBodyReady.closure` without one), and
the body of `f` is `ClosureCasesReadyWith.owned` of `ClosureOwnedBodyReady.ofCheckCall` of the call,
on the parameters of `f` that it passes to those parameters (each of a constructor type or a
closure), with the callee's room, under the premise of
`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines`, the claim; a callee that
is one `cases` block on a parameter of object type with constructor alternatives
(`casesCallee?`, below), whose arms release and apply closures, has that block as
`ClosureCasesReadyWith.objectCases`, and the call of `f` is then
`ClosureOwnedBodyReady.ofCheckCallWith` at `ClosureOwnedBodyReady.papCallNodeCases` at the empty
list of partially applied functions, whose premise `pointers` holds. A callee whose body is a
tree of `cases` blocks on the parameters of object type that every path inspects (`pathsTree?`:
a release before its first block, or blocks on two such parameters) has that tree as its theorem
(`pathsReady`), and the call of `f` is `ClosureOwnedBodyReady.ofCheckCallWith` at
`ClosureOwnedBodyReady.papCallNodePaths`. When an owned
head applies closures (`headApplies`), the theorems take the premise
`ApplicationsKeepReady (MatchedApplyClosure call)` after `call` (`withKeeps`), or
with `ApplicationsKeepCounts (MatchedApplyClosure call)` when an increment follows an application
(`incrementAfterApply`). A member among `calleeNames` whose head releases before partial
applications and a return (`releasesBeforePap`), or that is one `cases` block with such a head in
an arm (`releasesBeforePapCases`), the pap callees, is a callee of `others` there as well, of the
validator route or of the line route after partial applications (`Module.addMemberReady`, its
generated callee by `memberCalleeE`): its steps are those of `papHead?`, or its `cases` block as
one step (`papCases?`); its theorem is `ClosureCasesReadyWith.owned` of `ownedReady` of its owned
head with `ClosureBodyReady.ofCheckPap` for its partial applications at its own input
(`papReady`), over the globals of the arities of the members and of the functions of the C file
that they partially apply, or, for a `cases` block on a parameter of object type with constructor
alternatives (`casesCallee?`), the block itself as `ClosureCasesReadyWith.objectCases` at the
tagged locals `discriminantTagged` of its discriminant. The claim is at the list of the functions
that the callees partially apply, the call of `f` is `ClosureOwnedBodyReady.ofCheckCallWith` at
`ClosureOwnedBodyReady.papCallNode`, or at `ClosureOwnedBodyReady.papCallNodeCases` for such a
block, and the premise `pointers` of the claim is a premise of the theorem.

At the inline-closure header (`context.header`), the head may also project fields
(`ClosureBodyReady.projection`, one per projection, `projectionReady`): it adds
`f.certified.inline_closure` (`addInlineClosure`), the members are evaluated with that header, the
program, runtime and projection identifiers are `Closing.Input.headerProgram`, the closure layer
over `Closing.Input.headerRuntime` and the generated-main projection identifiers, the profile is
`BodyProfile.closureHeader`, the helper headers are those of the build of the header
(`Closing.Input.inlineHeader_build_eq`), and the claims are the ones above at that program (with
the instance `Closing.Input.sameInput_headerProgram`), runtime and projection identifiers, at the
profile `BodyProfile.closurePapHeader` for partial applications; when the head releases owned
parameters, the claim is `Closing.Input.LineCalleeReady.headerEntryClosureCasesRefines`, or
`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines` with the premise `pointers`
after partial applications, and the body is `ClosureCasesReadyWith.owned` of the head. When that
head is one `cases` block on a parameter of object type, the parameter is the one that `tagged`
selects and the block is `ClosureCasesReadyWith.objectCases` (`objectCasesReady`), with its
membership by `memberProof` and the object-tag layer `ObjectTagLayer.header` of the header; the
releases `dec x 1 c false none` at the heads of its arms of parameters not of a constructor type
(`sharedRelease?`) are `ClosureCasesReadyWith.decrementShared`, those parameters are the ones that
`shared` selects, and each arm is `ClosureCasesReadyWith.owned` of its body after them. A released
owned parameter is of a constructor type (`constructorParam`), one that a closure application
consumes (`releasedParams`), or, when no arm releases a shared parameter, a closure
(`closureParam`): the claim is then at `closures := true`, from callers whose kept arguments are
`ArgumentsReady` at `closures := true`, with the premise
`closures = true → ∀ param, shared param = false` by `rfl`.

It throws when a member is not of the line route or the search leaves a hole in `tail` or in the
body of a member.
-/
def certifyClosure (hooks : Module.Hooks) (context : Context) (increments : Nat)
    (applications : Array ClosureStep) (tail : Expr) (calleeNames : List Name) :
    TermElabM Outcome := do
  let ns := context.f ++ `certified
  let readyE := mkConst context.readyName
  let inputType := mkConst ``Closing.Input
  -- At the inline-closure header (`context.header`), its proof `f.certified.inline_closure` and the
  -- build of the header.
  let inline? ← if context.header then pure (some (← addInlineClosure hooks context))
    else pure none
  let built? := inline?.map fun (inlineName, _) =>
    mkApp2 (mkConst ``Closing.Input.inlineHeader_build_eq) context.inputE (mkConst inlineName)
  -- The members among `calleeNames` whose heads release before partial applications and a
  -- return (`releasesBeforePap`, at the inline-closure header), or that are one `cases` block with
  -- such a head in an arm (`releasesBeforePapCases`): the pap callees.
  let papCallees : List Name := match context.module? with
    | some module => calleeNames.filter fun name =>
      match module.evaluation.definitions.find?
          fun (definition : FunctionEvaluation) => definition.declaration.name == name with
      | some definition => match definition.declaration.value with
        | .code code =>
          context.header && (releasesBeforePap false code || releasesBeforePapCases code)
        | .extern _ => false
      | none => false
    | none => []
  -- The members of the module of `f` other than `f`, of the line route, when `f` calls other
  -- definitions of the C file, with their routes; with pap callees, a pap callee may be of the
  -- validator route or of the line route after partial applications (`Module.addMemberReady`).
  let (allMembers, memberCosts, routes) ← match context.module? with
    | some module => do
      if papCallees.isEmpty then
        let (members, costs) ← Module.addMembers hooks module context.header
        pure (members, costs, members.map fun _ => ``Closing.Input.LineCalleeReady)
      else
        let (members, costs) ← addMembers hooks module context.header (papLine := true)
        for (member, route) in members do
          unless route == ``Closing.Input.LineCalleeReady || papCallees.contains member.name do
            throwError "the member {member.name} is not of the line route"
        pure (members.map fun (member : Module.Member × Name) => member.1, costs,
          members.map fun (member : Module.Member × Name) => member.2)
    | none => pure (#[], #[], #[])
  -- The generated callee of a member over a program and a runtime interface at its route.
  let calleeOf (member : Module.Member) (programE runtimeE : Expr) : MetaM Expr := do
    let route := ((allMembers.zip routes).find? fun (other : Module.Member × Name) =>
      other.1.name == member.name).map fun (other : Module.Member × Name) => other.2
    memberCalleeE (route.getD ``Closing.Input.LineCalleeReady) member programE runtimeE
  -- The members among `calleeNames`, whose bodies apply closures or are pap callees (`others`,
  -- certified by `ClosureBodyReady` or `ClosureCasesReady` and called by `ClosureStep.call`), and
  -- the other members.
  let others := allMembers.filter fun member => calleeNames.contains member.name
  let members := allMembers.filter fun member => !calleeNames.contains member.name
  let calls := !others.isEmpty
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let othersE ← mkListLit inputType (others.toList.map (·.input))
  -- The links of the `lean.h` functions that the body calls and their proof
  -- `∀ link ∈ links, Header.ExternLink link.1 link.2` (`[]` without header rows).
  let (linksE, linkedE) := context.links?.getD
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let declarations ← mkListLit (← inferType context.paramsE)
    (context.paramsE :: allMembers.toList.map fun member =>
      mkApp (mkConst ``Closing.Input.declaration) member.input)
  -- With pap callees, the arities of the functions of the C file that the members partially apply
  -- and that are not members (`Module.memberPapTargets`) and of the functions of other modules that
  -- they partially apply (`tablePapTargets`), as on the module route.
  let targetsE? := match context.module? with
    | some module =>
      if papCallees.isEmpty then context.papTargetsE? else
        targetDeclarationsE? module.evaluationE
          (Module.memberPapTargets module.evaluation module.members)
          (module.members.flatMap (tablePapTargets module.evaluation)).eraseDups
    | none => context.papTargetsE?
  let globalDeclarations ← match targetsE? with
    | some targetsE => mkAppM ``List.append #[declarations, targetsE]
    | none => pure declarations
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) globalDeclarations
  -- The functions that the steps of `f` partially apply (`ClosureStep.pap`), in order, without
  -- repetitions.
  let allSteps := applications.foldl (init := #[]) fun steps step => match step with
    | .branch _ _ _ _ arms => arms.foldl (fun steps arm => steps ++ arm.2.2.1) steps
    | step => steps.push step
  let papNames := (allSteps.toList.filterMap fun
    | .pap _ _ _ function => some function
    | _ => none).eraseDups
  -- The releases before an application (`ClosureStep.decrement`, at the inline-closure header):
  -- the steps up to the last one are read by `ClosureOwnedBodyReady` (`ownedReady`), on the owned
  -- parameters that the head releases or its applications consume, each of a constructor type
  -- (`constructorParam`), a closure (`closureParam`, when no arm releases a shared parameter) or
  -- consumed by an application (`releasedParams`), with room for the increments before the last
  -- release.
  let params ← Body.listElements
    (← mkAppM ``Array.toList
      #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[context.paramsE]]])
  -- A head that is one `cases` block on a parameter of object type (`ClosureCasesReady`), with
  -- or without releases in its arms: the discriminant and the parameter's name.
  let mut casesHead : Option (Expr × Name) := none
  if let #[.branch _ _ discriminant _ _] := applications then
    let name ← Body.decodeName (mkApp (mkConst ``FVarId.name) discriminant)
    for param in params do
      let paramName ←
        Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]])
      if name.isSome && paramName == name && (← Body.kernelTrue
          (mkApp (mkConst ``EmitC.Direct.isObjectType) (← mkAppM ``Param.type #[param]))) then
        casesHead := name.map (discriminant, ·)
  -- A block with blocks in its arms: the tree of its blocks and its tagged names (`pathsHead?`).
  let pathsHead ← pathsHead? context.header calleeNames params applications context.codeE
  -- In the arms of such a block, the leading releases `dec x 1 c false none` of parameters not
  -- of a constructor type (`sharedRelease?`), each at most once per arm: their objects stay
  -- alive by another reference of the caller (`ClosureCasesReadyWith.decrementShared`), and the arm
  -- is read after them. The names of those parameters and, per arm, its releases (the local, the
  -- check and the body after it) and its body after them.
  let mut sharedNames : Array Name := #[]
  let mut sharedArms : Array (Array (Expr × Expr × Expr) × Expr) := #[]
  let mut applications := applications
  if casesHead.isSome && pathsHead.isNone then
    if let #[.branch typeName resultType discriminant alternatives arms] := applications then
      let some type ← monoType? context.f | throwError "counted: {context.f} has no mono type"
      let mut readArms := #[]
      for (alternative, armCode, armSteps, armTail) in arms do
        let mut releases : Array (Expr × Expr × Expr) := #[]
        let mut released : Array Name := #[]
        let mut code := armCode
        repeat
          let some (objectId, check, next, name) ← sharedRelease? params type released code
            | break
          releases := releases.push (objectId, check, next)
          released := released.push name
          code := next
        for name in released do
          unless sharedNames.contains name do sharedNames := sharedNames.push name
        sharedArms := sharedArms.push (releases, code)
        if armSteps.isEmpty then
          readArms := readArms.push (alternative, code, armSteps, code)
        else
          unless (armSteps.extract 0 releases.size).all (· matches .decrement ..) do
            throwError "counted: the releases of an arm of {context.f} are not its first steps"
          readArms := readArms.push
            (alternative, code, armSteps.extract releases.size armSteps.size, armTail)
      applications := #[.branch typeName resultType discriminant alternatives readArms]
  let ownedSteps := if casesHead.isSome then applications else ownedPrefix applications
  let closureSteps := applications.extract ownedSteps.size applications.size
  let mut keptNames : Array Name := #[]
  -- A body at the inline-closure header whose steps are increments (`leadingIncrements`), then
  -- one closure application of parameters whose result is the discriminant of the `cases` block
  -- after it (`applyCasesHead?`), with no call of a callee among `others` and no partial
  -- application (`applyCases`): the claim is `headerEntryClosureCasesRefines` at
  -- `applies := true`, on the closure and the argument parameters that the application consumes,
  -- at `closures := true`, with the room of the increments and the arms.
  let (applyIncrements, applySteps) := leadingIncrements applications
  let applyHead? ← if inline?.isSome && casesHead.isNone && !calls && papNames.isEmpty &&
        (ownedSteps.isEmpty || applySteps matches #[.apply .., .branch ..]) then
      applyCasesHead? applySteps
    else pure none
  let mut room := 0
  -- Whether a released parameter is a closure (`closureParam`): the claim then asks
  -- `ArgumentsReady` at `closures := true`, which needs that no arm releases a shared parameter.
  let mut closures := false
  if !ownedSteps.isEmpty then
    if inline?.isNone then
      throwError "counted: a release or an object `cases` at the head of {context.f} off the \
        header"
    -- The parameters that the applications of the head consume are owned too, except on the
    -- route of `applyHead?`, which keeps them itself; one that an application consumes in any
    -- arm of the body, at any depth, may be of any type (`headConsumed` at `all`).
    let consumed ← if applyHead?.isSome then pure #[] else headConsumed ownedSteps
    let applied ← if applyHead?.isSome then pure #[] else headConsumed applications (all := true)
    -- A tree of blocks owns its tagged parameters and those that it releases or consumes.
    let (released, releasesClosure) ← match pathsHead with
      | some (tree, tagged) => do
        let (locals, applied) ← pathsHeadLocals params tagged tree
        releasedParams context.f params true #[] locals applied
      | none => releasedParams context.f params sharedNames.isEmpty ownedSteps consumed applied
    keptNames := released
    closures := releasesClosure
    room ← if let some (tree, _) := pathsHead then pathsRoom tree else ownedRoom ownedSteps
  -- The room of the arms of the block of `applyHead?`.
  let mut armsRoom := 0
  if let some (.apply _ _ closure arguments _, branch) := applyHead? then
    -- The parameters that the increments copy: the application and the arms may consume them
    -- once more per copy (`ownedErase` takes one copy per use).
    let mut copied : Array Name := #[]
    for step in applyIncrements do
      if let .increment objectId .. := step then
        if let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId) then
          copied := copied.push name
    let mut paramNames : Array Name := #[]
    for param in params do
      if let some paramName ←
          Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]]) then
        paramNames := paramNames.push paramName
    let headLocals := closure :: (← argumentLocals arguments (skipErased := true))
    let mut headNames : Array Name := #[]
    for consumed in headLocals do
      let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) consumed)
        | throwError "counted: a closure application of {consumed} in {context.f}"
      let mut isParam := false
      for param in params do
        let paramName ←
          Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]])
        if paramName == some name then isParam := true
      unless isParam do
        throwError "counted: {context.f} applies the local {name}, which is not a parameter"
      if keptNames.contains name && !copied.contains name then
        throwError "counted: {context.f} passes its parameter {name} twice to a closure \
          application"
      unless keptNames.contains name do keptNames := keptNames.push name
      headNames := headNames.push name
    -- The parameters that the arms release or apply after their releases: owned too.
    if let .branch _ _ _ _ arms := branch then
      let armSteps := arms.foldl (fun steps arm => steps ++ arm.2.2.1) #[]
      let (released, _) ← releasedParams context.f params sharedNames.isEmpty armSteps
        (applied := headLocals.toArray)
      let mut armNames := released
      for step in armSteps do
        if let .apply _ _ armClosure armArguments _ := step then
          for used in armClosure :: (← argumentLocals armArguments (skipErased := true)) do
            let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) used) | continue
            if paramNames.contains name && !armNames.contains name then
              armNames := armNames.push name
      for name in armNames do
        if headNames.contains name && !copied.contains name then
          throwError "counted: {context.f} applies its parameter {name} before a `cases` block \
            and again in an arm"
        unless keptNames.contains name do keptNames := keptNames.push name
    closures := true
    armsRoom ← applyCasesRoom branch
    room := (← ownedRoom applyIncrements) + armsRoom
  let applyCases := applyHead?.isSome
  -- A body at the inline-closure header that only calls a callee among `others` whose body
  -- releases owned parameters before it applies closures (`ownedPrefix`), with no release and no
  -- partial application of its own (`ownedCalls`): the claim is
  -- `headerEntryClosureOwnedCallsRefines`, the call is `ClosureOwnedBodyReady.ofCheckCall`, and
  -- each callee among `others` is certified by `ClosureCasesReady` on the parameters that it
  -- releases. Per callee (`otherHeads`): its steps (with `cases` blocks in the arms of `cases`
  -- blocks, `nested`, and the leading releases of the arms of a final `cases` block that read no
  -- step, at any depth, `armReleases`), its body after them, the names of the
  -- parameters that it releases or that the applications of its owned head consume
  -- (`headConsumed`), the names of the locals that its applications consume in any arm
  -- (`headConsumed` at `all`) and the room of its owned head
  -- (`ownedRoom`). A callee whose body is a tree of `cases` blocks on tagged parameters
  -- (`otherPaths`, `pathsTree?`) has no steps there; it owns its tagged parameters and those that
  -- the tree releases (`pathsReleasedNames`), with the room of the tree (`pathsRoom`).
  let mut otherHeads : Array (Array ClosureStep × Expr × Array Name × Array Name × Nat) := #[]
  let mut otherPaths : Array (Option (PathsTree × Array Name)) := #[]
  if calls && inline?.isSome && ownedSteps.isEmpty && papNames.isEmpty then
    for other in others do
      let otherCode := mkApp (mkConst ``Closing.Input.code) other.input
      let (otherSteps, otherTail) ← releasesAfterApply context.header
        (← closureApplications context.header calleeNames otherCode (nested := true))
      -- A pap callee applies no closure: its steps are those of its head (`papHead?`), or its
      -- `cases` block as one step (`papCases?`).
      let (otherSteps, otherTail) ← if otherSteps.isEmpty && papCallees.contains other.name then
          match ← papHead? otherCode with
          | some head => pure head
          | none => pure ((← papCases? otherCode).getD (otherSteps, otherTail))
        else pure (otherSteps, otherTail)
      let otherSteps ← armReleases otherSteps
      let otherDeclaration := mkApp (mkConst ``Closing.Input.declaration) other.input
      let paths? ← if papCallees.contains other.name then pure none else
        try pathsTree? context.header calleeNames otherDeclaration otherCode
        catch _ => pure none
      otherPaths := otherPaths.push paths?
      if let some (tree, tagged) := paths? then
        otherHeads := otherHeads.push
          (#[], otherTail, ← pathsReleasedNames tagged tree, #[], ← pathsRoom tree)
        continue
      let head := ownedPrefix otherSteps
      let mut released : Array Name := #[]
      for objectId in headReleased head do
        let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
          | throwError "counted: a release of {objectId} in {other.name}"
        unless released.contains name do released := released.push name
      for objectId in ← headConsumed head do
        let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
          | throwError "counted: an application of {objectId} in {other.name}"
        unless released.contains name do released := released.push name
      let mut applied : Array Name := #[]
      for objectId in ← headConsumed otherSteps (all := true) do
        let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
          | throwError "counted: an application of {objectId} in {other.name}"
        unless applied.contains name do applied := applied.push name
      otherHeads := otherHeads.push (otherSteps, otherTail, released, applied, ← ownedRoom head)
  -- The functions that the steps `steps` partially apply (`ClosureStep.pap`), also in the arms of
  -- a `cases` block (`ClosureStep.branch`).
  let stepPaps (steps : Array ClosureStep) : List Name :=
    (steps.foldl (init := #[]) fun steps step => match step with
      | .branch _ _ _ _ arms => arms.foldl (fun steps arm => steps ++ arm.2.2.1) steps
      | step => steps.push step).toList.filterMap fun
      | .pap _ _ _ function => some function
      | _ => none
  -- A pap callee that partially applies with no owned head (`papCallsOnly`) is a callee of the
  -- owned calls as well, by `ClosureOwnedBodyReady.closure`.
  let papCallsOnly := !papCallees.isEmpty &&
    otherHeads.any fun (steps, _) => !(stepPaps steps).isEmpty
  let ownedCalls := papCallsOnly || otherPaths.any Option.isSome ||
    otherHeads.any fun (steps, _) => !(ownedPrefix steps).isEmpty
  -- The steps of the leaves of the trees of `otherPaths`.
  let pathsLeaves := otherPaths.foldl (init := #[]) fun leaves paths? =>
    leaves ++ (paths?.map (·.1.leaves)).getD #[]
  -- Whether `f` itself partially applies; with `ownedCalls`, the functions that the callees
  -- partially apply (`ClosureStep.pap`) are those of the claim, in order, without repetitions.
  let ownPaps := !papNames.isEmpty
  let papNames := if ownedCalls then
      let top := (otherHeads.toList.flatMap fun (steps, _) => steps.toList.filterMap fun
        | .pap _ _ _ function => some function
        | _ => none).eraseDups
      top ++ ((otherHeads.toList.flatMap fun (steps, _) => stepPaps steps).eraseDups.filter
        fun name => !top.contains name)
    else papNames
  let papsE ← mkListLit (mkConst ``Name) (papNames.map toExpr)
  let papsSome := !papNames.isEmpty
  -- With `ownedCalls`: the call (its declaration, the body after it, the callee, the locals that
  -- it passes to the parameters that the callee releases and its arguments). The caller keeps
  -- those locals, each a parameter of a constructor type or a closure (`constructorParam`,
  -- `closureParam`), or of any type when the applications of the callee consume the parameter it
  -- is passed to (as in `releasedParams`), with the room of the callee.
  let mut ownedCall : Option (Expr × Expr × Name × Array Expr × Expr) := none
  if ownedCalls then
    let #[.call declaration next function] := closureSteps
      | throwError "counted: {context.f} calls callees that release owned parameters and does \
          more than one call"
    let some index := others.findIdx? (·.name == function)
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let some (_, _, released, applied, otherRoom) := otherHeads[index]?
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let (``LetValue.fap, #[_, _, argumentsE, _]) := (← Body.kernelWhnf
        (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)).getAppFnArgs
      | throwError "counted: the call of {function} in {context.f} is not a full application"
    let arguments ← Body.listElements (← mkAppM ``Array.toList #[argumentsE])
    let some target := others[index]?
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let targetParams ← Body.listElements
      (← mkAppM ``Array.toList #[← mkAppM ``Signature.params
        #[← mkAppM ``Decl.toSignature #[mkApp (mkConst ``Closing.Input.declaration) target.input]]])
    let some type ← monoType? context.f | throwError "counted: {context.f} has no mono type"
    let mut passed : Array Expr := #[]
    for param in targetParams, argument in arguments do
      let paramName ←
        Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]])
      unless paramName.any released.contains do continue
      let (``Arg.fvar, #[_, fvarId]) := (← Body.kernelWhnf argument).getAppFnArgs
        | throwError "counted: {context.f} passes no local to a parameter that {function} \
            releases"
      let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)
        | throwError "counted: a local of {context.f} without a name"
      if keptNames.contains name then
        throwError "counted: {context.f} passes {name} twice to parameters that {function} \
          releases"
      let mut found := false
      for callerParam in params, i in [0:params.size] do
        let callerName ←
          Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[callerParam]])
        if callerName == some name then
          let some binderName ← Body.decodeName (← mkAppM ``Param.binderName #[callerParam])
            | throwError "counted: a parameter of {context.f} without a binder name"
          unless ← constructorParam type binderName (some (i, params.size)) do
            let closure := closureParam type binderName (some (i, params.size))
            unless closure || paramName.any applied.contains do
              throwError "counted: {context.f} passes its parameter {binderName}, which is not \
                of a constructor type, to {function}"
            if closure then closures := true
          found := true
      unless found do
        throwError "counted: {context.f} passes the local {name}, which is not a parameter, to \
          {function}"
      keptNames := keptNames.push name
      passed := passed.push fvarId
    room := otherRoom
    ownedCall := some (declaration, next, function, passed, argumentsE)
  let paramType := mkApp (mkConst ``Param) (mkConst ``Purity.impure)
  -- The predicate on parameters whose name is among `names`.
  let selecting (names : List Name) : MetaM Expr := do
    let namesE ← mkListLit (mkConst ``Name) (names.map toExpr)
    withLocalDeclD `param paramType fun param => do
      mkLambdaFVars #[param] (← mkAppM ``List.elem
        #[← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]], namesE])
  let keepE ← selecting keptNames.toList
  let taggedNames := (pathsHead.map (·.2.toList)).getD (casesHead.map (·.2)).toList
  let taggedE ← selecting taggedNames
  let sharedE ← selecting sharedNames.toList
  -- `closures` and its premise `closures = true → ∀ param, shared param = false` (by `rfl`: no
  -- parameter is shared when `closures` holds).
  let closuresE := toExpr closures
  let sharedClosuresType ← mkArrow (← mkEq closuresE (toExpr true))
    (← withLocalDeclD `param paramType fun param => do
      mkForallFVars #[param] (← mkEq (mkApp sharedE param).headBeta (toExpr false)))
  let sharedClosuresE ← Term.elabTermEnsuringType
    (← if closures then `(fun _ _ => rfl) else `(fun isTrue => nomatch isTrue))
    (some sharedClosuresType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let sharedClosuresE ← instantiateMVars sharedClosuresE
  let owned := !ownedSteps.isEmpty
  -- The claims whose body is certified by `ClosureCasesReady`.
  let ownedRoute := owned || ownedCalls || applyCases
  -- The premise `untagged : applies = true → ∀ param, tagged param = false` of the claim
  -- `headerEntryClosureCasesRefines` at `applies := applyCases`: by `rfl` at `applyCases` (no
  -- parameter is tagged then), else by `nomatch`.
  let untaggedType ← mkArrow (← mkEq (toExpr applyCases) (toExpr true))
    (← withLocalDeclD `param paramType fun param => do
      mkForallFVars #[param] (← mkEq (mkApp taggedE param).headBeta (toExpr false)))
  let untaggedE ← Term.elabTermEnsuringType
    (← if applyCases then `(fun _ _ => rfl) else `(fun isTrue => nomatch isTrue))
    (some untaggedType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let untaggedE ← instantiateMVars untaggedE
  if calls && (owned || ownPaps) then
    throwError "counted: {context.f} calls functions whose bodies apply closures and releases or \
      partially applies"
  -- The entry facts and body facts of the input at partial applications: those of the line
  -- route after partial applications (`context.papLine`) or of the line route.
  let (entryName, bodyName) := if context.papLine then
      (``Closing.Input.PapLineCalleeReady.toCalleeEntryReady,
        ``Closing.Input.PapLineCalleeReady.calleeBody)
    else
      (``Closing.Input.LineCalleeReady.toCalleeEntryReady,
        ``Closing.Input.LineCalleeReady.calleeBody)
  let entryE := mkApp2 (mkConst entryName) context.inputE readyE
  let calleeBodyE := mkApp2 (mkConst bodyName) context.inputE readyE
  -- The program of the claim, its `SameInput` instance, the base runtime and the projection
  -- identifiers: at the header, `Closing.Input.headerProgram`,
  -- `Closing.Input.sameInput_headerProgram`, `Closing.Input.headerRuntime` and the generated-main
  -- projection identifiers; else `Closing.Input.program`, `SameInput.refl`,
  -- `EndToEnd.dispatcher` and `EndToEnd.dispatcherIds`.
  let claimAt ← match inline? with
    | some (inlineName, _) =>
      let inlineE := mkConst inlineName
      pure #[mkApp2 (mkConst ``Closing.Input.headerProgram) context.inputE inlineE,
        mkApp2 (mkConst ``Closing.Input.sameInput_headerProgram) context.inputE inlineE,
        mkApp2 (mkConst ``Closing.Input.headerRuntime) context.inputE inlineE,
        ← mkProjection (mkConst
            ``CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
          `projection]
    | none =>
      let programE := mkApp (mkConst ``Closing.Input.program) context.inputE
      pure #[programE, mkApp (mkConst ``Closing.Input.SameInput.refl) programE,
        mkApp (mkConst ``EndToEnd.dispatcher) programE, mkConst ``EndToEnd.dispatcherIds]
  let claimAt := claimAt ++ #[linksE, linkedE, membersE, globalsE]
  let papClaim := (mkConst ``Closing.Input.CalleeEntryReady.entryClosurePapRefines,
    #[context.inputE, entryE, calleeBodyE] ++ claimAt ++ #[papsE])
  let lineClaim := (mkConst ``Closing.Input.LineCalleeReady.entryClosureCountedRefines,
    #[context.inputE, readyE] ++ claimAt)
  let calleesClaim := (mkConst ``Closing.Input.CalleeEntryReady.entryClosureCalleesRefines,
    #[context.inputE, entryE, calleeBodyE] ++ claimAt.extract 0 6 ++
      #[membersE, othersE, globalsE, papsE])
  let ownedCallsClaim :=
    (mkConst ``Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines,
      #[context.inputE, entryE, calleeBodyE, mkConst ((inline?.map (·.1)).getD .anonymous), linksE,
        linkedE, membersE, othersE, globalsE, keepE, taggedE, sharedE, mkNatLit room, closuresE,
        sharedClosuresE, papsE])
  let (claim, claimArguments) := if ownedCalls then ownedCallsClaim else if calls then
    calleesClaim else match inline? with
    | some (inlineName, _) =>
      if owned && papsSome then
        (mkConst ``Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines,
          #[context.inputE, entryE, calleeBodyE, mkConst inlineName, linksE, linkedE, membersE,
            globalsE, keepE, taggedE, sharedE, mkNatLit room, closuresE, sharedClosuresE, papsE])
      else if owned || applyCases then
        (mkConst ``Closing.Input.LineCalleeReady.headerEntryClosureCasesRefines,
          #[context.inputE, readyE, mkConst inlineName, linksE, linkedE, membersE, globalsE, keepE,
            taggedE, sharedE, mkNatLit room, closuresE, sharedClosuresE, toExpr applyCases,
            untaggedE])
      else if papsSome then papClaim
      else lineClaim
    | none => if papsSome then papClaim else lineClaim
  let statement ← Meta.instantiateForall (← inferType claim) claimArguments
  let cases := casesHead.isSome
  -- A closure application in an owned head (`headApplies`) asks the premise `keeps`:
  -- `ApplicationsKeepReady (MatchedApplyClosure call)`, a binder of the theorems after `call`;
  -- and `ApplicationsKeepCounts (MatchedApplyClosure call)` with it when an increment follows one
  -- (`incrementAfterApply`).
  let ownedHeads := (pathsHead.map (·.1.leaves.map ownedPrefix)).getD #[ownedSteps]
  let keepsNeeded := if ownedCalls then
      otherHeads.any (fun (steps, _) => headApplies (ownedPrefix steps)) ||
        pathsLeaves.any fun steps => headApplies (ownedPrefix steps)
    else owned && ownedHeads.any headApplies || applyCases
  let roomsNeeded := if ownedCalls then
      otherHeads.any (fun (steps, _) => incrementAfterApply false (ownedPrefix steps).toList) ||
        pathsLeaves.any fun steps => incrementAfterApply false (ownedPrefix steps).toList
    else owned && ownedHeads.any (incrementAfterApply false ·.toList) ||
      applyCases && armsRoom > 0
  forallBoundedTelescope statement
      (some (if calls then 12 else if owned && papsSome then 11
        else if owned || papsSome || applyCases then 10 else 9))
      fun premises conclusion => withKeeps keepsNeeded roomsNeeded premises[0]! fun keeps? =>
        withApplyCases applyCases premises[0]! fun applyPremises => do
    -- With callees that apply closures, `closureCallees` and `unlinked` come before `notExtern`;
    -- with `ownedCalls`, `unlinked` alone.
    let offset := if ownedCalls then 1 else if calls then 2 else 0
    let #[call, code, callees, reads, results, memberCallees] := premises.extract 0 6
      | throwError "counted: unexpected statement of {claim}"
    let (some notExtern, some nodup) := (premises[6 + offset]?, premises[7 + offset]?)
      | throwError "counted: unexpected statement of {claim}"
    let bodyReadyPremise := premises.back!
    let bodyReadyFull ← inferType bodyReadyPremise
    -- Of an owned head without a closure application before the `cases` part, the premise
    -- `ClosureCasesReadyWith … false …` of `headerEntryClosureCasesRefines`, as its abbreviation
    -- `ClosureCasesReady`.
    let bodyReadyFull :=
      if bodyReadyFull.isAppOfArity ``ClosureCasesReadyWith 24 && !applyCases then
        mkAppN (mkConst ``ClosureCasesReady)
          (bodyReadyFull.getAppArgs.extract 0 16 ++ bodyReadyFull.getAppArgs.extract 17 24)
      else bodyReadyFull
    -- With `ownedCalls`, the premise is an implication from the closed calls of the module as
    -- `ClosureOwnedCallsRefine` (`refinesType`) to `ClosureCasesReady` of the body.
    let (refinesType, bodyReadyType) ← if ownedCalls then
        match bodyReadyFull with
        | .forallE _ domain body _ =>
          if body.hasLooseBVars then throwError "counted: unexpected statement of {claim}"
          pure (domain, body)
        | _ => throwError "counted: unexpected statement of {claim}"
      else pure (bodyReadyFull, bodyReadyFull)
    unless bodyReadyType.isAppOfArity ``ClosureBodyReady 18 && !ownedRoute ||
        bodyReadyType.isAppOfArity ``ClosureCasesReady 23 && ownedRoute && !applyCases ||
        bodyReadyType.isAppOfArity ``ClosureCasesReadyWith 24 && applyCases do
      throwError "counted: unexpected statement of {claim}"
    -- At `applyCases`, `ClosureCasesReadyWith … true …` read without its argument `applies`, as
    -- the arguments of `ClosureCasesReady` below.
    let bodyReadyType := if applyCases then
        mkAppN (mkConst ``ClosureCasesReady)
          (bodyReadyType.getAppArgs.extract 0 16 ++ bodyReadyType.getAppArgs.extract 17 24)
      else bodyReadyType
    let parameters := bodyReadyType.getAppArgs.extract 0 15
    let certificateE := parameters[7]!
    let programE := parameters[8]!
    let runtimeE := parameters[9]!
    let idsE := parameters[10]!
    let moduleDeclarations := parameters[11]!
    let primitivesE := parameters[12]!
    let functionsE := parameters[13]!
    let calleeE := parameters[14]!
    -- the parameters of `ClosureOwnedBodyReady`: those above and `paps`; of `ClosureBodyReady`
    -- also the claim's map of closure callees (on the owned route the map that maps no name)
    let closureParameters := parameters.push papsE
    -- the parameters of `ClosureCasesReadyWith`: those of `ClosureOwnedBodyReady` and whether a
    -- closure application comes before the `cases` part (`applyCases`)
    let casesParameters := closureParameters.push (toExpr applyCases)
    let bodyParameters := closureParameters.push <| if ownedRoute then .lam `_ (mkConst ``Name)
      (mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Function)) .default
      else bodyReadyType.getAppArgs[16]!
    let profileE ← match built? with
      | some built =>
        mkAppM ``BodyProfile.closureHeader #[certificateE, ← mkListLit (mkConst ``String) [],
          built, globalsE, mkApp (mkConst ``MatchedApplyClosure) call]
      | none =>
        pure (mkApp3 (mkConst ``BodyProfile.closureApplication) programE globalsE
          (mkApp (mkConst ``MatchedApplyClosure) call))
    -- The profile of the partial applications: at the header, the one with the closure facts.
    let papProfileE ← match built? with
      | some built =>
        mkAppM ``BodyProfile.closurePapHeader #[certificateE, ← mkListLit (mkConst ``String) [],
          built, globalsE, mkApp (mkConst ``MatchedApplyClosure) call]
      | none => pure profileE
    -- The texts of the runtime, profile and program at the header or not.
    let profileText := if built?.isSome then "BodyProfile.closureHeader"
      else "BodyProfile.closureApplication"
    let runtimeText := if built?.isSome then
        "`ClosureApplicationRuntimeLayer.extend` of `Closing.Input.headerRuntime` at the \
          inline-closure header"
      else "`ClosureApplicationRuntimeLayer.extend` of `EndToEnd.dispatcher`"
    let programText := if built?.isSome then "`Closing.Input.headerProgram`"
      else "the program"
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none, certificateE]
    -- One call target per member, then the header targets.
    let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
        (memberTargetsOf programE ++ context.headerTargets programE functionsE namesNodupE))
    let targetNames := members.map (fun member => some member.name) ++ context.headerNames
    -- `CalleeBodyReadyAt … true` of a body over a generated callee, by one kernel evaluation of
    -- `BodyModule.validateAt` on the witness of the search; the proof and the witness.
    let readyAt (callee body : Expr) (bodyName : Name) : TermElabM (Expr × Expr × String) := do
      let search : Body.SearchContext :=
        { profile := profileE, module := moduleE, P := moduleDeclarations, callee,
          targetNames, checkNodes := false, counted := true }
      let (witness, holes) ← (Body.search search body).run #[]
      unless holes.isEmpty do
        throwError "counted: the witness {Body.witnessFormat witness} of {bodyName} has holes"
      let witnessE ← Body.witnessExpr witness
      let valid ← mkAppM ``BodyModule.validateAt
        #[profileE, moduleE, moduleDeclarations, callee, mkConst ``Bool.true, witnessE, body]
      let validEq ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        (← mkEq valid (mkConst ``Bool.true))
      let type ← mkAppM ``CalleeBodyReadyAt
        #[certificateE, programE, runtimeE, idsE, moduleDeclarations, primitivesE, functionsE,
          callee, mkConst ``Bool.true,
          (← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []), body]
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId! ``BodyModule.validateAt_sound #[validEq]
      return (type, ← instantiateMVars goal, toString (Body.witnessFormat witness))
    -- The body theorem of each member, and the premise `memberCallees` from them:
    -- `⟨callee, rfl, rfl, lookup, bodyReady call⟩` for each member, at the statement.
    let memberCalleesType ← inferType memberCallees
    let .forallE memberName memberType (.forallE _ _ calleeType _) _ := memberCalleesType
      | throwError "counted: unexpected statement {memberCalleesType}"
    if calleeType.hasLooseBVar 0 then
      throwError "counted: unexpected statement {memberCalleesType}"
    let p := Expr.lam memberName memberType (calleeType.lowerLooseBVars 1 1) .default
    let reflOf (equation : Expr) : MetaM Expr := do
      let some (sort, _, right) := equation.eq?
        | throwError "counted: unexpected statement {memberCalleesType}"
      return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right
    let mut theorems : Array (Name × Nat) := memberCosts
    let mut calleeProofs : List (Expr × Expr) := []
    for member in members do
      let memberCalleeE ← Module.generatedCalleeE true member.input member.ready programE
        runtimeE
      let (type, value, witnessText) ← readyAt memberCalleeE
        (mkApp (mkConst ``Closing.Input.code) member.input) member.name
      let heartbeats ← hooks.addTheorem member.bodyReady (← mkForallFVars #[call] type)
        (← mkLambdaFVars #[call] value)
        s!"The body of `{member.name}`, a member of the module of `{context.f}`, whose body \
          applies closure parameters, is certified over the generated callee of its readiness with \
          counts (`CalleeBodyReadyAt … true`), for the runtime \
          {runtimeText} of {programText} of \
          `{context.f}`, the module of the declarations `{ns ++ `callee}`s, the function map \
          `Closing.moduleLinkedFunctions` and the top-half primitives with the closure \
          applications `MatchedApplyClosure call`, for every call relation `call`: one kernel \
          evaluation of `BodyModule.validateAt` at `counted = true` under the profile \
          `{profileText}` on the witness `{witnessText}` \
          (`BodyModule.validateAt_sound`)."
      theorems := theorems.push (member.bodyReady, heartbeats)
      let .app (.app (.const ``Exists levels) generatedType) exists_ :=
          (mkApp p member.input).headBeta
        | throwError "counted: unexpected statement {memberCalleesType}"
      let body := exists_.beta #[memberCalleeE]
      let some (declarationEq, rest) := body.and?
        | throwError "counted: unexpected statement {memberCalleesType}"
      let some (contextEq, rest') := rest.and?
        | throwError "counted: unexpected statement {memberCalleesType}"
      let some (lookupType, readyType) := rest'.and?
        | throwError "counted: unexpected statement {memberCalleesType}"
      let proof := mkApp4 (mkConst ``And.intro) declarationEq rest (← reflOf declarationEq)
        (mkApp4 (mkConst ``And.intro) contextEq rest' (← reflOf contextEq)
          (mkApp4 (mkConst ``And.intro) lookupType readyType (Module.lookupOf member)
            (mkApp (mkConst member.bodyReady) call)))
      calleeProofs := calleeProofs ++
        [(member.input, mkApp4 (mkConst ``Exists.intro levels) generatedType exists_
          memberCalleeE proof)]
    let memberCalleesProof ← Module.forallMem inputType p calleeProofs
    let notExternProof ← mkDecideProof (← inferType notExtern)
    let nodupProof ← mkDecideProof (← inferType nodup)
    -- The proof of `ClosureBodyReady` of the body of `name` over the generated callee `calleeE`
    -- before the steps `steps`, from the proof `base` of the body after them.
    let foldStepsAt (calleeE : Expr) (name : Name) (steps : Array ClosureStep) (base : Expr) :
        TermElabM Expr := do
      let bodyParameters := bodyParameters.set! 14 calleeE
      let mut proof := base
      for step in steps.reverse do
        match step with
        | .apply declaration next closure arguments size =>
          proof ← applicationReady bodyParameters declaration next closure arguments size proof
            built?
        | .natural declaration next literal =>
          proof ← naturalReady bodyParameters globalsE declaration next literal proof built?
        | .box declaration next sourceType valueId =>
          proof ← boxReady bodyParameters programE declaration next sourceType valueId proof
            built?
        | .constructor declaration next info arguments =>
          proof ← constructorReady bodyParameters programE declaration next info arguments proof
            built?
        | .scalarSet objectId valueId wordIndex offset type next =>
          proof ← scalarSetReady bodyParameters programE objectId valueId wordIndex offset type
            next proof built?
        | .increment objectId count check next =>
          proof ← incrementReady bodyParameters programE objectId count check next proof built?
        | .projection declaration next =>
          let some built := built?
            | throwError "counted: a projection at the head of {name} off the header"
          proof ← projectionReady bodyParameters certificateE built declaration next proof
        | .decrement .. => throwError "counted: a release after the last release of {name}"
        | .boxedScalar declaration next index valueShape =>
          proof ← boxedScalarReady bodyParameters globalsE declaration next index valueShape
            proof built?
        | .branch .. => throwError "counted: a case block before an application of {name}"
        | .pap declaration next value function =>
          -- at the input of `f`, or of the pap callee `name` among `others`
          let some inputE := if name == context.f then some context.inputE else
              if papCallees.contains name then
                (others.find? fun (other : Module.Member) => other.name == name).map
                  fun (other : Module.Member) => other.input
              else none
            | throwError "counted: a partial application in {name}, whose body applies closures"
          proof ← papReady bodyParameters inputE papProfileE declaration next value
            papNames function proof
        | .unbox declaration next valueId scalar =>
          let some built := built?
            | throwError "counted: an unbox at the head of {name} off the header"
          proof ← unboxReady bodyParameters certificateE built declaration next valueId scalar
            proof
        | .scalarLiteral declaration next literal =>
          proof ← scalarLiteralReady bodyParameters globalsE declaration next literal proof
        | .call .. => throwError "counted: a call before the last step of {name}"
      return proof
    -- `ClosureBodyReady.counted` of a body of `name` over the generated callee `calleeE`, by one
    -- kernel evaluation of `BodyModule.validateAt`.
    let countedReadyAt (calleeE : Expr) (name : Name) (body : Expr) :
        TermElabM (Expr × String) := do
      let (_, bodyProof, text) ← readyAt calleeE body name
      return (mkAppN (mkConst ``ClosureBodyReady.counted)
        (bodyParameters.set! 14 calleeE ++ #[mkConst ``Bool.true, body, bodyProof]), text)
    -- The module of one call target per callee among `others` over the closure map of the claim,
    -- and the runtime header of the profile.
    let closuresE := bodyParameters[16]!
    let othersModuleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE closuresE
      (← mkListLit (mkApp2 (mkConst ``CallTarget) programE closuresE)
        ((← Module.memberTargets others closuresE namesNodupE) programE))
    let profileType ← whnfR (← inferType profileE)
    unless profileType.isAppOfArity ``BodyProfile 5 do
      throwError "counted: unexpected profile {profileType}"
    let headerE := profileType.getAppArgs[3]!
    -- `e = right` by `Eq.refl right`, checked by the kernel.
    let reflProof (equation : Expr) : MetaM Expr := do
      let some (sort, _, right) := equation.eq?
        | throwError "counted: unexpected equation {equation}"
      mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right) equation
    -- The predicate `p` of a premise `∀ x ∈ l, p x`.
    let memberPredicate (type : Expr) : MetaM Expr := do
      let .forallE name domain (.forallE _ _ body _) _ := type
        | throwError "counted: unexpected premise {type}"
      if body.hasLooseBVar 0 then throwError "counted: unexpected premise {type}"
      return .lam name domain (body.lowerLooseBVars 1 1) .default
    -- A `cases` block: the constructor application `block` (`ClosureBodyReady.scalarIf`,
    -- `ClosureOwnedBodyReady.scalarIf` or `ClosureCasesReadyWith.objectCases`, at its parameters,
    -- indices and block) with its `count` premises: the equations before the last two by
    -- `Eq.refl`, the join points of the arms by `Eq.refl` and the proofs `armProofs` of the arms.
    let casesReady (block : Expr) (count : Nat) (armProofs : List (Expr × Expr)) :
        TermElabM Expr := do
      let premiseTypes ← forallBoundedTelescope (← inferType block) (some count)
        fun premises _ => premises.mapM fun premise => Meta.inferType premise
      let some armsType := premiseTypes.back?
        | throwError "counted: unexpected statement of {block}"
      let some joinsType := premiseTypes[count - 2]?
        | throwError "counted: unexpected statement of {block}"
      let alternativeType := joinsType.bindingDomain!
      let joins ← memberPredicate joinsType
      let joinsProofs ← armProofs.mapM fun (alternative, _) => do
        return (alternative, ← reflProof (mkApp joins alternative).headBeta)
      return mkAppN block
        ((← (premiseTypes.extract 0 (count - 2)).mapM fun equation => reflProof equation) ++
          #[← Module.forallMem alternativeType joins joinsProofs,
            ← Module.forallMem alternativeType (← memberPredicate armsType) armProofs])
    -- A `cases` block: the constructor `constructor` (`ClosureBodyReady.scalarIf` or
    -- `ClosureOwnedBodyReady.scalarIf`, after its default last index `ownedAfterDefault` and the
    -- indices `extra`) on the C `if` route,
    -- `ClosureOwnedBodyReady.scalarSwitch` for the latter on the C `switch` route, with the
    -- discriminant type and the route by `Eq.refl` (`casesReady`).
    let scalarIfReady (parameters : Array Expr) (constructor : Name) (extra : Array Expr)
        (typeName resultType discriminant alternatives : Expr) (armProofs : List (Expr × Expr)) :
        TermElabM Expr := do
      let parameters ← if constructor == ``ClosureOwnedBodyReady.scalarIf then
        pure (parameters.push (← ownedAfterDefault)) else pure parameters
      let constructor ← if ← Body.kernelTrue
          (mkApp (mkConst ``EmitC.SemanticBridge.caseAlternativesUseSwitch) alternatives) then
        if constructor == ``ClosureOwnedBodyReady.scalarIf then
          pure ``ClosureOwnedBodyReady.scalarSwitch
        else throwError "counted: a case block on the C switch route without a release"
      else pure constructor
      casesReady (mkAppN (mkConst constructor)
        (parameters ++ extra ++ #[typeName, resultType, discriminant, alternatives])) 4
        armProofs
    -- A head `cases` block on a parameter of object type: `ClosureCasesReadyWith.objectCases` at
    -- the parameters `parameters` and `false`, after the indices `extra`, at the tagged locals
    -- `tagged` and the shared ones `shared`, with the discriminant among the tagged locals by
    -- `memberProof`, the object-tag layer of the header and its object type by `Eq.refl`
    -- (`casesReady`). Each arm is `ClosureCasesReadyWith.owned` of the proof `armProofs` of its
    -- body after its shared releases (`arms`), under one `ClosureCasesReadyWith.decrementShared`
    -- per release, at the decrement declarations of the header, its local among the shared locals
    -- before it (`List.erase`) by `memberProof`.
    let objectCasesReadyAt (parameters : Array Expr) (tagged shared : Expr)
        (arms : Array (Array (Expr × Expr × Expr) × Expr)) (extra : Array Expr)
        (typeName resultType discriminant alternatives : Expr) (armProofs : List (Expr × Expr)) :
        TermElabM Expr := do
      let some member ← memberProof discriminant tagged
        | throwError "counted: the discriminant of the head case block is not tagged"
      let some built := built? | throwError "counted: an object case block off the header"
      let includes ← closureDataIncludes (← Term.exprToSyntax programE) true
      let builtS ← Term.exprToSyntax built
      let layerS ← `(CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header
        $(← Term.exprToSyntax certificateE) [] $builtS ($includes).isScalar)
      let layer ← Term.elabTermEnsuringType layerS
        (mkApp2 (mkConst ``ObjectTagLayer) programE runtimeE)
      Term.synthesizeSyntheticMVarsNoPostponing
      let mut casesProofs := #[]
      for (alternative, armProof) in armProofs, (releases, armCode) in arms do
        let mut before := #[]
        let mut after := shared
        for (objectId, _, _) in releases do
          before := before.push after
          after ← mkAppM ``List.erase #[after, objectId]
        let mut proof := mkAppN (mkConst ``ClosureCasesReadyWith.owned)
          (parameters.push (mkConst ``Bool.false) ++ extra ++ #[tagged, after, armCode, armProof])
        for (objectId, check, next) in releases.reverse, sharedBefore in before.reverse do
          proof ← letReady ``ClosureCasesReadyWith.decrementShared
            (parameters.push (mkConst ``Bool.false))
            (extra ++ #[tagged, sharedBefore, objectId, check, next])
            #[← `(⟨fun step => step, fun step => step⟩),
              ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
              ← `(($includes).refCount)]
            #[fun _ => do
              let some member ← memberProof objectId sharedBefore
                | throwError "counted: the released local {objectId} is not shared"
              return member] proof
        casesProofs := casesProofs.push (alternative, proof)
      casesReady (mkAppN (mkConst ``ClosureCasesReadyWith.objectCases)
        (parameters.push (mkConst ``Bool.false) ++ extra ++ #[tagged, shared, discriminant,
          typeName, resultType, alternatives, member, ← instantiateMVars layer])) 3
        casesProofs.toList
    -- The witness texts of the bodies after the steps.
    let texts ← IO.mkRef (#[] : Array String)
    -- `ClosureBodyReady.ofCheckCall` of a call `let y := g ys` (`declaration`, before `next`) of
    -- the callee `function` among `others` in the body of `name` over the generated callee
    -- `calleeE`: the call check of `othersModuleE` at the target of `function` and the ordinary
    -- call mode of `function` by `Eq.refl`, checked by the kernel, and `next` by one kernel
    -- evaluation of `BodyModule.validateAt`.
    let callReady (calleeE : Expr) (name : Name) (declaration next : Expr) (function : Name) :
        TermElabM Expr := do
      let some index := others.findIdx? (·.name == function)
        | throwError "counted: {name} calls {function}, which is not a callee of the module"
      let checkedE ← mkAppM ``BodyModule.checkCall
        #[profileE, othersModuleE, moduleDeclarations, calleeE, mkNatLit index, declaration, next]
      let ordinaryE := mkApp2 (mkConst ``ordinaryCall)
        (mkApp3 (mkConst ``GeneratedCallee.directContext) programE runtimeE calleeE)
        (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
      unless ← Body.kernelTrue checkedE do
        throwError "counted: the call of {function} in {name} fails the call check"
      unless ← Body.kernelTrue ordinaryE do
        throwError "counted: the call of {function} in {name} is not an ordinary call"
      let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let (_, nextProof, text) ← readyAt calleeE next name
      texts.modify (·.push text)
      return mkAppN (mkConst ``ClosureBodyReady.ofCheckCall)
        (bodyParameters.set! 14 calleeE ++ #[headerE, profileE, othersModuleE, mkNatLit index,
          declaration, next, mkConst ``Bool.true,
          ← mkExpectedTypeHint trueE (← mkEq checkedE (mkConst ``Bool.true)),
          ← mkExpectedTypeHint trueE (← mkEq ordinaryE (mkConst ``Bool.true)), nextProof])
    -- `ClosureBodyReady` of the steps `armSteps` and the body `armTail` after them in the body of
    -- `name` over `calleeE`; steps that end with a call (`ClosureStep.call`) by `callReady`.
    let armReadyAt (calleeE : Expr) (name : Name) (armSteps : Array ClosureStep)
        (armTail : Expr) : TermElabM Expr := do
      if let some (.call declaration next function) := armSteps.back? then
        return ← foldStepsAt calleeE name armSteps.pop
          (← callReady calleeE name declaration next function)
      let (armBase, text) ← countedReadyAt calleeE name armTail
      texts.modify (·.push text)
      foldStepsAt calleeE name armSteps armBase
    let armReady := armReadyAt calleeE context.f
    -- `ClosureBodyReady` of the steps `steps` and the body `stepsTail` after them in the body of
    -- `name` over `calleeE`; a `cases` block after them (`ClosureStep.branch`) is
    -- `ClosureBodyReady.scalarIf` over its arms.
    let stepsReadyAt (calleeE : Expr) (name : Name) (steps : Array ClosureStep)
        (stepsTail : Expr) : TermElabM Expr := do
      match steps.back? with
      | some (.branch typeName resultType discriminant alternatives arms) =>
        let mut armProofs : List (Expr × Expr) := []
        for (alternative, _, armSteps, armTail) in arms do
          armProofs := armProofs ++ [(alternative, ← armReadyAt calleeE name armSteps armTail)]
        foldStepsAt calleeE name steps.pop (← scalarIfReady (bodyParameters.set! 14 calleeE)
          ``ClosureBodyReady.scalarIf #[] typeName resultType discriminant alternatives armProofs)
      | _ => armReadyAt calleeE name steps stepsTail
    -- `ClosureBodyReady` of the steps after the owned head and the body after them.
    let closureReady : TermElabM Expr := stepsReadyAt calleeE context.f closureSteps tail
    let (armCount, ownedBranch) := match applications.back? with
      | some (.branch _ _ _ _ arms) => (arms.size, !closureSteps.any fun
        | .branch .. => true
        | _ => false)
      | _ => (0, false)
    -- With `ownedCalls`, the proof of the body after the call, by one kernel evaluation of
    -- `BodyModule.validateAt` (`readyAt`); the proof of the body is made with the callees'.
    let ownedCallNext ← match ownedCall with
      | some (_, next, _, _, _) => do
        let (_, nextProof, text) ← readyAt calleeE next context.f
        texts.modify (·.push text)
        pure (some nextProof)
      | none => pure none
    let proof ← if ownedCalls then pure (mkConst ``True.intro) else
      match owned, built?, applyHead?, keeps?, applyPremises, pathsHead with
      | _, some built, some (application, branch), some keeps,
          #[keepsUnreached, returnsConstructors], _ => do
        -- The head increments (`ClosureCasesReadyWith.increment`, `casesStepsReady`), then the
        -- closure application and the `cases` block on its result
        -- (`ClosureCasesReadyWith.applyCases`, `applyCasesReady`).
        let arguments := bodyReadyType.getAppArgs
        let (proof, applyRoom) ← casesStepsReady casesParameters programE certificateE built
          arguments[16]! arguments[17]! arguments[19]! arguments[20]! applyIncrements
          fun owned borrowed shared => applyCasesReady closureParameters casesParameters
            programE certificateE built globalsE owned borrowed arguments[19]! shared keeps
              keepsUnreached returnsConstructors application branch armReady
        unless applyRoom == room do
          throwError "counted: the room {applyRoom} of the head of {context.f} is not {room}"
        pure proof
      | true, some built, _, _, _, some (tree, _) => do
        -- A tree of blocks: `pathsReady` at the tagged locals.
        let arguments := bodyReadyType.getAppArgs
        pathsReady closureParameters programE certificateE built globalsE keeps? arguments[19]!
          room (← objectTagLayer programE runtimeE certificateE built) casesReady
          (stepsReadyAt calleeE context.f) armReady
          (scalarIfReady closureParameters ``ClosureOwnedBodyReady.scalarIf) arguments[16]!
          arguments[17]! tree
      | true, some built, _, _, _, none => do
        let arguments := bodyReadyType.getAppArgs
        let (proof, _) ← ownedReady closureParameters programE certificateE built arguments[16]!
          arguments[17]! globalsE keeps? ownedSteps closureReady armReady
          -- The head `cases` block of `f`, at its tagged and shared locals and the arms of
          -- `sharedArms`.
          (if cases then
            objectCasesReadyAt closureParameters arguments[19]! arguments[20]! sharedArms
          else scalarIfReady closureParameters ``ClosureOwnedBodyReady.scalarIf)
        -- `ClosureCasesReadyWith.owned` of the owned head, or the head `cases` block itself.
        pure (if cases then proof else mkAppN (mkConst ``ClosureCasesReadyWith.owned)
          (casesParameters ++ (arguments.extract 16 22).push proof))
      | _, _, _, _, _, _ => closureReady
    let witnessText := "` and `".intercalate (← texts.get).toList
    -- A premise `∀ {f}, f ∈ [] → …` on the partially applied functions, at none.
    let noPaps (type : Expr) : TermElabM Expr := do
      let proof ← Term.elabTermEnsuringType (← `(fun mem => nomatch mem)) type
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    -- The body theorem of each callee among `others`, whose body applies closures, and the
    -- premises `closureCallees` (`⟨callee, rfl, rfl, lookup, bodyReady call, pointers⟩` for each,
    -- at the statement), `unlinked` (`rfl` for each) and the empty `pointers` of `f`.
    let mut callsProofs : Array Expr := #[]
    if calls && !ownedCalls then
      let (some closureCallees, some unlinked, some fPointers) :=
          (premises[6]?, premises[7]?, premises[10]?)
        | throwError "counted: unexpected statement of {claim}"
      let closureType ← inferType closureCallees
      let .forallE otherName otherType (.forallE _ _ otherCalleeType _) _ := closureType
        | throwError "counted: unexpected statement {closureType}"
      if otherCalleeType.hasLooseBVar 0 then
        throwError "counted: unexpected statement {closureType}"
      let q := Expr.lam otherName otherType (otherCalleeType.lowerLooseBVars 1 1) .default
      let unlinkedType ← inferType unlinked
      let .forallE linkName linkType (.forallE _ _ lookupNone _) _ := unlinkedType
        | throwError "counted: unexpected statement {unlinkedType}"
      if lookupNone.hasLooseBVar 0 then
        throwError "counted: unexpected statement {unlinkedType}"
      let r := Expr.lam linkName linkType (lookupNone.lowerLooseBVars 1 1) .default
      let mut otherProofs : List (Expr × Expr) := []
      let mut unlinkedProofs : List (Expr × Expr) := []
      for other in others do
        let otherCalleeE ← Module.generatedCalleeE true other.input other.ready programE
          runtimeE
        let otherCode := mkApp (mkConst ``Closing.Input.code) other.input
        let (otherSteps, otherTail) ← closureApplications context.header calleeNames otherCode
        if otherSteps.isEmpty then
          throwError "counted: the body of {other.name} does not start with closure applications"
        let start := (← texts.get).size
        let value ← stepsReadyAt otherCalleeE other.name otherSteps otherTail
        let otherText := "` and `".intercalate ((← texts.get).extract start).toList
        let type := mkAppN bodyReadyType.getAppFn
          ((bodyParameters.set! 14 otherCalleeE).push otherCode)
        let heartbeats ← hooks.addTheorem other.bodyReady (← mkForallFVars #[call] type)
          (← mkLambdaFVars #[call] value)
          s!"The body of `{other.name}`, a callee of `{context.f}` whose body applies closures, \
            is certified by `ClosureBodyReady` over the generated callee of its readiness, for \
            the runtime {runtimeText} of {programText}, the module of the declarations \
            `{ns ++ `callee}`s, the function map `Closing.moduleLinkedFunctions` of the members \
            whose bodies apply no closures, the closure map `Closing.moduleFunctions` of the \
            callees whose bodies apply closures and the top-half primitives with the closure \
            applications `MatchedApplyClosure call`, for every call relation `call`: its \
            {otherSteps.size} step(s) as for `{context.f}`, then one kernel evaluation of \
            `BodyModule.validateAt` at `counted = true` under the profile `{profileText}` on \
            the witness `{otherText}` (`BodyModule.validateAt_sound`)."
        theorems := theorems.push (other.bodyReady, heartbeats)
        let .app (.app (.const ``Exists levels) generatedType) exists_ :=
            (mkApp q other.input).headBeta
          | throwError "counted: unexpected statement {closureType}"
        let some (declarationEq, rest) := (exists_.beta #[otherCalleeE]).and?
          | throwError "counted: unexpected statement {closureType}"
        let some (contextEq, rest') := rest.and?
          | throwError "counted: unexpected statement {closureType}"
        let some (lookupType, rest'') := rest'.and?
          | throwError "counted: unexpected statement {closureType}"
        let some (readyType, pointersType) := rest''.and?
          | throwError "counted: unexpected statement {closureType}"
        let proof := mkApp4 (mkConst ``And.intro) declarationEq rest (← reflOf declarationEq)
          (mkApp4 (mkConst ``And.intro) contextEq rest' (← reflOf contextEq)
            (mkApp4 (mkConst ``And.intro) lookupType rest'' (Module.lookupOf other)
              (mkApp4 (mkConst ``And.intro) readyType pointersType
                (mkApp (mkConst other.bodyReady) call) (← noPaps pointersType))))
        otherProofs := otherProofs ++
          [(other.input, mkApp4 (mkConst ``Exists.intro levels) generatedType exists_
            otherCalleeE proof)]
        unlinkedProofs := unlinkedProofs ++
          [(other.input, ← reflOf (mkApp r other.input).headBeta)]
      callsProofs := #[← Module.forallMem inputType q otherProofs,
        ← Module.forallMem inputType r unlinkedProofs, ← noPaps (← inferType fPointers)]
    -- With `ownedCalls`: the body theorem of each callee among `others`, `ClosureCasesReady` on the
    -- parameters that it releases (`ClosureCasesReadyWith.owned` of `ownedReady` of its owned head,
    -- or of `ClosureOwnedBodyReady.closure` without one), the premises `unlinked` (`rfl` for each)
    -- and the empty `pointers` of `f`, and the proof of the body of `f`: under the premise
    -- `refines`, `ClosureCasesReadyWith.owned` of `ClosureOwnedBodyReady.ofCheckCall` of its call,
    -- with the call check over the closure map `Closing.moduleFunctions` of `others` and the
    -- ordinary call mode by `Eq.refl`, the callee's membership in the module by
    -- `List.mem_map_of_mem`, the distinct names of the passed locals, their room and the callee's
    -- parameter names by `decide`, the passed locals among the owned ones by `memberProof`, and
    -- the remaining equations by `Eq.refl`, all checked by the kernel.
    let mut ownedCallProof : Option Expr := none
    if ownedCalls then
      let (some unlinked, some fPointers) := (premises[6]?, premises[10]?)
        | throwError "counted: unexpected statement of {claim}"
      let some built := built? | throwError "counted: a call of an owned callee off the header"
      let unlinkedType ← inferType unlinked
      let .forallE linkName linkType (.forallE _ _ lookupNone _) _ := unlinkedType
        | throwError "counted: unexpected statement {unlinkedType}"
      if lookupNone.hasLooseBVar 0 then
        throwError "counted: unexpected statement {unlinkedType}"
      let r := Expr.lam linkName linkType (lookupNone.lowerLooseBVars 1 1) .default
      let nilE ← mkListLit (mkConst ``FVarId) []
      -- A callee over `calleeE` of body `code` whose steps are one `cases` block that releases,
      -- with or without partial applications in the module, whose alternatives all name
      -- constructors within the limits (`ctorAltsCheck`, by the kernel) and whose discriminant is
      -- among its tagged locals `discriminantTagged` (a parameter of object type, by
      -- `memberProof`): the block (the kernel's head normal form of `code`), those tagged locals
      -- and its arms with no shared release; `none` for any other callee.
      let casesCallee? (calleeE code : Expr) (steps : Array ClosureStep) :
          TermElabM (Option (Expr × Expr × Array (Array (Expr × Expr × Expr) × Expr))) := do
        let #[.branch _ _ discriminant alternatives arms] := steps | return none
        unless (ownedPrefix steps).size == 1 do return none
        let (``Code.cases, #[_, casesE]) := (← Body.kernelWhnf code).getAppFnArgs | return none
        unless ← Body.kernelTrue (mkApp (mkConst ``ctorAltsCheck) alternatives) do return none
        let calleeS ← Term.exprToSyntax calleeE
        let casesS ← Term.exprToSyntax casesE
        let taggedT ← Term.elabTerm (← `(((($calleeS).declaration.params.toList.filter
          (discriminantTagged ($casesS).discr)).map Lean.Compiler.LCNF.Param.fvarId))) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let taggedT ← instantiateMVars taggedT
        let some _ ← memberProof discriminant taggedT | return none
        return some (casesE, taggedT, arms.map fun (_, armCode, _, _) => (#[], armCode))
      let mut calleeCases :
          Array (Option (Expr × Expr × Array (Array (Expr × Expr × Expr) × Expr))) := #[]
      let mut unlinkedProofs : List (Expr × Expr) := []
      for other in others, (otherSteps, otherTail, released, _, otherRoom) in otherHeads,
          paths? in otherPaths do
        let otherCalleeE ← calleeOf other programE runtimeE
        let otherCode := mkApp (mkConst ``Closing.Input.code) other.input
        if otherSteps.isEmpty && paths?.isNone then
          throwError "counted: the body of {other.name} does not start with closure applications"
        if otherSteps.any (· matches .call ..) then
          throwError "counted: {other.name} calls a function whose body applies closures"
        let parametersAt := closureParameters.set! 14 otherCalleeE
        let keepT ← selecting released.toList
        let calleeS ← Term.exprToSyntax otherCalleeE
        let keepS ← Term.exprToSyntax keepT
        let ownedT ← Term.elabTerm
          (← `(((($calleeS).declaration.params.toList.filter $keepS).map
            Lean.Compiler.LCNF.Param.fvarId))) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let ownedT ← instantiateMVars ownedT
        let head := ownedPrefix otherSteps
        let start := (← texts.get).size
        let restReady := stepsReadyAt otherCalleeE other.name
          (otherSteps.extract head.size otherSteps.size) otherTail
        -- A `cases` callee (`casesCallee?`): its block is `ClosureCasesReadyWith.objectCases` at
        -- its tagged locals (`objectCasesReadyAt`), which is then its theorem.
        let block ← if paths?.isSome then pure none
          else casesCallee? otherCalleeE otherCode otherSteps
        calleeCases := calleeCases.push block
        -- A tree of `cases` blocks (`otherPaths`): `pathsReady` at its tagged locals
        -- `pathsTagged`, which is then its theorem.
        let taggedT? ← paths?.mapM fun _ => pathsTaggedLocals otherCalleeE otherCode
        let ownedProof ← if let (some (tree, _), some taggedT) := (paths?, taggedT?) then do
            let layer ← objectTagLayer programE runtimeE certificateE built
            pathsReady parametersAt programE certificateE built globalsE keeps? taggedT otherRoom
              layer casesReady (stepsReadyAt otherCalleeE other.name)
              (armReadyAt otherCalleeE other.name)
              (scalarIfReady parametersAt ``ClosureOwnedBodyReady.scalarIf) ownedT nilE tree
          else if head.isEmpty then
            pure (mkAppN (mkConst ``ClosureOwnedBodyReady.closure)
              (parametersAt ++
                #[← ownedAfterDefault, ownedT, nilE, mkNatLit 0, otherCode, ← restReady]))
          else do
            let (proof, provedRoom) ← ownedReady parametersAt programE certificateE built ownedT
              nilE globalsE keeps? head restReady (armReadyAt otherCalleeE other.name)
              (match block with
                | some (_, taggedT, arms) => objectCasesReadyAt parametersAt taggedT nilE arms
                | none => scalarIfReady parametersAt ``ClosureOwnedBodyReady.scalarIf)
            unless provedRoom == otherRoom do
              throwError "counted: the room of the owned head of {other.name}"
            pure proof
        let otherText := "` and `".intercalate ((← texts.get).extract start).toList
        let casesIndices := #[ownedT, nilE, mkNatLit otherRoom,
          ((taggedT?.orElse fun _ => block.map (·.2.1))).getD nilE, nilE, otherCode]
        let type := mkAppN (mkConst ``ClosureCasesReady)
          ((parametersAt ++ casesIndices).push (← afterDefault ``ClosureCasesReady))
        let value := if block.isSome || paths?.isSome then ownedProof
          else mkAppN (mkConst ``ClosureCasesReadyWith.owned)
            (parametersAt.push (mkConst ``Bool.false) ++ casesIndices.push ownedProof)
        let headText := if paths?.isSome then "its tree of `cases` blocks on the object \
            parameters that every path inspects (`pathsTagged`) as \
            `ClosureCasesReadyWith.objectCases`, the releases before them as \
            `ClosureCasesReadyWith.decrementOwned` and the owned heads of the other bodies as for \
            an owned body (`ownedReady`)"
          else if block.isSome then "its `cases` block on the object parameter that it \
            tags (`discriminantTagged`) as `ClosureCasesReadyWith.objectCases`, the owned heads \
            of its arms as for an owned body (`ownedReady`)"
          else "its owned head as for an owned body (`ownedReady`)"
        let heartbeats ← hooks.addTheorem other.bodyReady
          (← mkForallFVars (#[call] ++ keeps?.toArray) type)
          (← mkLambdaFVars (#[call] ++ keeps?.toArray) value)
          s!"The body of `{other.name}`, a callee of `{context.f}` whose body applies closures, \
            is certified by `ClosureCasesReady` on the owned parameters {released.toList} that \
            it releases, with room for {otherRoom} increment(s), over the generated callee of \
            its readiness, for the runtime {runtimeText} of {programText}, the module of the \
            declarations `{ns ++ `callee}`s, the function map `Closing.moduleLinkedFunctions` of \
            the members whose bodies apply no closures and the top-half primitives with the \
            closure applications `MatchedApplyClosure call`, for every call relation `call`: \
            {headText}, then its {otherSteps.size - head.size} \
            step(s) as for `{context.f}`, then one kernel evaluation of `BodyModule.validateAt` at \
            `counted = true` under the profile `{profileText}` on the witness `{otherText}` \
            (`BodyModule.validateAt_sound`)."
        theorems := theorems.push (other.bodyReady, heartbeats)
        unlinkedProofs := unlinkedProofs ++
          [(other.input, ← reflOf (mkApp r other.input).headBeta)]
      callsProofs := #[← Module.forallMem inputType r unlinkedProofs]
      -- With partial applications in the callees, `pointers` stays a premise.
      unless papsSome do
        callsProofs := callsProofs.push (← noPaps (← inferType fPointers))
      -- The call of `f`.
      let (some (declaration, next, function, passed, argumentsE), some nextProof) :=
          (ownedCall, ownedCallNext)
        | throwError "counted: no call in {context.f}"
      let some index := others.findIdx? (·.name == function)
        | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
      let some target := others[index]?
        | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
      let some (_, _, released, _, otherRoom) := otherHeads[index]?
        | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
      let targetE ← calleeOf target programE runtimeE
      let targetsE := mkApp (mkConst ``Closing.moduleFunctions) othersE
      let targetModuleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE targetsE
        (← mkListLit (mkApp2 (mkConst ``CallTarget) programE targetsE)
          ((← Module.memberTargets others targetsE namesNodupE) programE))
      let checkedE ← mkAppM ``BodyModule.checkCall
        #[profileE, targetModuleE, moduleDeclarations, calleeE, mkNatLit index, declaration,
          next]
      unless ← Body.kernelTrue checkedE do
        throwError "counted: the call of {function} in {context.f} fails the call check"
      let ordinaryE := mkApp2 (mkConst ``ordinaryCall)
        (mkApp3 (mkConst ``GeneratedCallee.directContext) programE runtimeE calleeE)
        (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
      unless ← Body.kernelTrue ordinaryE do
        throwError "counted: the call of {function} in {context.f} is not an ordinary call"
      let arguments := bodyReadyType.getAppArgs
      let ownedE := arguments[16]!
      let passedE ← mkListLit (mkConst ``FVarId) passed.toList
      let memE ← Module.memAt inputType (others.toList.map (·.input)) index
      let memberE ← Term.elabTerm (← `(List.mem_map_of_mem
        (f := CertiLean.EndToEnd.Closing.Input.declaration)
        (List.mem_append_right $(← Term.exprToSyntax membersE) $(← Term.exprToSyntax memE))))
        none
      Term.synthesizeSyntheticMVarsNoPostponing
      let memberE ← instantiateMVars memberE
      let keepT ← selecting released.toList
      let subProof (type : Expr) : TermElabM Expr := do
        let p ← memberPredicate type
        Module.forallMem (mkConst ``FVarId) p (← passed.toList.mapM fun fvarId => do
          let some member ← memberProof fvarId ownedE
            | throwError "counted: {context.f} passes {fvarId}, which it does not own"
          return (fvarId, member))
      let given (value : Expr) : Expr → TermElabM Expr := fun _ => pure value
      let decided (type : Expr) : TermElabM Expr := mkDecideProof type
      let reflexive (type : Expr) : TermElabM Expr := reflProof type
      -- The theorem `name` at the section parameters and the values of `values` for its next
      -- binders, in order.
      let applied (name : Name) (values : Array (Expr → TermElabM Expr)) : TermElabM Expr := do
        let start := mkAppN (mkConst name) closureParameters
        let mut state := (start, ← inferType start)
        for argument in values do
          let .forallE _ domain body _ := state.2
            | throwError "counted: unexpected statement of {name}"
          let value ← argument domain
          state := (mkApp state.1 value, body.instantiate1 value)
        return state.1
      let memberHint (type : Expr) : TermElabM Expr := mkExpectedTypeHint memberE type
      let targetReady := mkAppN (mkConst target.bodyReady) (#[call] ++ keeps?.toArray)
      -- The premise that no primitive answers the name of the callee:
      -- `Source.Model.Prim.not_of_not_mem` of its absence from `Source.primNames` by `decide`.
      let notPrimitive (type : Expr) : TermElabM Expr :=
        forallTelescope type fun binders conclusion => do
          let notMember := mkApp (mkConst ``Source.Model.Prim.not_of_not_mem) (toExpr function)
          let absent := (← inferType notMember).bindingDomain!
          mkLambdaFVars binders (← mkExpectedTypeHint
            (mkAppN notMember (#[← mkDecideProof absent] ++ binders)) conclusion)
      let callProof ← withLocalDeclD `refines refinesType fun refines => do
        -- With partial applications in the callees, `ofCheckCallWith` at the owned call node with
        -- pointers (`papCallNode`), with the base context of `f` by `Eq.refl` after `refines`; at
        -- a `cases` callee (`casesCallee?`), with or without them, the node `papCallNodeCases` at
        -- its block, with the distinct names of the module by `decide`, the block and its
        -- alternatives by `Eq.refl` and `notPrimitive`.
        let cases? := (calleeCases[index]?).getD none
        let paths? := (otherPaths[index]?).getD none
        let proof ← if papsSome || cases?.isSome || paths?.isSome then do
            let node ← match cases?, paths? with
              | some (casesE, _, _), _ =>
                applied ``ClosureOwnedBodyReady.papCallNodeCases
                  #[given casesE, given targetsE, given declaration, given next,
                    given (mkConst ``Bool.true), given ownedE, given arguments[17]!,
                    given arguments[18]!, given refines, reflexive, given targetE, given keepT,
                    given (mkNatLit otherRoom), memberHint, decided, reflexive, given targetReady,
                    decided, given nextProof, decided, reflexive, reflexive, notPrimitive]
              | none, some _ =>
                -- A tree of `cases` blocks: `papCallNodePaths` at `pathsTagged` of the body of
                -- the callee, its premise `taggedPaths` by `taggedPaths_of_pathsTagged` and the
                -- concrete decrements by `DecrementRefinement` of the identity.
                let targetCode := mkApp (mkConst ``Closing.Input.code) target.input
                applied ``ClosureOwnedBodyReady.papCallNodePaths
                  #[given targetsE, given declaration, given next, given (mkConst ``Bool.true),
                    given ownedE, given arguments[17]!, given arguments[18]!, identityRefinement,
                    given refines, reflexive, given targetE, given keepT,
                    given (mkApp (mkConst ``pathsTagged) targetCode), given (mkNatLit otherRoom),
                    memberHint, decided, reflexive, taggedPathsPremise targetCode,
                    given targetReady, decided, given nextProof, decided, notPrimitive]
              | none, none =>
                applied ``ClosureOwnedBodyReady.papCallNode
                  #[given targetsE, given declaration, given next, given (mkConst ``Bool.true),
                    given ownedE, given arguments[17]!, given arguments[18]!, given refines,
                    reflexive, given targetE, given keepT, given (mkNatLit otherRoom), memberHint,
                    decided, reflexive, given targetReady, decided, given nextProof]
            applied ``ClosureOwnedBodyReady.ofCheckCallWith
              #[given headerE, given profileE, given targetsE, given targetModuleE,
                given (mkNatLit index), given declaration, given next, given ownedE,
                given arguments[17]!, given arguments[18]!, reflexive, reflexive, given targetE,
                given keepT, memberHint, given argumentsE, given passedE, reflexive, reflexive,
                reflexive, decided, subProof, given (← ownedAfterDefault), given node]
          else
            applied ``ClosureOwnedBodyReady.ofCheckCall
              #[given headerE, given profileE, given targetsE, given targetModuleE,
                given (mkNatLit index), given declaration, given next, given (mkConst ``Bool.true),
                given ownedE, given arguments[17]!, given arguments[18]!, reflexive, reflexive,
                given refines, given targetE, given keepT, given (mkNatLit otherRoom),
                memberHint, decided, reflexive, given targetReady, given argumentsE,
                given passedE, reflexive, reflexive, reflexive, decided, subProof, decided,
                given nextProof]
        mkLambdaFVars #[refines] (mkAppN (mkConst ``ClosureCasesReadyWith.owned)
          (casesParameters ++ (arguments.extract 16 22).push proof))
      ownedCallProof := some callProof
    let proof := ownedCallProof.getD proof
    -- The steps after the owned heads of the arms of a final `cases` block that releases.
    let armRests : Array ClosureStep := match ownedSteps.back? with
      | some (.branch _ _ _ _ arms) => arms.foldl (init := #[]) fun steps (_, _, armSteps, _) =>
        steps ++ armSteps.extract (ownedPrefix armSteps).size armSteps.size
      | _ => #[]
    let flatSteps := closureSteps.foldl (init := armRests) fun steps step => match step with
      | .branch _ _ _ _ arms => arms.foldl (fun steps arm => steps ++ arm.2.2.1) steps
      | step => steps.push step
    let mut literals := 0
    let mut boxes := 0
    let mut constructors := 0
    let mut stores := 0
    let mut headIncrements := 0
    let mut projections := 0
    let mut scalars := 0
    let mut paps := 0
    let mut unboxes := 0
    let mut scalarLiterals := 0
    let mut callSteps := 0
    for step in flatSteps do
      match step with
      | .natural .. => literals := literals + 1
      | .box .. => boxes := boxes + 1
      | .constructor .. => constructors := constructors + 1
      | .scalarSet .. => stores := stores + 1
      | .increment .. => headIncrements := headIncrements + 1
      | .projection .. => projections := projections + 1
      | .boxedScalar .. => scalars := scalars + 1
      | .pap .. => paps := paps + 1
      | .unbox .. => unboxes := unboxes + 1
      | .scalarLiteral .. => scalarLiterals := scalarLiterals + 1
      | .call .. => callSteps := callSteps + 1
      | _ => pure ()
    let literalsText := if literals == 0 then "" else
      s!" and {literals} natural literal(s) before them"
    let boxesText := if boxes == 0 then "" else
      s!" and {boxes} box(es) before them"
    let constructorsText := if constructors == 0 then "" else
      s!" and {constructors} constructor(s) before them"
    let storesText := if stores == 0 then "" else
      s!" and {stores} scalar store(s) before them"
    let headIncrementsText := if headIncrements == 0 then "" else
      s!" and {headIncrements} nonpersistent increment(s) before them"
    let projectionsText := if projections == 0 then "" else
      s!" and {projections} field projection(s) before them"
    let scalarsText := if scalars == 0 then "" else
      s!" and {scalars} boxed scalar(s) before them"
    let papsText := if paps == 0 then "" else
      s!" and {paps} partial application(s) of {papNames} before them"
    let unboxesText := if unboxes == 0 then "" else
      s!" and {unboxes} scalar unbox(es) among them"
    let scalarLiteralsText := if scalarLiterals == 0 then "" else
      s!" and {scalarLiterals} scalar literal(s) among them"
    let callsText := if callSteps == 0 then "" else
      s!" and {callSteps} call(s) of {others.toList.map (·.name)} after them"
    let headerText := if built?.isSome then "inline-closure header" else "LP64 header"
    let scalarStepsText := if scalars == 0 then "" else
      s!", one `ClosureBodyReady.boxedScalar` per boxed scalar, at the `lean_box` of the \
        {headerText}"
    let literalStepsText := if literals == 0 then "" else
      s!", one `ClosureBodyReady.natural` per natural literal, at the literal header of the \
        {headerText}"
    let boxStepsText := if boxes == 0 then "" else
      s!", one `ClosureBodyReady.box` per box, at the helper headers of the {headerText}"
    let constructorStepsText := if constructors == 0 then "" else
      ", one `ClosureBodyReady.constructor` per constructor, at the header of `lean_ctor_set`"
    let storeStepsText := if stores == 0 then "" else
      s!", one `ClosureBodyReady.scalarSet` per scalar store, along the external setter routes of \
        the {headerText}"
    let incrementStepsText := if headIncrements == 0 then "" else
      s!", one `ClosureBodyReady.increment` per increment before them, at the increment \
        declarations of the {headerText}"
    let projectionStepsText := if projections == 0 then "" else
      ", one `ClosureBodyReady.projection` per projection, at the generated-main projection \
        identifiers"
    let papStepsText := if paps == 0 then "" else
      ", one `ClosureBodyReady.pap` per partial application, from one kernel evaluation of \
        `BodyProfile.checkPap` (`ClosureBodyReady.ofCheckPap`)"
    let unboxStepsText := if unboxes == 0 then "" else
      ", one `ClosureBodyReady.unbox` per scalar unbox, at the generated-main projection \
        identifiers"
    let scalarLiteralStepsText := if scalarLiterals == 0 then "" else
      ", one `ClosureBodyReady.scalarLiteral` per scalar literal"
    let callStepsText := if callSteps == 0 || ownedCalls then "" else
      ", one `ClosureBodyReady.ofCheckCall` per call, from one kernel evaluation of \
        `BodyModule.checkCall` and of `ordinaryCall` and one of `BodyModule.validateAt` of the \
        body after it"
    let taggedText := taggedNames
    let branchText := if armCount == 0 then "" else if pathsHead.isSome then
      pathsHeadText taggedText else if cases then
      s!", the case block on the parameter {taggedText} of object type that heads the body, \
        lowered to `lean_obj_tag`, by one `ClosureCasesReadyWith.objectCases` over its {armCount} \
        arms, each certified the same way, with the object type of the discriminant and the join \
        points of the arms by `Eq.refl`" ++ (if sharedNames.isEmpty then "" else
      s!", after the releases of the parameters {sharedNames.toList} at the heads of its arms, \
        one `ClosureCasesReadyWith.decrementShared` each, at the decrement declarations of the \
        inline-closure header")
    else
      s!", the case block on the C `if` route that ends them by one \
        `{if ownedBranch then "ClosureOwnedBodyReady" else "ClosureBodyReady"}.scalarIf` \
        over its {armCount} arms, each certified the same way, with the discriminant type, the \
        route and the join points of the arms by `Eq.refl`"
    let closuresText := if closures then
        ", closures among them (`ArgumentsReady` at `closures := true`)" else ""
    let ownedText := if ownedCalls then
      s!" The call of {ownedCall.map (·.2.2.1)} is certified by `ClosureOwnedBodyReady` on the \
        owned parameters {keptNames.toList}{closuresText} that it passes, with the room \
        {room} of the callee, by `ClosureOwnedBodyReady.ofCheckCall`, from the closed calls of \
        the module as `ClosureOwnedCallsRefine`." else if !owned then "" else
      s!" Before them, the head up to its last release ({ownedSteps.size} step(s)) is certified \
        by `ClosureOwnedBodyReady` on the owned parameters {keptNames.toList}{closuresText} with \
        room for {room} increment(s): one `ClosureOwnedBodyReady.decrement` per release (or \
        `ClosureOwnedBodyReady.decrementKnown`, `lean_dec_ref_known`, for a release with an \
        object count), at the decrement declarations of the inline-closure header, one \
        `ClosureOwnedBodyReady.increment` per \
        increment and one `ClosureOwnedBodyReady.projection` per projection, then \
        `ClosureOwnedBodyReady.closure` of the steps after it (`ownedReady`)." ++
      if ownedSteps.all (· matches .decrement .. | .increment .. | .projection .. | .branch ..)
        then "" else
      " Its unboxes, unboxed scalar literals and boxes of tagged words are \
        `ClosureOwnedBodyReady.unbox`, `scalarLiteral` and `box`, and its closure applications \
        `ClosureOwnedBodyReady.apply`, under the premise `ApplicationsKeepReady` (and \
        `ApplicationsKeepRoom` when an increment follows an application)."
    let claimText := if ownedRoute then "EndToEnd.ModuleEntryClosureOwnedRefines" else
      "EndToEnd.ModuleEntryClosureCountedRefinesWith"
    let closuresPremise := if closures then
        " at closures := true (counted objects they reach are constructors or closures, which \
          a release may free)" else ""
    let ownedPremise := if !ownedRoute then "" else
      s!"; the arguments of the parameters {keptNames.toList} that the body \
        {if ownedCalls then "passes to callees that release them" else if applyCases then
          "consumes in the closure application that heads it" else "releases"} are \
        ArgumentsReady{closuresPremise} in the caller's source state (keptArguments) and the \
        counts have room for {room} increment(s) (CountsFit {room})" ++ if !cases then "" else
      s!"; the argument of the parameter {taggedText} that the head case block reads is a \
        constructor value in the caller's source state (ObjectTagDiscriminant)" ++
      if sharedNames.isEmpty then "" else
      s!"; the arguments of the parameters {sharedNames.toList} that the arms release are shared \
        in the caller's source state: objects of no constructor whose counts exceed the number of \
        these arguments that name them (SharedValues)"
    let papPremise := if !papsSome then "" else
      s!"; code maps each of the partially applied functions {papNames} to the block of its \
        emitted C function (pointers)"
    let keepsPremise := if keeps?.isNone then "" else if roomsNeeded then
      "; every closure application of the call relation returns a result that is \
        ArgumentsReady with the values beside its closure and arguments and raises no count \
        (ApplicationsKeepReady and ApplicationsKeepCounts (MatchedApplyClosure call))"
      else
      "; every closure application of the call relation returns a result that is \
        ArgumentsReady with the values beside its closure and arguments \
        (ApplicationsKeepReady (MatchedApplyClosure call))"
    let applyPremise := if !applyCases then "" else
      "; every closure application of the call relation keeps the objects that its closure, its \
        arguments and the values beside them do not reach, which its result does not reach \
        either (ApplicationsKeepUnreached (MatchedApplyClosure call)), and returns a constructor \
        value (ApplicationsReturnConstructors (MatchedApplyClosure call))"
    let premiseText := closurePremise ++ ownedPremise ++ keepsPremise ++ applyPremise ++ papPremise
    -- `paramsNodup` by `decide`.
    let paramsNodupProofs ← if ownedRoute then
        (premises.extract (if ownedCalls then 9 else 8) (if ownedCalls then 10 else 9)).mapM
          fun premise => do mkDecideProof (← inferType premise)
      else pure #[]
    let linksText := if context.links?.isNone then "" else
      s!", with the {context.headerNames.size} `lean.h` function(s) of its header rows as call \
        targets over the function map `Closing.moduleLinkedFunctions` at the links \
        `{ns ++ `links}`"
    let othersText := if !calls then "" else
      s!", with the closure map `Closing.moduleFunctions` of the callees \
        {others.toList.map (·.name)}, whose bodies apply closures and are certified by \
        `{if ownedCalls then "ClosureCasesReady" else "ClosureBodyReady"}` \
        (`{others.toList.map (·.bodyReady)}`)"
    let modulesText := (if allMembers.isEmpty then "the empty module" else
      s!"the module of the declarations `{ns ++ `callee}`s, whose calls run their bodies") ++
      linksText ++ othersText
    let applyArms := match applyHead? with
      | some (_, .branch _ _ _ _ arms) => arms.size
      | _ => 0
    let countsText := if armsRoom == 0 then "" else
      s!" (and `ApplicationsKeepCounts`, for the room of {armsRoom} increment(s) of the arms)"
    let applyStart := if applyIncrements.isEmpty then "a closure application" else
      s!"{applyIncrements.size} increment(s) of its parameters, one \
        `ClosureCasesReadyWith.increment` each, then a closure application"
    let applyText := s!"The body `{ns ++ `code}` of `{context.f}`, which starts with \
      {applyStart} of its parameters {keptNames.toList} whose result is the discriminant of the \
      case block after it, is certified by `ClosureCasesReadyWith … true` over the generated \
      callee of its declaration on the line route, for the runtime {runtimeText} of \
      {programText}, {modulesText}, and the top-half primitives with the closure applications \
      `MatchedApplyClosure call`, for every call relation `call`, and the partial applications \
      at the arities of the declarations: one `ClosureCasesReadyWith.applyCases` over the \
      {applyArms} arm(s) of the block, lowered to `lean_obj_tag`, at the application header of \
      the inline-closure header of the arity of the application, with the object-tag layer \
      `ObjectTagLayer.header` of the header and closures among the consumed values \
      (`ArgumentsReady` at `closures := true`), under the premises `ApplicationsKeepReady`, \
      `ApplicationsKeepUnreached` and `ApplicationsReturnConstructors`{countsText}; each arm is \
      `ClosureCasesReadyWith.owned` of `ClosureOwnedBodyReady` of its leading projections, \
      increments and releases on the result and the parameters that the application leaves \
      (`applyCasesReady`), then of one kernel evaluation of `BodyModule.validateAt` at \
      `counted = true` under the profile `{profileText}` on the witness `{witnessText}` of its \
      body after them (`BodyModule.validateAt_sound`)."
    let bodyReady ← hooks.addTheorem context.bodyReadyName
      (← mkForallFVars (#[call] ++ keeps?.toArray ++ applyPremises) bodyReadyFull)
      (← mkLambdaFVars (#[call] ++ keeps?.toArray ++ applyPremises) proof)
      (if applyCases then applyText else
        s!"The body `{ns ++ `code}` of `{context.f}`, which starts with \
        {flatSteps.size - literals - boxes - constructors - stores - headIncrements -
          projections - scalars - paps - unboxes - scalarLiterals - callSteps} closure \
        application(s) of arity 1 to \
        16{literalsText}{boxesText}{constructorsText}{storesText}{headIncrementsText}\
        {projectionsText}{scalarsText}{papsText}{unboxesText}{scalarLiteralsText}{callsText} \
        and has {increments} nonpersistent \
        increment(s), is certified by `ClosureBodyReady` over the generated callee of its \
        declaration on the line route, for the runtime \
        {runtimeText} of {programText}, \
        {modulesText}, and the top-half primitives with the closure applications \
        `MatchedApplyClosure call`, for every call relation `call`, and the partial applications \
        at the arities of the declarations: one `ClosureBodyReady.apply` per application, at the \
        application header of the {headerText} of its \
        arity{literalStepsText}{boxStepsText}{constructorStepsText}{storeStepsText}\
        {incrementStepsText}{projectionStepsText}{scalarStepsText}{papStepsText}\
        {unboxStepsText}{scalarLiteralStepsText}{callStepsText}{branchText}, \
        then one kernel \
        evaluation of \
        `BodyModule.validateAt` at `counted = true` under the profile \
        `{profileText}` on the witness `{witnessText}` of the body after the \
        applications (`BodyModule.validateAt_sound`).{ownedText}")
    theorems := theorems.push (context.bodyReadyName, bodyReady)
    if let some inline := inline? then theorems := theorems.push inline
    -- At partial applications, the premise `pointers` of the claim stays a premise.
    let pointers ← if papsSome then pure #[← namedPremise premises `pointers] else pure #[]
    let fixed := #[call, code, callees, reads, results]
    let refines ← hooks.addTheorem context.refinesName
      (← mkForallFVars (fixed ++ keeps?.toArray ++ applyPremises ++ pointers) conclusion)
      (← mkLambdaFVars (fixed ++ keeps?.toArray ++ applyPremises ++ pointers) (mkAppN claim
        (claimArguments ++ fixed ++
          #[memberCalleesProof] ++ callsProofs.extract 0 (if ownedCalls then 1 else 2) ++
            #[notExternProof, nodupProof] ++ paramsNodupProofs ++ pointers ++
            callsProofs.extract (if ownedCalls then 1 else 2) (if ownedCalls then 2 else 3) ++
            #[mkAppN (mkConst context.bodyReadyName)
              (#[call] ++ keeps?.toArray ++ applyPremises)])))
      s!"The Clight function of the input `{ns ++ `input}` refines the impure LCNF body of the \
        declaration of `{context.f}`, which applies closure parameters, from every caller whose \
        memory has the counts, stuck counts accepted, and the closure blocks of the source heap, \
        with no room asked for the {increments} nonpersistent increment(s) of the body \
        (`{claimText}` at headroom 0 and {modulesText}, \
        claim level 1 with the premises {premiseText}): in the model of the top-half \
        primitives with the closure applications `MatchedApplyClosure call` and the partial \
        applications at the arities of the declarations, every terminating run of the body \
        entered with arguments of the parameter types is a `ClosureCountedCallRun` of the \
        function in `clightModel` of {programText} and the runtime \
        {runtimeText} of {programText} at the \
        code map `code`, whose result has the generated type of the declaration's result type."
    return { increments, premise := premiseText,
             theorems := theorems.push (context.refinesName, refines) }

/-- The counted route for `f` (see the module documentation): `some` with the theorems it adds,
or `none`, with the environment restored, when it does not take the body. -/
def certify? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  let env ← getEnv
  try
    let increments ← countedIncs context.codeE
    -- The members of the module of `f` whose bodies start with closure applications
    -- (`closureTail?`) or, at the inline-closure header, release before partial applications and
    -- a return (`releasesBeforePap`) or are one `cases` block with such a head in an arm
    -- (`releasesBeforePapCases`), which the steps of the line route may call
    -- (`ClosureStep.call`).
    let calleeNames := match context.module? with
      | some module => module.members.tail.filterMap fun j =>
        match module.evaluation.definitions[j]? with
        | some definition => match definition.declaration.value with
          | .code code =>
            if (closureTail? context.header code).isSome || context.header &&
                (releasesBeforePap false code || releasesBeforePapCases code) then
              some definition.declaration.name
            else none
          | .extern _ => none
        | none => none
      | none => []
    -- A body of the line route that starts with closure applications (`certifyClosure`), at the
    -- inline-closure header with the field projections before them; there, and with links or
    -- calls of such members, a body the closure route does not certify goes on to the module
    -- route. At that header, a body of the line route after partial applications that applies no
    -- closure goes to the closure route when its head releases before them (`papHead?`) or when
    -- it is one `cases` block with such heads in its arms (`papCases?`).
    if context.papLine then
      let (applications, tail) ← closureApplications context.header [] context.codeE
      if applications.isEmpty then
        unless context.header do return none
        let head ← papHead? context.codeE
        let some (steps, rest) ← if head.isSome then pure head else papCases? context.codeE
          | return none
        return some (← certifyClosure hooks context increments steps rest [])
      return some (← certifyClosure hooks context increments applications tail [])
    if context.line then
      let (applications, tail) ← releasesAfterApply context.header
        (← closureApplications context.header calleeNames context.codeE)
      -- At the header, a tree of `cases` blocks (`closureApplications` at `nested`, `pathsHead?`).
      if applications.isEmpty && context.header then
        let (steps, tail) ← releasesAfterApply true
          (← closureApplications true calleeNames context.codeE (nested := true))
        if steps matches #[.branch ..] then
          try return some (← certifyClosure hooks context increments steps tail calleeNames)
          catch error => trace[Meta.debug] "counted: {context.f}: {error.toMessageData}"; setEnv env
      unless applications.isEmpty do
        if context.header || context.papTargetsE?.isSome || context.links?.isSome ||
            applications.any fun | .branch .. | .call .. => true | _ => false then
          try return some (← certifyClosure hooks context increments applications tail calleeNames)
          catch error => trace[Meta.debug] "counted: {context.f}: {error.toMessageData}"; setEnv env
        else
          return some (← certifyClosure hooks context increments applications tail calleeNames)
    if let some module := context.module? then
      let memberIncrements := (module.members.tail.filterMap fun j =>
        match module.evaluation.definitions[j]? with
        | some definition => match definition.declaration.value with
          | .code code => some (codeCountedIncs code)
          | .extern _ => none
        | none => none).sum
      -- Persistent increments alone are the module route's (`Module.takesCalls`); a body with a
      -- partial application is the counted route's (`BodyProfile.checkPap` holds at
      -- `counted = true` only).
      let partiallyApplies := module.members.any fun j =>
        match module.evaluation.definitions[j]? with
        | some definition => match definition.declaration.value with
          | .code code => !(Module.codePartialApplications code).isEmpty
          | .extern _ => false
        | none => false
      if increments + memberIncrements == 0 && !partiallyApplies then return none
      return some (← certifyModule hooks context module (increments + memberIncrements))
    -- Persistent increments alone are the validator route's (`CalleeBodyReady.persistentInc`);
    -- a body with a partial application of another function of the C file is the counted route's
    -- (`BodyProfile.checkPap` holds at `counted = true` only).
    if increments == 0 && context.papTargetsE?.isNone then return none
    let declarations ← mkListLit (← inferType context.paramsE) [context.paramsE]
    let programE := context.programE
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let globalDeclarations ← match context.papTargetsE? with
      | some targetsE => mkAppM ``List.cons #[context.paramsE, targetsE]
      | none => pure declarations
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) globalDeclarations
    let aritiesText := if context.papTargetsE?.isSome then
        "the arities of the declaration and of the functions of the C file it partially applies \
          (its definitions and the functions of other modules it declares)"
      else "the arities of the declaration"
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
      (mkConst ``CertiLean.Source.Model.prims) globalsE
    let functionsE := match context.links? with
      | none => mkApp (mkConst ``Closing.Input.functions) context.inputE
      | some (linksE, _) => mkApp2 (mkConst ``Closing.Input.linkedFunctions) context.inputE linksE
    let calleeE ← Module.generatedCalleeE context.line context.inputE (mkConst context.readyName)
      programE runtimeE
    let profileE ← Module.profileAtInput context.inputE
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let filteredText := Module.profileDoc (← Module.inputFiltered context.inputE)
      "BodyProfile.dispatcher"
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) context.inputE
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none, certificateE]
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
        (context.headerTargets programE functionsE namesNodupE))
    let search : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
        targetNames := context.headerNames, checkNodes := false, counted := true }
    let (witness, holes) ← (Body.search search context.codeE).run #[]
    unless holes.isEmpty do return none
    let witnessE ← Body.witnessExpr witness
    let valid ← mkAppM ``BodyModule.validateAt
      #[profileE, moduleE, declarations, calleeE, mkConst ``Bool.true, witnessE, context.codeE]
    let validEq ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq valid (mkConst ``Bool.true))
    let type ← mkAppM ``CalleeBodyReadyAt
      #[certificateE, programE, runtimeE, mkConst ``EndToEnd.dispatcherIds, declarations,
        primitivesE, functionsE, calleeE, mkConst ``Bool.true,
        (← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []),
        context.codeE]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId! ``BodyModule.validateAt_sound #[validEq]
    let value ← instantiateMVars goal
    let witnessText := toString (Body.witnessFormat witness)
    let bodyReady ← hooks.addTheorem context.bodyReadyName type value
      s!"The body `{context.f}.certified.code` of `{context.f}`, with {increments} nonpersistent \
        increment(s), is certified over the generated callee of its declaration with counts \
        (`CalleeBodyReadyAt … true`), for the runtime `EndToEnd.dispatcher \
        {context.f}.certified.program` and the top-half primitives with the partial applications \
        at {aritiesText}: one kernel evaluation of `BodyModule.validateAt` at \
        `counted = true` under the profile `BodyProfile.dispatcher` on the witness \
        `{witnessText}` (`BodyModule.validateAt_sound`).{filteredText}"
    let refinesType := mkAppN (mkConst ``EntryCountedRefines)
      #[programE, context.functionE, context.paramsE, context.codeE, mkNatLit 0, globalsE]
    let refinesValue := match context.links? with
      | none => mkAppN (mkConst (if context.line
            then ``Closing.Input.LineCalleeReady.entryCountedRefines
            else ``Closing.Input.CalleeReady.entryCountedRefines))
          #[context.inputE, mkConst context.readyName, globalsE, mkConst ``Bool.true,
            mkConst context.bodyReadyName]
      | some (linksE, linkedE) =>
        if context.line then
          mkAppN (mkConst ``Closing.Input.LineCalleeReady.entryCountedRefines_linked)
            #[context.inputE, mkConst context.readyName, linksE, linkedE, globalsE,
              mkConst ``Bool.true, mkConst context.bodyReadyName]
        else
          let readyE := mkConst context.readyName
          mkAppN (mkConst ``Closing.Input.CalleeEntryReady.entryCountedRefines_linked)
            #[context.inputE,
              mkApp2 (mkConst ``Closing.Input.CalleeReady.toCalleeEntryReady) context.inputE readyE,
              mkApp2 (mkConst ``Closing.Input.CalleeReady.calleeBody) context.inputE readyE,
              linksE, linkedE, globalsE, mkConst ``Bool.true, mkConst context.bodyReadyName]
    let callsText := if context.links?.isSome then
        s!"whose calls are the primitive calls, and whose calls of the functions of lean.h with a \
          header row run their Clight functions `{context.f}.certified.links`" else
        "whose calls are the primitive calls"
    let claims ← addClaims hooks context.refinesName context.scalar context.inputE none
      context.paramsE refinesType refinesValue
      s!"The Clight function `{context.f}.certified.function` of the program \
        `{context.f}.certified.program` refines the impure LCNF body `{context.f}.certified.code` \
        of the declaration of `{context.f}` from every caller whose memory has the counts, stuck \
        counts accepted, with no room asked for the {increments} nonpersistent increment(s) of \
        the body (`EndToEnd.EntryCountedRefines` at headroom 0, claim level 1 with the premise \
        {premise}): in the model of the top-half primitives with the \
        partial applications at {aritiesText}, {callsText}, every terminating \
        run of the body entered with arguments of the parameter types is an \
        `EntryCountedCallRun` of the function in `clightModel {context.f}.certified.program \
        (EndToEnd.dispatcher {context.f}.certified.program)` whose result has the generated type \
        of the declaration's result type."
    return some { increments, theorems := #[(context.bodyReadyName, bodyReady)] ++ claims }
  catch error =>
    trace[Meta.debug] "counted: {context.f}: {error.toMessageData}"; setEnv env
    return none

/--
Why the counted route does not take a partial application `let x := pap g ys` of the body `code`
of a definition of the C file whose functions have the declarations `declarations`, or `none`.
`BodyProfile.checkPap` takes it only when every argument is a variable or erased (EmitC passes
`lean_box(0)` for an erased one; the counted profile has the header of `lean_box`) and the
arities of the profile (`GlobalInfo.ofDecls` of the declaration and of the other functions of
the C file that the body partially applies, `papTargetsE?`) give `g` its number of parameters,
which is above the number of arguments and below `2 ^ 16`; so `g` is a function of the function
table of the C file: a definition, or a function of another module that the C file declares, such
as a boxed wrapper `h._boxed`. The other routes of the validator leave a hole at every partial
application, so a body with such a `let` ends in G.
-/
def papReason? (declarations : List (Decl .impure)) (code : Code .impure) : Option String :=
  let reason? := (Module.codePartialApplications code).findSome? fun declaration =>
    match declaration.value with
    | .pap function arguments =>
        let text := s!"let {declaration.binderName} := pap {function}"
        match declarations.find? (·.name == function) with
        | none => some s!"{text}: {function} is not a function of the C file"
        | some target =>
            let arity := target.params.size
            if !arguments.all (· matches .fvar _ | .erased) then
              some s!"{text}: an argument is neither a variable nor erased"
            else if arguments.size < arity && arity < 2 ^ 16 then none
            else some s!"{text}: {function} has {arity} parameters for {arguments.size} arguments"
    | _ => none
  reason?.map fun reason => s!"callee: the body validator takes a partial application only on \
    the counted route (`BodyProfile.checkPap`), of variables and erased arguments, of a function \
    of the C file with more parameters than arguments and fewer than 2 ^ 16: {reason}, so \
    certify stops before the kernel evaluation"

/-- `papReason?` for the body of the definition `index` of the evaluation `compiled`, at the
declarations of its definitions and of the functions of other modules it partially applies
(`tablePapTargets`); `none` when the evaluation failed. -/
def papRejection? (compiled : Except Evaluation.Error Evaluation) (index : Nat) :
    Option String := do
  let .ok evaluation := compiled | none
  let .code code := (← evaluation.definitions[index]?).declaration.value | none
  papReason? (evaluation.definitions.map (·.declaration) ++
    evaluation.tableDeclarations (tablePapTargets evaluation index)) code

end CertiLean.Tactic.Certify.Counted
