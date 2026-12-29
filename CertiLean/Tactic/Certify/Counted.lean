/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.TableDeclarations
public meta import CertiLean.Tactic.Certify.SpinesClaim

public import CertiLean.EndToEnd.Closing.Counted.ClosurePlacement
public import CertiLean.EndToEnd.Closing.Counted.OwnedPlacement
public import CertiLean.Tactic.Certify.AppliedModule
public import CertiLean.Tactic.Certify.Counted.Docs

/-!
# The counted route of `certilean`

A body of the validator route (`Closing.Input.CalleeReady`) or of its line route
(`Closing.Input.LineCalleeReady`) with a nonpersistent increment `inc x n c false` anywhere in it,
which `BodyModule.validate` rejects, is certified by compiler IR → C refinement with a premise on the caller's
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
total. Outside the module route it returns `none` when the body has no nonpersistent
increment and partially applies no function of the C file (`countedIncs`, `papTargetsE?`: the
validator route takes it, `BodyReadyWith.persistentInc`, with a claim without premise) or when the
search leaves a hole or the check fails; the validator route then decides the body. Without `module?`, the
search has no call target other than the header rows, so a body with another call (of an external primitive or of a function of the module) leaves
a hole and the route declines.

On the module route (`module?`, `certifyModule`, in `Tactic/Certify/Counted/Module.lean` with
the data of the route, `Context`, and its theorems, `Outcome`), the call targets are one per member
of the module; see that module.

On the line route, a body that starts with closure applications
`let x := f a₁ … aₙ` of a variable `f` to 1 to `closureMaxArgs` arguments, with natural literals
below `UInt32.size`, boxes, constructors with a field, scalar stores and nonpersistent increments
before them (`closureApplications`), is certified by `certifyClosure`:
`f.certified.body_ready` is, for every call relation `call`, `ClosureBodyReady` of the body over the
generated callee `Closing.Input.LineCalleeReady.callee` in `ClosureApplicationRuntimeLayer.extend`
of `EndToEnd.dispatcher`, one `ClosureBodyReadyOn.apply` per application at the header
`EndToEnd.lp64ApplicationHeader` of its arity, one `ClosureBodyReadyOn.natural` per literal, one
`ClosureBodyReadyOn.box` per box, one `ClosureBodyReadyOn.constructor` per constructor, one
`ClosureBodyReadyOn.scalarSet` per scalar store, one `ClosureBodyReadyOn.increment` per increment
and one `ClosureBodyReadyOn.scalarLiteral` per unboxed scalar literal before an application or right
after one, then `CalleeBodyReadyAt … true` of the body after the applications (`closureTail`) by
one kernel evaluation of `BodyModule.validateAt` under `BodyProfile.closureApplication`, or, when
the steps end with a `cases` block on the C `if` route whose arms apply closures, one
`ClosureBodyReadyOn.scalarIf` of the block with each arm certified the same way (a failure there
leaves the body to the routes after this one). A partial application `let x := pap g ys` of a
function of the C file before an application is one `ClosureBodyReadyOn.pap`
(`ClosureBodyReadyOn.ofCheckPap`, one kernel evaluation of `BodyProfile.checkPap`, at the arities of
the declaration, the members and the functions of `papTargetsE?`); then the claim is
`Closing.Input.CalleeEntryReady.entryClosurePapRefines` at the list of those `g` and the generated
callee of `Closing.Input.PapLineCalleeReady`, the readiness of a body of the line route after
partial applications (`Context.papLine`, which only this route takes), whose premise that the code
map points each `g` to its emitted C function stays a premise of `f.certified.refines`.
A call `let y := g ys` of a member `g` of the module whose body starts with closure applications
(`closureTail?`) ends the steps (`ClosureStep.call`): it is one `ClosureBodyReadyOn.ofCheckCall`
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
(`ClosureBodyReadyOn.projection`) and unbox `UInt8`, `UInt16` and `UInt32` values before an
application or right after one (`ClosureBodyReadyOn.unbox`, so that the `Bool` result of a closure
is read back by the head), the runtime is `ClosureApplicationRuntimeLayer.extend` of
`Closing.Input.headerRuntime` over `Closing.Input.headerProgram`, the certificates are those of the
build of that header (`EndToEnd.inlineApplicationHeader` for the applications), the profile is
`BodyProfile.closureHeader`, which has the facts of the projections and unboxings of the body after
the head, and `f.certified.refines` is from the same claims at that program
(`Closing.Input.sameInput_headerProgram`), runtime and the generated-main projection identifiers;
with partial applications, the profile of their `BodyProfile.checkPap` is
`BodyProfile.closurePapHeader`; with releases of owned parameters before the applications, the
claim is `Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines` at no spine, or
`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines` after partial applications; at
the pointed closure relation (`pointedBody`), `headerEntryClosureOwnedPapRefinesAt` or, with
spines or a closure application in front of the `cases` part,
`headerEntryClosureSpinesPapRefinesTo` (`spinesPapHead`).
-/

public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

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
  and primitives: one `ClosureBodyReadyOn.apply` per application (`applicationReady`), one
  `ClosureBodyReadyOn.natural` per natural literal (`naturalReady`), one `ClosureBodyReadyOn.box`
  per box (`boxReady`), one `ClosureBodyReadyOn.constructor` per constructor (`constructorReady`),
  one `ClosureBodyReadyOn.scalarSet` per scalar store (`scalarSetReady`), one
  `ClosureBodyReadyOn.increment` per increment (`incrementReady`) and, for `tail`,
  `ClosureBodyReadyOn.counted` of one kernel evaluation of `BodyModule.validateAt` at
  `counted = true` under the same profile and call targets; when the steps end with a `cases`
  block on the C `if` route (`ClosureStep.branch`), `ClosureBodyReadyOn.scalarIf` of the block, each
  arm by the same steps and `ClosureBodyReadyOn.counted`, the discriminant type, the route and the
  join points of the arms by `Eq.refl`;
* `f.certified.refines`: for every call relation `call` and code map `code` whose calls are counted
  runs of the functions `code` points to (`CalleesRun`), keep the locals and return objects,
  `EndToEnd.ModuleEntryClosureCountedRefinesWith` at headroom 0 and the module of the members, from
  `Closing.Input.LineCalleeReady.entryClosureCountedRefines`, with the premise `closurePremise`;
  the premise on the members is the theorems `f.certified.callee.g.body_ready` at `call`
  (`Module.forallMem`), and their names are distinct and not modeled externs by `decide`. When the
  steps partially apply functions of the C file (`ClosureStep.pap`, one `ClosureBodyReadyOn.pap`
  each, `papReady`), the claim is `Closing.Input.CalleeEntryReady.entryClosurePapRefines` at the
  list of those functions, with its premise `pointers` (the code map points each of them to the
  block of its emitted C function) as a premise of the theorem. With no call, both claims are
  `Closing.Input.CalleeEntryReady.entryClosureRefinesAt` (`lineRoute`), whose `pointers` is
  asked of every function, and the theorem is `EndToEnd.ModuleEntryClosureCountedInitialRefines`
  (`initialClaim`), which adds a witness that the caller conditions are satisfiable at the initial
  memory (at a source heap with no object).

The members among `calleeNames`, whose bodies start with closure applications, are the callees
`others` of the closure map `Closing.moduleFunctions others` instead: a call `let y := g ys` of one
of them (`ClosureStep.call`) ends the steps by `ClosureBodyReadyOn.ofCheckCall` (`callReady`: one
kernel evaluation of `BodyModule.checkCall` over the module of one call target per callee and of
`ordinaryCall`, by `Eq.refl`, and `CalleeBodyReadyAt … true` of the body after it), the body of
each callee `g` is `f.certified.callee.g.body_ready`, `ClosureBodyReady` by the same steps over its
generated callee (`stepsReadyAt`), and the claim is
`Closing.Input.CalleeEntryReady.entryClosureCalleesRefines` with the premises `closureCallees`
from these theorems and `unlinked` by `Eq.refl`; it throws when the steps also release or
partially apply. At the pointed relation (`pointedBody`) it is `entryClosureCalleesRefinesAt`
(`calleesHead`), with `pointers` of every function, and the theorem states
`ModuleEntryClosureCountedInitialRefines`. At the inline-closure header, when a callee releases
owned parameters before its applications (`ownedPrefix`) and the steps of `f` are one call and
release nothing (`ownedCalls`), each callee's theorem is `ClosureCasesReadyWith.owned` of
`ownedReady` of its owned head on the parameters that it releases (or of
`ClosureOwnedBodyReady.closure` without one), and the body of `f` is `ClosureCasesReadyWith.owned`
of `ClosureOwnedBodyReady.ofCheckCall` of the call, on the parameters of `f` that it passes to those
parameters (each of a constructor type or a closure), under the premise of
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
`ApplicationsKeepReady (MatchedApplyClosure call)` after `call` (`withKeeps`); every body keeps the
counts in their range, as an increment does (`ownedReady`).
A member among `calleeNames` whose head releases before partial applications and a return
(`releasesBeforePap`), or that is one `cases` block with such a head in an arm
(`releasesBeforePapCases`), the pap callees, is a callee of `others` there as well, of the
validator route or of the line route after partial applications (`Module.addMemberReady`, its
generated callee by `memberCalleeE`): its steps are those of `papHead?`, or its `cases` block as
one step (`papCases?`); its theorem is `ClosureCasesReadyWith.owned` of `ownedReady` of its owned
head with `ClosureBodyReadyOn.ofCheckPap` for its partial applications at its own input
(`papReady`), over the globals of the arities of the members and of the functions of the C file
that they partially apply, or, for a `cases` block on a parameter of object type with constructor
alternatives (`casesCallee?`), the block itself as `ClosureCasesReadyWith.objectCases` at the
tagged locals `discriminantTagged` of its discriminant. The claim is at the list of the functions
that the callees partially apply, the call of `f` is `ClosureOwnedBodyReady.ofCheckCallWith` at
`ClosureOwnedBodyReady.papCallNode`, or at `ClosureOwnedBodyReady.papCallNodeCases` for such a
block, and the premise `pointers` of the claim is a premise of the theorem.

At the inline-closure header (`context.header`), the head may also project fields
(`ClosureBodyReadyOn.projection`, one per projection, `projectionReady`): it adds
`f.certified.inline_closure` (`addInlineClosure`), the members are evaluated with that header, the
program, runtime and projection identifiers are `Closing.Input.headerProgram`, the closure layer
over `Closing.Input.headerRuntime` and the generated-main projection identifiers, the profile is
`BodyProfile.closureHeader`, the helper headers are those of the build of the header
(`Closing.Input.inlineHeader_build_eq`), and the claims are the ones above at that program (with
the instance `Closing.Input.sameInput_headerProgram`), runtime and projection identifiers, at the
profile `BodyProfile.closurePapHeader` for partial applications; when the head releases owned
parameters, the claim is `Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines`, or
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
    (applications : Array ClosureStep) (tail : Expr) (calleeNames : List Name)
    (contract? : Option (Array ClosureStep) := none) : TermElabM Outcome := do
  let ns := certileanNamespace (← getEnv) context.f
  let readyE := mkConst context.readyName
  let inputType := mkConst ``Closing.Input
  -- At the inline-closure header (`context.header`), its proof `f.certified.inline_closure` and the
  -- build of the header.
  let inline? ← if context.header then pure (some (← addInlineClosure hooks context))
    else pure none
  let built? := inline?.map fun (inlineName, _) =>
    mkApp2 (mkConst ``Closing.Input.inlineHeader_build_eq) context.inputE (mkConst inlineName)
  -- The members among `calleeNames` whose heads release before partial applications and a
  -- return (`releasesBeforePap`, at the inline-closure header), that are one `cases` block with
  -- such a head in an arm (`releasesBeforePapCases`), or that partially apply first or among their
  -- closure applications (`papsApply`; at the pass `context.applies` also at the other header and
  -- when they partially apply first): the pap callees.
  let papCallees : List Name := match context.module? with
    | some module => calleeNames.filter fun name =>
      match module.evaluation.definitions.find?
          fun (definition : FunctionEvaluation) => definition.declaration.name == name with
      | some definition => match definition.declaration.value with
        | .code code =>
          context.applies && (papsApply code || (code matches .let { value := .pap .., .. } _)) ||
            context.header &&
              (releasesBeforePap false code || releasesBeforePapCases code || papsApply code)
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
  -- With pap callees, also the arities of the other functions that the members partially apply, as
  -- on the module route.
  let globalsE ← aritiesE declarations <| match context.module? with
    | some module =>
      if papCallees.isEmpty then context.papTargetsE? else
        memberTargetsE? module.evaluation module.evaluationE module.members
    | none => context.papTargetsE?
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
  -- consumed by an application (`releasedParams`).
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
  -- With a contract prefix at the header (possibly empty), a body after it with a `Nat.sub` let
  -- whose result its code holds across releases, increments, projections, contract calls and
  -- object `cases` blocks up to the closure applications that consume it (`natTreeHead?`), at
  -- the parameters of object type that its blocks inspect, which are tagged.
  let natHead? : Option (NatTree × Array Name) ← match contract? with
    | some steps =>
      if context.header then do
        let (_, afterE) ← prefixAfter context.f (← mkListLit (mkConst ``FVarId) [])
          context.codeE steps
        natTreeHead? calleeNames context.paramsE afterE
      else pure none
    | none => pure none
  -- Such a tree reads the `cases` blocks of its head itself and owns the parameters that it
  -- releases: its head is no `cases` head.
  if natHead?.isSome then casesHead := none
  -- A block with blocks in its arms: the tree of its blocks and its tagged names (`pathsHead?`).
  let pathsHead ← if natHead?.isSome then pure none else
    pathsHead? context.header calleeNames params applications context.codeE
  let spines? ← match pathsHead with | some (tree, _) => pathsSpines tree | none => pure none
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
  -- A body at the inline-closure header whose steps are field projections, increments, releases
  -- and closure applications (`leadingSteps`), then one closure application of parameters, of
  -- fields that those steps project and of results of those applications whose result is the
  -- discriminant of the `cases` block after it
  -- (`applyCasesHead?`), with no call of a callee among `others` and no partial application
  -- (`applyCases`): the claim is `headerEntryClosureSpinesRefines` at `applies := true`, on the
  -- parameters that the head releases and the closure and the argument parameters that the
  -- application consumes, at `closures := true`.
  let (applyLeading, applySteps) := leadingSteps applications
  let applyHead? ← if inline?.isSome && casesHead.isNone && !calls && papNames.isEmpty &&
        ((ownedPrefix applySteps).isEmpty || applySteps matches #[.apply .., .branch ..]) then
      applyCasesHead? applySteps
    else pure none
  -- Whether a released parameter is a closure (`closureParam`): the claim then asks
  -- `ArgumentsReady` at `closures := true`, which needs that no arm releases a shared parameter.
  let mut closures := false
  if let some (tree, tagged) := natHead? then
    -- The tree owns its tagged parameters and those that it releases or consumes; one that an
    -- application consumes in any arm of the tree, at any depth, may be of any type
    -- (`NatTree.applied`).
    let mut taggedLocals := #[]
    for param in params do
      let fvarId ← mkAppM ``Param.fvarId #[param]
      if (← Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)).any tagged.contains then
        taggedLocals := taggedLocals.push fvarId
    let (released, consumed) ← tree.locals
    let (kept, releasesClosure) ←
      releasedParams context.f params true #[] (taggedLocals ++ released ++ consumed)
        (consumed ++ (← tree.applied))
    keptNames := kept
    closures := releasesClosure
  else if !ownedSteps.isEmpty then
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
  if let some (.apply _ _ closure arguments _, branch) := applyHead? then
    -- The parameters that the increments copy: the application and the arms may consume them
    -- once more per copy (`ownedErase` takes one copy per use). The fields that the head
    -- projects (owned through its increments) and the results of its closure applications are
    -- owned locals, not parameters of the claim.
    let mut copied : Array Name := #[]
    let mut projected : Array Name := #[]
    let mut headLocals : List Expr := []
    for step in applyLeading do
      if let .apply declaration _ leadingClosure leadingArguments _ := step then
        headLocals := headLocals ++ leadingClosure :: (← argumentLocals leadingArguments)
        if let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name)
            (mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration)) then
          projected := projected.push name
          copied := copied.push name
      if let .increment objectId .. := step then
        if let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId) then
          copied := copied.push name
      if let .projection declaration _ := step then
        if let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name)
            (mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration)) then
          projected := projected.push name
    let mut paramNames : Array Name := #[]
    for param in params do
      if let some paramName ←
          Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]]) then
        paramNames := paramNames.push paramName
    headLocals := headLocals ++ closure :: (← argumentLocals arguments (skipErased := true))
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
        unless projected.contains name && copied.contains name do
          throwError "counted: {context.f} applies the local {name}, which is neither a \
            parameter, a field that its head projects and increments nor the result of a \
            closure application of its head"
        continue
      if keptNames.contains name && !copied.contains name then
        throwError "counted: {context.f} passes its parameter {name} twice to a closure \
          application"
      unless keptNames.contains name do keptNames := keptNames.push name
      headNames := headNames.push name
    -- The parameters that the arms release or apply after their releases: owned too.
    if let .branch _ _ _ _ arms := branch then
      let armSteps := arms.foldl (fun steps arm => steps ++ arm.2.2.1) #[]
      let (released, _) ← releasedParams context.f params sharedNames.isEmpty armSteps
        (headReleased armSteps) (applied := headLocals.toArray)
      let mut armNames := released
      for used in ← headConsumed armSteps (all := true) do
        let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) used) | continue
        if paramNames.contains name && !armNames.contains name then
          armNames := armNames.push name
      for name in armNames do
        if headNames.contains name && !copied.contains name then
          throwError "counted: {context.f} applies its parameter {name} before a `cases` block \
            and again in an arm"
        unless keptNames.contains name do keptNames := keptNames.push name
    closures := true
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
  -- (`headConsumed` at `all`). A callee whose body is a tree of `cases` blocks on tagged
  -- parameters (`otherPaths`, `pathsTree?`) has no steps there; it owns its tagged parameters and
  -- those that the tree releases (`pathsReleasedNames`).
  let mut otherHeads : Array (Array ClosureStep × Expr × Array Name × Array Name) := #[]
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
        catch error =>
          stepFails (ns.str s!"paths of {other.name}") error
          pure none
      otherPaths := otherPaths.push paths?
      if let some (tree, tagged) := paths? then
        otherHeads := otherHeads.push
          (#[], otherTail, ← pathsReleasedNames tagged tree, #[])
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
      otherHeads := otherHeads.push (otherSteps, otherTail, released, applied)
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
  -- At the pass `context.applies`, with calls and no owned call, `f` and the pap callees are
  -- certified at the functions that any of them partially applies; the claim is at the pointed
  -- closure relation (`pointedBody`), whose premise `pointers` is for every function.
  let papNames ← if context.applies && calls && !ownedCalls then do
      let mut names := papNames
      for other in others do
        if papCallees.contains other.name then
          let (steps, _) ← closureApplications context.header calleeNames
            (mkApp (mkConst ``Closing.Input.code) other.input)
          names := names ++ stepPaps steps
      pure names.eraseDups
    else pure papNames
  let papsE ← mkListLit (mkConst ``Name) (papNames.map toExpr)
  let papsSome := !papNames.isEmpty
  let pointed := ownedCalls
  -- With `ownedCalls`: the call (its declaration, the body after it, the callee, the locals that
  -- it passes to the parameters that the callee releases and its arguments). The caller keeps
  -- those locals, each a parameter of a constructor type or a closure (`constructorParam`,
  -- `closureParam`), or of any type when the applications of the callee consume the parameter it
  -- is passed to (as in `releasedParams`).
  let mut ownedCall : Option (Expr × Expr × Name × Array Expr × Expr) := none
  if ownedCalls then
    let #[.call declaration next function] := closureSteps
      | throwError "counted: {context.f} calls callees that release owned parameters and does \
          more than one call"
    let some index := others.findIdx? (·.name == function)
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let some (_, _, released, applied) := otherHeads[index]?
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
    ownedCall := some (declaration, next, function, passed, argumentsE)
  let paramType := mkApp (mkConst ``Param) (mkConst ``Purity.impure)
  -- The predicate on parameters whose name is among `names`.
  let selecting (names : List Name) : MetaM Expr := do
    let namesE ← mkListLit (mkConst ``Name) (names.map toExpr)
    withLocalDeclD `param paramType fun param => do
      mkLambdaFVars #[param] (← mkAppM ``List.elem
        #[← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]], namesE])
  let keepE ← selecting keptNames.toList
  let taggedNames := match natHead? with
    | some (_, tagged) => tagged.toList
    | none => (pathsHead.map (·.2.toList)).getD (casesHead.map (·.2)).toList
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
  let owned := !ownedSteps.isEmpty || natHead?.isSome
  -- The claims whose body is certified by `ClosureCasesReady`.
  let ownedRoute := owned || ownedCalls || applyCases
  let pointed := contract?.isNone && (pointed || pointedBody owned applyCases calls ownedCalls
    inline?.isSome)
  -- The claims with the premise `pointers` and the certificate at the pointed last index.
  let papHead := owned && (papsSome || pointed) || applyCases && pointed
  -- The premise `untagged : applies = true → ∀ param, tagged param = false` of the claim
  -- `headerEntryClosureSpinesRefines` at `applies := applyCases`: by `rfl` at `applyCases` (no
  -- parameter is tagged then), else by `nomatch`.
  let untaggedType ← mkArrow (← mkEq (toExpr applyCases) (toExpr true))
    (← withLocalDeclD `param paramType fun param => do
      mkForallFVars #[param] (← mkEq (mkApp taggedE param).headBeta (toExpr false)))
  let untaggedE ← Term.elabTermEnsuringType
    (← if applyCases then `(fun _ _ => rfl) else `(fun isTrue => nomatch isTrue))
    (some untaggedType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let untaggedE ← instantiateMVars untaggedE
  if calls && (owned || ownPaps && (ownedCalls || !context.applies)) then
    throwError "counted: {context.f} calls functions whose bodies apply closures and releases, or \
      partially applies and calls functions that release owned parameters"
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
  let lineClaim := lineRoute pointed papsSome context.inputE readyE entryE calleeBodyE claimAt papsE
  let calleesClaim := (mkConst (calleesHead pointed),
    #[context.inputE, entryE, calleeBodyE] ++ claimAt.extract 0 6 ++
      #[membersE, othersE, globalsE, papsE])
  let ownedCallsClaim := (mkConst (ownedCallsHead pointed),
      #[context.inputE, entryE, calleeBodyE, mkConst ((inline?.map (·.1)).getD .anonymous), linksE,
        linkedE, membersE, othersE, globalsE, keepE, taggedE, sharedE, mkNatLit 0, closuresE,
        sharedClosuresE, papsE])
  let spinesE ← spines?.getDM noSpines
  -- With a contract prefix (`contractPrefix?`), the comparison nodes of its contract calls, the
  -- distinct definition names of the program and the claim
  -- `headerEntryClosureContractsRefines` at the selection of those comparisons.
  let contract := contract?.isSome
  let contractNamesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) context.inputE]
  -- With a `Nat.sub` let in front of a closure application in the owned head after the prefix
  -- (`headNatApplies`), the `Nat.sub` function of the lowered file (`Calls.natArithNode?`): the
  -- claim is then at the contract map with `Nat.sub` (`natContractClaim`).
  let natSub? ← if contract && (headNatApplies ownedSteps || natHead?.isSome) then
      match context.module? with
      | some module =>
        Calls.natArithNode? module.evaluation context.inputE contractNamesNodupE true .sub
      | none => pure none
    else pure none
  if contract && (headNatApplies ownedSteps || natHead?.isSome) && natSub?.isNone then
    throwError "counted: no Nat.sub function of the lowered file of {context.f}"
  let (contractNodes, contractClaim?) ← contractClaim? (natSub? := natSub?) context.f
    (contract?.map (withTreeContracts · (natHead?.map (·.1))))
    (inline?.map (·.1)) context.comparisons? (owned && !papsSome && !calls && !ownedCalls &&
      !applyCases && casesHead.isNone && pathsHead.isNone && spines?.isNone) contractNamesNodupE
    fun inline =>
    #[context.inputE, readyE, inline, linksE, linkedE, membersE, globalsE, keepE, taggedE, sharedE,
      spinesE, mkNatLit 0, closuresE, sharedClosuresE, toExpr applyCases, untaggedE]
  let (claim, claimArguments) := if let some contractClaim := contractClaim? then contractClaim
    else if ownedCalls then ownedCallsClaim else if calls then
    calleesClaim else match inline? with
    | some (inlineName, _) =>
      let ownedPap := #[context.inputE, entryE, calleeBodyE, mkConst inlineName, linksE,
        linkedE, membersE, globalsE, keepE, taggedE, sharedE, mkNatLit 0, closuresE,
        sharedClosuresE, papsE]
      if papHead && pointed && (spines?.isSome || applyCases) then
        spinesPapHead ownedPap spinesE applyCases untaggedE
      else if papHead then (mkConst (ownedPapHead pointed), ownedPap)
      else if owned || applyCases then casesClaim #[context.inputE, readyE,
          mkConst inlineName, linksE, linkedE, membersE, globalsE, keepE, taggedE, sharedE]
          #[mkNatLit 0, closuresE, sharedClosuresE] spinesE applyCases untaggedE
      else lineClaim
    | none => lineClaim
  let statement ← Meta.instantiateForall (← inferType claim) claimArguments
  let cases := casesHead.isSome
  -- A closure application in an owned head (`headApplies`) asks the premise `keeps`:
  -- `ApplicationsKeepReady (MatchedApplyClosure call)`, a binder of the theorems after `call`.
  let ownedHeads := (pathsHead.map (·.1.leaves.map ownedPrefix)).getD #[ownedSteps]
  let keepsNeeded := natHead?.isSome || if ownedCalls then
      otherHeads.any (fun (steps, _) => headApplies (ownedPrefix steps)) ||
        pathsLeaves.any fun steps => headApplies (ownedPrefix steps)
    else owned && ownedHeads.any headApplies || applyCases
  forallBoundedTelescope statement
      (some (if contract then 11 else if calls then 12 else if papHead then 11
        else if owned || papsSome || applyCases || pointed then 10 else 9))
      fun premises conclusion => withEntries contract premises.back! fun entries =>
        withKeeps (big := natSub?.isSome) keepsNeeded premises[0]! fun keeps? =>
        withApplyCases applyCases premises[0]! fun applyPremises => do
    -- The contracts claim's premise `calleesWith` comes after `callees`; its premises
    -- `memberCallees` and `bodyReady` hold for every entry world and entry heap (`entries`).
    let calleesWith? := if contract then premises[3]? else none
    let premises := if contract then premises.eraseIdxIfInBounds 3 else premises
    -- With callees that apply closures, `closureCallees` and `unlinked` come before `notExtern`;
    -- with `ownedCalls`, `unlinked` alone.
    let offset := if ownedCalls then 1 else if calls then 2 else 0
    let #[call, code, callees, reads, results, memberCallees] := premises.extract 0 6
      | throwError "counted: unexpected statement of {claim}"
    let (some notExtern, some nodup) := (premises[6 + offset]?, premises[7 + offset]?)
      | throwError "counted: unexpected statement of {claim}"
    let memberCallees := mkAppN memberCallees entries
    let bodyReadyPremise := mkAppN premises.back! entries
    -- At spines, `ClosureCasesReadyOn …` is the body theorem's type, read as `ClosureCasesReadyWith`.
    let bodyReadyOn ← inferType bodyReadyPremise
    let bodyReadyFull := casesReadyWith bodyReadyOn
    -- Of an owned head without a closure application before the `cases` part, the premise
    -- `ClosureCasesReadyWith … false …` of `headerEntryClosureSpinesRefines`, as its abbreviation
    -- `ClosureCasesReady`.
    let bodyReadyFull :=
      if bodyReadyFull.isAppOfArity ``ClosureCasesReadyWith 23 && !applyCases then
        mkAppN (mkConst ``ClosureCasesReady)
          (bodyReadyFull.getAppArgs.extract 0 16 ++ bodyReadyFull.getAppArgs.extract 17 23)
      else bodyReadyFull
    -- With `ownedCalls`, the premise is from the module's closed calls to `ClosureCasesReady`.
    let (refinesType, refinesAtType?, bodyReadyType) ← if ownedCalls then
        splitBodyReady pointed claim bodyReadyFull
      else pure (bodyReadyFull, none, bodyReadyFull)
    unless bodyReadyType.isAppOfArity ``ClosureBodyReady 18 && !ownedRoute ||
        bodyReadyType.isAppOfArity ``ClosureCasesReady 22 && ownedRoute && !applyCases ||
        bodyReadyType.isAppOfArity ``ClosureCasesReadyWith 23 && applyCases do
      throwError "counted: unexpected statement of {claim}"
    -- At `applyCases`, `ClosureCasesReadyWith … true …` read without its argument `applies`, as
    -- the arguments of `ClosureCasesReady` below.
    let bodyReadyType := if applyCases then
        mkAppN (mkConst ``ClosureCasesReady)
          (bodyReadyType.getAppArgs.extract 0 16 ++ bodyReadyType.getAppArgs.extract 17 23)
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
        if contract then contractProfile certificateE built globalsE call runtimeE programE idsE else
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
    let profileText := if contract then "BodyProfile.closureHeaderAt" else
      if built?.isSome then "BodyProfile.closureHeader"
      else "BodyProfile.closureApplication"
    let runtimeText := if natSub?.isSome then
        "`Closing.Input.headerClosureNatRuntime` at the inline-closure header, for every \
          entry world and entry heap,"
      else if contract then
        "`Closing.Input.headerClosureContractRuntime` at the inline-closure header, for every \
          entry world and entry heap,"
      else if built?.isSome then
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
    -- The witness texts of the bodies after the steps.
    let texts ← IO.mkRef (#[] : Array String)
    let tools : Tools :=
      { context, built?, globalsE, papCallees, others, papNames, papProfileE, bodyParameters, certificateE,
        programE, runtimeE, idsE, moduleDeclarations, primitivesE, functionsE, profileE, headerE, moduleE,
        targetNames, othersModuleE, texts }
    let readyAt := tools.readyAt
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
      let heartbeats ← hooks.addTheorem member.bodyReady (← mkForallFVars (#[call] ++ entries) type)
        (← mkLambdaFVars (#[call] ++ entries) value)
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
            (mkAppN (mkConst member.bodyReady) (#[call] ++ entries))))
      calleeProofs := calleeProofs ++
        [(member.input, mkApp4 (mkConst ``Exists.intro levels) generatedType exists_
          memberCalleeE proof)]
    let memberCalleesProof ← Module.forallMem inputType p calleeProofs
    let notExternProof ← mkDecideProof (← inferType notExtern)
    let nodupProof ← mkDecideProof (← inferType nodup)
    let scalarIfReady := scalarIfReadyAt none
    let objectCasesReadyAt := tools.objectCasesReadyAt
    let armReadyAt := tools.armReadyAt
    let stepsReadyAt := tools.stepsReadyAt
    let armReady := armReadyAt calleeE context.f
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
    -- A tree of `Nat.sub` lets after the contract prefix (`natHead?`): `natReady` at the profile
    -- and call table of the contract calls with `Nat.sub` (`contractCalls`), at the tagged locals,
    -- then the prefix in front (`contractReady`).
    let natProof (tree : NatTree) (built : Expr) : TermElabM Expr := do
      let arguments := bodyReadyType.getAppArgs
      let on := bodyReadyOn.getAppArgs
      let (some steps, some (inlineName, _), some node) := (contract?, inline?, natSub?)
        | throwError "counted: a tree of Nat.sub lets of {context.f} off the contract prefix"
      let (ownedE, _) ← prefixAfter context.f arguments[16]! arguments[20]! steps
      let (profile, module, targets) ← contractCalls context.inputE (mkConst inlineName) globalsE
        programE contractNamesNodupE entries on[20]! contractNodes (some node)
      let natContext : NatContext :=
        { owned := closureParameters, cases := on.extract 0 21, program := programE,
          certificate := certificateE, built, globals := globalsE, keeps?, profile, module,
          targets, layer := ← objectTagLayer programE runtimeE certificateE built, casesReady,
          stepsReady := stepsReadyAt calleeE context.f, armReady,
          branchReady := scalarIfReadyAt (some on[20]!) closureParameters
            ``ClosureOwnedBodyReady.scalarIf }
      let proof ← natReady natContext arguments.back! ownedE arguments[17]! arguments[18]! tree
      contractReady context.inputE (mkConst inlineName) globalsE programE contractNamesNodupE
        built entries on contractNodes steps (natSub? := natSub?) proof
    let proof ← if ownedCalls then pure (mkConst ``True.intro) else
      if let (some (tree, _), some built) := (natHead?, built?) then natProof tree built else
      match owned, built?, applyHead?, keeps?, applyPremises, pathsHead with
      | _, some built, some (application, branch), some keeps,
          #[keepsUnreached, returnsConstructors], _ => do
        -- The head increments (`ClosureCasesReadyWith.increment`, `casesStepsReady`), then the
        -- closure application and the `cases` block on its result
        -- (`ClosureCasesReadyWith.applyCases`, `applyCasesReady`).
        let arguments := bodyReadyType.getAppArgs
        let proof ← casesStepsReady casesParameters programE certificateE built
          arguments[16]! arguments[17]! arguments[18]! arguments[19]! keeps keepsUnreached
          applyLeading
          fun owned borrowed shared => applyCasesReady closureParameters casesParameters
            programE certificateE built globalsE owned borrowed arguments[18]! shared keeps
              keepsUnreached returnsConstructors application branch armReady
              (scalarIfReady closureParameters ``ClosureOwnedBodyReady.scalarIf)
        -- When `pointed`, at the last index of the claim (`casesAt`).
        if pointed then casesAt arguments.back! proof else pure proof
      | true, some built, _, _, _, some (tree, _) => do
        -- A tree of blocks: `pathsReady` at the tagged locals, when `pointed` at the last
        -- index of the claim (`casesAt`).
        let arguments := bodyReadyType.getAppArgs
        let proof ← pathsReady closureParameters programE certificateE built globalsE keeps?
          arguments[18]! (← objectTagLayer programE runtimeE certificateE built) casesReady
          (stepsReadyAt calleeE context.f) armReady
          (scalarIfReady closureParameters ``ClosureOwnedBodyReady.scalarIf) arguments[16]!
          arguments[17]! tree spines?
        if pointed then casesAt arguments.back! proof else pure proof
      | true, some built, _, _, _, none => do
        let arguments := bodyReadyType.getAppArgs
        -- With a contract prefix, the owned locals and the code after it.
        let (ownedE, codeE) ← match contract? with
          | some steps => prefixAfter context.f arguments[16]! arguments[20]! steps
          | none => pure (arguments[16]!, arguments[20]!)
        let arguments := (arguments.set! 16 ownedE).set! 20 codeE
        -- With `Nat.sub` (`natSub?`), the owned head at the contract map of the claim and its
        -- `Nat.sub` lets at the profile and call table of the contract calls (`contractCalls`).
        let natCalls? ← match natSub?, inline? with
          | some node, some (inlineName, _) =>
            some <$> contractCalls context.inputE (mkConst inlineName) globalsE programE
              contractNamesNodupE entries bodyReadyOn.getAppArgs[20]! contractNodes (some node)
          | _, _ => pure none
        let proof ← ownedReady closureParameters programE certificateE built arguments[16]!
          (nats? := natCalls?.map fun _ => bodyReadyOn.getAppArgs[20]!) (natCalls? := natCalls?)
          arguments[17]! globalsE keeps? ownedSteps closureReady armReady
          -- The head `cases` block of `f`, at its tagged and shared locals and the arms of
          -- `sharedArms`.
          (if cases then
            objectCasesReadyAt closureParameters arguments[18]! arguments[19]! sharedArms
          else scalarIfReadyAt (natCalls?.map fun _ => bodyReadyOn.getAppArgs[20]!)
            closureParameters ``ClosureOwnedBodyReady.scalarIf)
        -- `ClosureCasesReadyWith.owned` of the owned head, or the `cases` block (`casesOwned`).
        match contract?, cases with
        | some steps, false => do
          -- The prefix in front (`contractReady`), over the contract functions of the claim.
          let on := bodyReadyOn.getAppArgs
          let some (inlineName, _) := inline? | throwError "counted: no inline-closure header"
          contractReady context.inputE (mkConst inlineName) globalsE programE contractNamesNodupE
            built entries on contractNodes steps (natSub? := natSub?)
              (← casesOwned pointed false closureParameters (toExpr applyCases)
                (arguments.extract 16 21) arguments.back! proof (contracts? := some on[20]!)
                (atContracts := natSub?.isSome))
        | _, _ =>
          casesOwned pointed cases closureParameters (toExpr applyCases) (arguments.extract 16 21)
            arguments.back! proof
      | _, _, _, _, _, _ => do
        let arguments := bodyReadyType.getAppArgs
        closureBodyReady closureParameters arguments[16]! arguments[17]! (← closureReady)
    let witnessText := "` and `".intercalate (← texts.get).toList
    let plan : Plan :=
      { hooks, ns, inputType, calleeNames, allMembers, membersE, othersE, calleeOf, selecting, claim,
        premises, call, keeps?, bodyReadyType, refinesType, refinesAtType?, closureParameters, namesNodupE,
        reflOf, calls, ownedCalls, ownedCall, otherHeads, otherPaths, pointed, papsSome, applyCases,
        applyHead?, applyLeading, owned, ownedRoute, ownedSteps, closureSteps, cases, pathsHead, spines?,
        contract, natSub?, closures, keptNames, sharedNames, taggedNames, increments, profileText,
        programText, runtimeText }
    let (callsProofs, calleeTheorems) ← callsProofs tools plan
    let (ownedCallProof, ownedProofs, ownedTheorems) ← ownedCallProof tools plan ownedCallNext
    let callsProofs := callsProofs ++ ownedProofs
    theorems := theorems ++ calleeTheorems ++ ownedTheorems
    let proof := ownedCallProof.getD proof
    let { premiseText, claimText, modulesText, bodyText } :=
      claimTexts tools plan armCount ownedBranch witnessText
    -- `paramsNodup` by `decide`.
    let paramsNodupProofs ← if ownedRoute then
        (premises.extract (if ownedCalls then 9 else 8) (if ownedCalls then 10 else 9)).mapM
          fun premise => do mkDecideProof (← inferType premise)
      else pure #[]
    let bodyReady ← hooks.addTheorem context.bodyReadyName
      (← mkForallFVars (#[call] ++ keeps?.toArray ++ applyPremises ++ entries)
        (if spines?.isSome || contract then bodyReadyOn else bodyReadyFull))
      (← mkLambdaFVars (#[call] ++ keeps?.toArray ++ applyPremises ++ entries) proof)
      bodyText
    theorems := theorems.push (context.bodyReadyName, bodyReady)
    if let some inline := inline? then theorems := theorems.push inline
    -- At partial applications, the premise `pointers` of the claim stays a premise.
    let pointers ← if papsSome || pointed then pure #[← namedPremise premises `pointers]
      else pure #[]
    -- The last premise of the claim, after `bodyReady`: the setter check of the members at
    -- `calls = false` (`Runtime.declsGuarded false`), by `Eq.refl`, which the kernel evaluates
    -- once (after `Body.kernelTrue` here, so a failing module leaves the route).
    let .forallE _ guardedType conclusion _ := conclusion
      | throwError "counted: unexpected statement of {claim}"
    if conclusion.hasLooseBVars then throwError "counted: unexpected statement of {claim}"
    let some (_, checked, _) := guardedType.eq?
      | throwError "counted: unexpected statement of {claim}"
    unless ← Body.kernelTrue checked do
      throwError "counted: a field store or tag update of a member of the module acts on an object \
        that is not counted since the last call or closure application"
    let membersGuarded ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) guardedType
    let (conclusion, initial) := initialClaim pointed context.inputE inline? conclusion
    let fixed := #[call, code, callees] ++ calleesWith?.toArray ++ #[reads, results]
    let memberCalleesProof ← mkLambdaFVars entries memberCalleesProof
    let proof := initial (mkAppN claim (claimArguments ++ fixed ++
      #[memberCalleesProof] ++ callsProofs.extract 0 (if ownedCalls then 1 else 2) ++
        #[notExternProof, nodupProof] ++ paramsNodupProofs ++ pointers ++
        callsProofs.extract (if ownedCalls then 1 else 2) (if ownedCalls then 2 else 3) ++
        #[← mkLambdaFVars entries (mkAppN (mkConst context.bodyReadyName)
          (#[call] ++ keeps?.toArray ++ applyPremises ++ entries)), membersGuarded]))
    -- The line route's claim at no spine is `ModuleEntryClosureOwnedRefines …`.
    let (proof, conclusion) ← if spines?.isNone && claim.isConstOf
        ``Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines then ownedOfSpines proof
      else pure (proof, conclusion)
    let refines ← hooks.addTheorem context.refinesName
      (← mkForallFVars (fixed ++ keeps?.toArray ++ applyPremises ++ pointers) conclusion)
      (← mkLambdaFVars (fixed ++ keeps?.toArray ++ applyPremises ++ pointers) proof)
      s!"The Clight function of the input `{ns ++ `input}` refines the impure LCNF body of the \
        declaration of `{context.f}`, which applies closure parameters, from every caller whose \
        memory has the counts, stuck counts accepted, and the closure blocks of the source heap, \
        with no room asked for the {increments} nonpersistent increment(s) of the body \
        (`{claimText}` at headroom 0 and {modulesText}, \
        compiler IR → C refinement with the premises {premiseText}): in the model of the top-half \
        primitives with the closure applications `MatchedApplyClosure call` and the partial \
        applications at the arities of the declarations, every terminating run of the body \
        entered with arguments of the parameter types is a `ClosureCountedCallRun` of the \
        function in `clightModel` of {programText} and the runtime \
        {runtimeText} of {programText} at the \
        code map `code`, whose result has the generated type of the declaration's result type."
    let claims := theorems.push (context.refinesName, refines)
    let claims ← if conclusion.isAppOfArity ``ModuleEntryClosureCountedReachedRefines 10 then
        addDirectClaims hooks context increments (allMembers.zip routes) inline? claims
      else pure claims
    unless certified.callerHeaps.get (← getOptions) do
      return { increments, premise := premiseText, theorems := claims }
    -- Keep the entire telescope of the original module, including its call relation
    -- and code map. Only the construction of the caller memory changes.
    let binders := fixed ++ keeps?.toArray ++ applyPremises ++ pointers
    let runs := mkAppN (mkConst context.refinesName) binders
    let arguments := conclusion.getAppArgs
    let placed ← if conclusion.isAppOfArity ``ModuleEntryClosureCountedReachedRefines 10 then
        pure (mkAppN (mkConst ``ModuleEntryClosureCountedReachedRefines.placed)
          (arguments.push runs))
      else if conclusion.isAppOfArity ``ModuleEntryClosureOwnedRootsRefines 15 ||
          conclusion.isAppOfArity ``ModuleEntryClosureOwnedUnkeptRefines 15 then do
        let some fits := roomFits? arguments[12]? |
          return { increments, premise := premiseText, theorems := claims }
        let initial := if conclusion.isAppOf ``ModuleEntryClosureOwnedRootsRefines then
            mkProj ``And 0 (mkProj ``And 0 runs)
          else mkProj ``And 0 runs
        pure (mkAppN (mkConst ``ModuleEntryClosureOwnedRefinesAt.placed)
          (arguments ++ #[mkProj ``And 1 initial, fits]))
      else return { increments, premise := premiseText, theorems := claims }
    let value ← mkLambdaFVars binders placed
    let name := context.refinesName.appendAfter "_placed"
    let cost ← hooks.addTheorem name (← inferType value) value
      s!"The closure claim `{context.refinesName}` from counted placements, including fresh \
        opaque blocks. Owned roots follow the source construction in `OwnedLayout` when required. \
        Callees and code pointers have the original obligations."
    return { increments, premise := premiseText, theorems := claims.push (name, cost) }

/-- The impure body `code` after its leading partial applications. -/
def afterPaps : Code .impure → Code .impure
  | code@(.let declaration next) =>
    if declaration.value matches .pap .. then afterPaps next else code
  | code => code

/-- The members of `module` other than its first whose bodies start with closure applications
(`closureTail?`) or, at the inline-closure header
(`header`), release before partial applications and a return (`releasesBeforePap`) or are one
`cases` block with such a head in an arm (`releasesBeforePapCases`), and, with `applies`, the
members that partially apply among their closure applications (`papsApply`) and those whose first
`let` after their leading partial applications is a full application of a member of this list. The
steps of the line route may call them (`ClosureStep.call`). -/
def closureMembers (module : Module.Context) (header applies : Bool) : List Name :=
  let bodies := module.members.tail.filterMap fun j => do
    let definition ← module.evaluation.definitions[j]?
    let .code code := definition.declaration.value | none
    some (definition.declaration.name, code)
  let applying := bodies.filter fun (_, code) =>
    (closureTail? header code).isSome || applies && papsApply code || header &&
      (releasesBeforePap false code || releasesBeforePapCases code)
  let names := bodies.foldl (init := applying.map (·.1)) fun names _ =>
    if !applies then names else names ++ (bodies.filter fun (name, code) => !names.contains name &&
      match afterPaps code with
      | .let declaration _ => match declaration.value with
        | .fap callee _ => names.contains callee
        | _ => false
      | _ => false).map (·.1)
  bodies.filterMap fun (name, _) => if names.contains name then some name else none

/-- The closure route, the module route and the route of one declaration of the counted route for `f`
(see the module documentation): `some` with the theorems they add, or `none`, with the environment
restored, when they do not take the body. -/
def certifyRoutes? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  attemptOr (limits := false) (do
    let increments ← countedIncs context.codeE
    let calleeNames := if context.papLine && !context.applies then [] else
      (context.module?.map (closureMembers · context.header context.applies)).getD []
    -- A body of the line route that starts with closure applications (`certifyClosure`), at the
    -- inline-closure header with the field projections before them; there, and with links or
    -- calls of such members, a body the closure route does not certify goes on to the module
    -- route. At that header, a body of the line route after partial applications that applies no
    -- closure goes to the closure route when its head releases before them (`papHead?`) or when
    -- it is one `cases` block with such heads in its arms (`papCases?`).
    if context.papLine then
      let (applications, tail) ← closureApplications context.header calleeNames context.codeE
      if applications.isEmpty then
        unless context.header do return none
        let head ← papHead? context.codeE
        let some (steps, rest) ← if head.isSome then pure head else papCases? context.codeE
          | return none
        return some (← certifyClosure hooks context increments steps rest [])
      return some (← certifyClosure hooks context increments applications tail calleeNames)
    let ns := certileanNamespace (← getEnv) context.f
    let note (error : Exception) : TermElabM Unit := stepFails (ns.str "counted closure route") error
    if context.line then
      let (applications, tail) ← releasesAfterApply context.header
        (← closureApplications context.header calleeNames context.codeE)
      -- At the header, a tree of `cases` blocks (`closureApplications` at `nested`, `pathsHead?`),
      -- after field projections, increments and releases when an arm applies a closure.
      if applications.isEmpty && context.header then
        let (steps, tail) ← releasesAfterApply true
          (← closureApplications true calleeNames context.codeE (nested := true))
        let prefixed := steps.back? matches some (.branch ..) &&
          steps.pop.all ClosureStep.beforeApplyCases && steps.any fun
            | .branch _ _ _ _ arms => arms.any (·.2.2.1.any fun
              | .apply .. | .natArithApply .. => true
              | _ => false)
            | _ => false
        if steps matches #[.branch ..] || prefixed then
          if let some outcome ← attempt? (limits := false)
              (certifyClosure hooks context increments steps tail calleeNames) note then
            return some outcome
      unless applications.isEmpty do
        if context.header || context.papTargetsE?.isSome || context.links?.isSome ||
            applications.any fun | .branch .. | .call .. => true | _ => false then
          if let some outcome ← attempt? (limits := false)
              (certifyClosure hooks context increments applications tail calleeNames) note then
            return some outcome
        else
          return some (← certifyClosure hooks context increments applications tail calleeNames)
      -- At the header, a body whose owned head has natural literals and calls of comparisons of
      -- the contract registry before a `cases` block (`contractPrefix?`).
      -- When a `cases` block with blocks in its arms hides the prefix, the read at `nested`.
      if context.header && context.comparisons?.isSome then
        let read (nested : Bool) := do
          releasesAfterApply true (← closureApplications true calleeNames context.codeE
            (contracts := CallResultType.contractNames) (natApplies := true) (nested := nested))
        let (steps, tail) ← read false
        let (steps, tail) ← if (contractPrefix? steps).isSome then pure (steps, tail) else read true
        if let some (steps, rest) := contractPrefix? steps then
          if let some outcome ← attempt? (limits := false)
              (certifyClosure hooks context increments rest tail calleeNames
                (contract? := some steps)) note then
            return some outcome
        else
          -- With no prefix, a tree of `Nat.sub` lets whose arms call comparisons of the contract
          -- registry (`natTreeHead?`, `NatTree.contracts`): the route of an empty prefix.
          let head ← try natTreeHead? calleeNames context.paramsE context.codeE
            catch error =>
              note error
              pure none
          if let some (tree, _) := head then
            unless tree.contracts.isEmpty do
              if let some outcome ← attempt? (limits := false)
                  (certifyClosure hooks context increments steps tail calleeNames
                    (contract? := some #[])) note then
                return some outcome
    if let some module := context.module? then
      let memberIncrements := (module.members.tail.filterMap fun j =>
        match module.evaluation.definitions[j]? with
        | some definition => match definition.declaration.value with
          | .code code => some (codeCountedIncs code)
          | .extern _ => none
        | none => none).sum
      -- Use the same profile criterion as candidate selection. Zero increments still
      -- require the header when a member reads or unboxes a field.
      let profileNeeded := module.members.any fun j =>
        match module.evaluation.definitions[j]? with
        | some definition => match definition.declaration.value with
          | .code code => needsProfile context.header code
          | .extern _ => false
        | none => false
      if increments + memberIncrements == 0 && !profileNeeded then return none
      return some (← certifyModule hooks context module (increments + memberIncrements))
    -- Persistent increments alone are the validator route's (`BodyReadyWith.persistentInc`);
    -- a body with a partial application of another function of the C file is the counted route's
    -- (`BodyProfile.checkPap` holds at `counted = true` only).
    if increments == 0 && context.papTargetsE?.isNone then return none
    -- `BodyProfile.dispatcher` is stated at the header of `Config.lp64Facts`, and another route can have
    -- evaluated `f` at the inline-closure header.
    if ← Module.inputInline context.inputE then
      throwError "the counted route of one declaration has no profile at the inline-closure header"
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
    let guardedE ← guardedProof context.codeE
    let refinesValue := match context.links? with
      | none => mkAppN (mkConst (if context.line
            then ``Closing.Input.LineCalleeReady.entryCountedRefines
            else ``Closing.Input.CalleeReady.entryCountedRefines))
          #[context.inputE, mkConst context.readyName, globalsE, mkConst ``Bool.true,
            mkConst context.bodyReadyName, guardedE]
      | some (linksE, linkedE) =>
        if context.line then
          mkAppN (mkConst ``Closing.Input.LineCalleeReady.entryCountedRefines_linked)
            #[context.inputE, mkConst context.readyName, linksE, linkedE, globalsE,
              mkConst ``Bool.true, mkConst context.bodyReadyName, guardedE]
        else
          let readyE := mkConst context.readyName
          mkAppN (mkConst ``Closing.Input.CalleeEntryReady.entryCountedRefines_linked)
            #[context.inputE,
              mkApp2 (mkConst ``Closing.Input.CalleeReady.toCalleeEntryReady) context.inputE readyE,
              mkApp2 (mkConst ``Closing.Input.CalleeReady.calleeBody) context.inputE readyE,
              linksE, linkedE, globalsE, mkConst ``Bool.true, mkConst context.bodyReadyName,
              guardedE]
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
        the body (`EndToEnd.EntryCountedRefines` at headroom 0, compiler IR → C refinement with the premise \
        {premise}): in the model of the top-half primitives with the \
        partial applications at {aritiesText}, {callsText}, every terminating \
        run of the body entered with arguments of the parameter types is an \
        `EntryCountedCallRun` of the function in `clightModel {context.f}.certified.program \
        (EndToEnd.dispatcher {context.f}.certified.program)` whose result has the generated type \
        of the declaration's result type."
    return some { increments, theorems := #[(context.bodyReadyName, bodyReady)] ++ claims })
    fun error => do
      stepFails ((certileanNamespace (← getEnv) context.f).str "counted route") error
      return none

/-- The counted route for `f`: `certifyRoutes?`. At the pass `context.applies`, first the module
route with the functions that the module partially applies as members (`certifyBuilt`), whose claim
derives their runs; then `certifyRoutes?`; then, when a body of the module of `f` applies a closure
(`appliesAnywhere`), the module route with closure applications (`certifyApplied`). `some` with the
theorems it adds, or `none`, with the environment and the messages restored, when it does not take
the body. At that pass the claims of the last two have the runs of the closures that the module
builds as a premise (`builtHooks`). -/
def certify? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  unless context.applies do return ← certifyRoutes? hooks context
  let ns := certileanNamespace (← getEnv) context.f
  if context.closed?.isSome then
    if let some outcome ← attempt? (limits := false) (certifyBuilt hooks context)
        (stepFails (ns.str "counted route with the built closures") ·) then
      return some outcome
  let hooks := builtHooks hooks context
  if let some outcome ← certifyRoutes? hooks context then return some outcome
  let callees : List (Code .impure) := match context.module? with
    | some module => module.members.tail.filterMap fun j =>
      match module.evaluation.definitions[j]? with
      | some definition => match definition.declaration.value with
        | .code code => some code
        | .extern _ => none
      | none => none
    | none => []
  attemptOr (limits := false) (do
    let applied ← codeApplies context.codeE
    unless applied || callees.any appliesAnywhere do return none
    let increments := (← countedIncs context.codeE) + (callees.map codeCountedIncs).sum
    return some (← certifyApplied hooks context increments))
    fun error => do
      stepFails (ns.str "counted route with closure applications") error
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
