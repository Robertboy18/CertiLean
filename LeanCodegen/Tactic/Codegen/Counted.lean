/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.Counted
import LeanCodegen.Tactic.Codegen.Module

/-!
# The counted route of `certify_codegen`

A body of the validator route (`Closing.Input.CalleeReady`) or of its line route
(`Closing.Input.LineCalleeReady`) with a nonpersistent increment `inc x n c false` anywhere in it,
which `BodyModule.validate` rejects, is certified at claim level 1 with a premise on the caller's
memory when it passes `BodyModule.validateAt` at `counted = true`: each nonpersistent increment
adds at most `LEAN_RC_INC_MAX` (`n ≤ 0x10000`) and every other node passes the check of the
validator. `certify?` searches the witness of the whole body (`Body.search` with
`counted := true`) and adds

* `f.codegen.body_ready`: `CalleeBodyReadyAt … true` of the body, for the runtime
  `EndToEnd.dispatcher f.codegen.program` and the profile `BodyProfile.dispatcher`, whose counts
  are the reference-count layer of the runtime (`DataRuntimeIncludes.refCount`) and the increment
  declarations of the LP64 header (`EndToEnd.lp64OwnershipHeader`), by one kernel evaluation of
  `BodyModule.validateAt` (`BodyModule.validateAt_sound`);
* `f.codegen.refines`: `EndToEnd.EntryCountedRefines` at headroom 0, whatever the counts of the
  nonpersistent increments (`CalleeReady.entryCountedRefines` or
  `LineCalleeReady.entryCountedRefines`): the increments ask no room, since a count without room
  ends `RefCount.stuck`, and the calls of the model are primitive calls of modeled externs,
  which the function map of the input does not map (`CountedCallsRefine.of_eq_none`).

When the body calls functions of `lean.h` with a header row (`Calls.lineHeaders`), they are the
call targets of the search, as on the callee route, the function map is
`Closing.Input.linkedFunctions f.codegen.input f.codegen.links`, and `refines` comes from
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
theorem of the body of every member, and `f.codegen.refines`: `EndToEnd.ModuleEntryCountedRefines`
at headroom 0, the refinement of the body with the calls of the module closed, from
`Closing.moduleEntryCountedRefines` or `Closing.moduleEntryCountedRefines_linked` (the calls of the
members are counted runs at headroom 0 by the knot of `ReadySignaturesAt.countedCallsRefine`), with
the same premise. When the members partially apply definitions of the C file that are not members
(`Module.memberPapTargets`), the partial applications are at the arities of the members and of these
(as `papTargetsE?` for one declaration), and `f.codegen.refines` is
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
`f.codegen.refines` is `EndToEnd.ModuleEntryCountedRefinesAt` at the header program, runtime and
projection identifiers (`Closing.moduleEntryCountedRefinesAt_linked`).
-/

namespace LeanCodegen.Tactic.Codegen.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- The premise of the claim of the counted route (`Heap.CountsReady 0` of the source state and
the memory at the entry), as the report states it. -/
def premise : String :=
  "CountsReady 0 at the entry: for every object of the source heap, of any kind, the m_rc word at \
    byte 0 of its block encodes its count, a stuck count (RefCount.stuck) by a word of the drop \
    band, and the word is a writable int32 location; no room for increments is asked. The claim \
    is about one thread: the semantics has no interleaving, so updates of a shared count by other \
    threads are not modeled"

/-- The data of the route for `f`. The constants `input`, `ready`, `program`, `function`,
`declaration` and `code` under `f.codegen` exist, and `ready` is the `LineCalleeReady` of `input`
when `line` holds and its `CalleeReady` otherwise. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- Whether the body is on the line route. -/
  line : Bool
  /-- `f.codegen.input`. -/
  inputE : Expr
  /-- `f.codegen.program`. -/
  programE : Expr
  /-- `f.codegen.function`. -/
  functionE : Expr
  /-- `f.codegen.declaration`. -/
  paramsE : Expr
  /-- `f.codegen.code`. -/
  codeE : Expr
  /-- `f.codegen.ready`. -/
  readyName : Name
  /-- `f.codegen.body_ready`. -/
  bodyReadyName : Name
  /-- `f.codegen.refines`. -/
  refinesName : Name
  /-- The names of the header-table call targets (`Calls.lineHeaders`). -/
  headerNames : Array (Option Name) := #[]
  /-- Their `CallTarget`s over a program, a function map and the distinct definition names of the
  program. -/
  headerTargets : Expr → Expr → Expr → List Expr := fun _ _ _ => []
  /-- With header targets, the links `f.codegen.links` of `Closing.Input.linkedFunctions`, a
  `List (Name × Clight.Function)`, and the proof of `∀ link ∈ links, Header.ExternLink link.1
  link.2`. -/
  links? : Option (Expr × Expr) := none
  /-- On the module route, for a body of the line route whose calls of other definitions of the C
  file the route may take (`takesCalls`), the data of `Module.certify`: the route then certifies
  the bodies of all members of the module at `counted = true` (`certifyModule`). -/
  module? : Option Module.Context := none
  /-- On the module route, whether `f.codegen.input` and the inputs of the members are evaluated
  with the inline-closure header (`Config.lp64InlineClosure`): `certifyModule` then certifies the
  bodies under the profile `BodyProfile.header`, which has the facts of the projections and
  unboxings (`Module.projects`) that `BodyProfile.dispatcher` lacks, and states the claim at
  `Closing.Input.headerProgram` and `Closing.Input.headerRuntime`. -/
  header : Bool := false
  /-- The declarations of the other definitions of the C file that the body partially applies, a
  `List (Decl .impure)` (`Evaluation.declarationsAt` at `Module.papTargets`), or `none` when it
  applies none: the route states its claims with the partial applications at the arities of the
  declaration and of these. -/
  papTargetsE? : Option Expr := none

/-- The theorems of the route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- The number of nonpersistent increments of the body. -/
  increments : Nat
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)

/-- The number of nonpersistent increments `inc x n c false` of the body `code`, through its `let`,
`inc`, `dec`, `sset`, `uset` and `cases` nodes, as the kernel's head normal forms show; other
nodes and persistence flags that do not reduce to a literal add none. -/
partial def countedIncs (code : Expr) : MetaM Nat := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.inc, #[_, _, _, _, persistent, next, _]) =>
      let here := if (← Body.kernelWhnf persistent).isConstOf ``Bool.false then 1 else 0
      return here + (← countedIncs next)
  | (``Code.dec, #[_, _, _, _, _, _, next, _]) => countedIncs next
  | (``Code.let, #[_, _, next]) => countedIncs next
  | (``Code.sset, arguments) =>
      if h : 6 < arguments.size then countedIncs arguments[6] else return 0
  | (``Code.uset, arguments) =>
      if h : 4 < arguments.size then countedIncs arguments[4] else return 0
  | (``Code.cases, #[_, cases]) =>
      let cases ← Body.kernelWhnf cases
      let #[_, _, _, _, alternatives] := cases.getAppArgs | return 0
      let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
      alternatives.foldlM (init := 0) fun total alternative => do
        return total + (← countedIncs (← mkAppM ``Alt.getCode #[alternative]))
  | _ => return 0

/-- The number of nonpersistent increments `inc x n c false` of an impure LCNF body, through all
its nodes. -/
partial def codeCountedIncs : Code .impure → Nat
  | .inc _ _ _ persistent next _ => (if persistent then 0 else 1) + codeCountedIncs next
  | .let _ next | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .setTag _ _ next _ | .del _ next _ | .dec _ _ _ _ _ next _ => codeCountedIncs next
  | .fun declaration next _ | .jp declaration next =>
      codeCountedIncs declaration.value + codeCountedIncs next
  | .cases cases =>
      cases.alts.foldl (fun total alternative => total + codeCountedIncs alternative.getCode) 0
  | .jmp .. | .return _ | .unreach _ => 0

/-- Whether every decrement of an impure LCNF body is persistent (`dec x n c true k`): the body
validator certifies no other, at either value of `counted`
(`BodyModule.checkAt_rc_dec_nonpersistent`). -/
partial def persistentDecs : Code .impure → Bool
  | .dec _ _ _ persistent _ next _ => persistent && persistentDecs next
  | .let _ next | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .setTag _ _ next _ | .del _ next _ | .inc _ _ _ _ next _ => persistentDecs next
  | .fun declaration next _ | .jp declaration next =>
      persistentDecs declaration.value && persistentDecs next
  | .cases cases => cases.alts.all fun alternative => persistentDecs alternative.getCode
  | .jmp .. | .return _ | .unreach _ => true

/-- Whether the counted route may take the calls of the impure body `code` of the definition
`index` of `evaluation` on the module route: `index` reaches another definition, or `alone`
holds and the module is `index` alone (`Module.memberBodies?`), the bodies of the members have a
nonpersistent increment (`codeCountedIncs`) or a partial application
(`Module.codePartialApplications`; without either they are the module route's,
`Module.takesCalls`) and no nonpersistent decrement (`persistentDecs`), and the search of
`Module.holeFreeAt true` with one call target per member and the call targets `headerNames` after
them leaves no hole in these bodies. -/
def takesCalls (evaluation : Evaluation) (index : Nat) (code : Code .impure)
    (headerNames : Array (Option Name) := #[]) (alone : Bool := false) : MetaM Bool := do
  let some (targetNames, bodies) := Module.memberBodies? evaluation index alone | return false
  if !(code :: bodies).any fun body =>
      codeCountedIncs body != 0 || !(Module.codePartialApplications body).isEmpty then
    return false
  if !(code :: bodies).all persistentDecs then return false
  Module.holeFreeAt true (targetNames ++ headerNames) (code :: bodies)

/--
The inputs and readiness theorems of the members of the module of `f` other than `f`, as
`Module.addMembers`, each with whether it is of the line route: a member that is not of the line
route (`Closing.lineValueCheck` rejects a partial application) gets the readiness of the validator
route, `f.codegen.callee.g.ready : Closing.Input.CalleeReady`, whose bodies may partially apply
functions (`ProjectedLineReady`), from the kernel's reduction of `Closing.Input.calleeCheck` to
`true` (`Closing.Input.of_calleeCheck_of_evaluation_eq`). It throws when a member is of neither
route.
-/
def addMembers (hooks : Module.Hooks) (module : Module.Context) (inline : Bool) :
    TermElabM (Array (Module.Member × Bool) × Array (Name × Nat)) := do
  let mut costs : Array (Name × Nat) := #[]
  let mut members : Array (Module.Member × Bool) := #[]
  for j in module.members.tail do
    let (name, calleeNs, inputE) ← Module.addMemberInput hooks module inline j
    let readyName := calleeNs ++ `ready
    let (line, heartbeats) ← try
        pure (true, ← Module.addLineReady hooks module name readyName inputE)
      catch _ => try
          pure (false, ← hooks.addTheorem readyName
            (mkApp (mkConst ``Closing.Input.CalleeReady) inputE)
            (mkAppN (mkConst ``Closing.Input.of_calleeCheck_of_evaluation_eq)
              #[inputE, module.evaluationBits, module.evaluationBitsEq,
                mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
            s!"The body of `{name}`, a member of the module of `{module.f}`, is ready for the \
              validator route (`Closing.Input.CalleeReady`), from the kernel's reduction of \
              `Closing.Input.calleeCheck` to `true`.")
        catch _ => throwError "the member {name} is of neither the line nor the validator route"
    costs := costs.push (readyName, heartbeats)
    members := members.push
      ({ name, input := inputE, ready := mkConst readyName, bodyReady := calleeNs ++ `body_ready },
        line)
  return (members, costs)

/--
The counted route on the module route for `f` (see the module documentation), with `increments`
nonpersistent increments in the bodies of the members: it adds the inputs and readiness theorems
of the members other than `f` (`addMembers`, of the line or the validator route), the
`CalleeBodyReadyAt … true` theorem of the body of every member over the generated callee
`Closing.Input.CalleeEntryReady.callee` of its readiness, in the module of the members with the
function map `Closing.moduleFunctions` (or `Closing.moduleLinkedFunctions` with the links), one call
target per member and the header targets after them, by one kernel evaluation of
`BodyModule.validateAt` at `counted = true` each (`BodyModule.validateAt_sound`), and
`f.codegen.refines`, `EndToEnd.ModuleEntryCountedRefines` at headroom 0
(`Closing.moduleEntryCountedRefines` or `Closing.moduleEntryCountedRefines_linked`); when the
members partially apply functions of the C file that are not members (`Module.memberPapTargets`),
the bodies are certified under the partial applications at the arities of the members and of these,
and `f.codegen.refines` is `EndToEnd.ModuleEntryCountedRefinesWith` at these arities
(`Closing.moduleEntryCountedRefinesWith_linked`). It throws when a member is of neither route or, at
the inline-closure header, not of the line route, when the search leaves a hole in the body of a
member or when the kernel rejects a check. At the inline-closure header (`context.header`), it adds
`f.codegen.inline_closure` and states the claims at the header program, runtime and projection
identifiers under the profile `BodyProfile.header` (`Closing.moduleEntryCountedRefinesAt_linked`).
-/
def certifyModule (hooks : Module.Hooks) (context : Context) (module : Module.Context)
    (increments : Nat) : TermElabM Outcome := do
  let ns := context.f ++ `codegen
  let inputType := mkConst ``Closing.Input
  let (callees, calleeCosts) ← addMembers hooks module context.header
  let mut theorems : Array (Name × Nat) := calleeCosts
  -- At the inline-closure header (`context.header`), its proof `f.codegen.inline_closure`.
  let inline? ← if context.header then do
      unless context.line do throwError "counted: {context.f} is not of the line route"
      let inlineName := ns ++ `inline_closure
      let heartbeats ← hooks.addTheorem inlineName
        (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) context.inputE)
          (mkConst ``Bool.true))
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure \
          header (`Config.lp64InlineClosure`)."
      pure (some (inlineName, heartbeats))
    else pure none
  if let some inline := inline? then theorems := theorems.push inline
  let inline? := inline?.map fun (inlineName, _) => mkConst inlineName
  let members : Array Module.Member :=
    #[{ name := context.f, input := context.inputE, ready := mkConst context.readyName,
        bodyReady := context.bodyReadyName }] ++ callees.map (·.1)
  -- Whether each member is of the line route: `f` when `context.line` holds.
  let lines : Array Bool := #[context.line] ++ callees.map (·.2)
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  -- The functions of the C file that the members partially apply and that are not members
  -- (`Module.memberPapTargets`): with some, the arities are those of the members and of these,
  -- and the claim is `ModuleEntryCountedRefinesWith`
  -- (`Closing.moduleEntryCountedRefinesWith_linked`).
  let papTargets := Module.memberPapTargets module.evaluation module.members
  let globalsE ← match papTargets with
    | [] => pure (mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE)
    | targets => do
      let targetsE := mkApp2 (mkConst ``Evaluation.declarationsAt) module.evaluationE
        (toExpr targets)
      pure (mkApp (mkConst ``GlobalInfo.ofDecls)
        (← mkAppM ``List.append #[declarationsE, targetsE]))
  let primitivesE := mkApp2 (mkConst ``LeanCodegen.Runtime.Primitives.withPartialApply)
    (mkConst ``LeanCodegen.Source.Model.prims) globalsE
  -- At the header or with pap targets, the links are those of `module.links?` or none, at the
  -- statement of `Closing.moduleEntryCountedRefinesAt_linked` or
  -- `Closing.moduleEntryCountedRefinesWith_linked`.
  let linkPair? ← match module.links? with
    | some links => pure (some links)
    | none =>
      if inline?.isNone && papTargets.isEmpty then pure none else do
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
      if papTargets.isEmpty then none else
        let programE := mkApp (mkConst ``Closing.Input.program) first.input
        some (programE, mkApp (mkConst ``EndToEnd.dispatcher) programE,
          mkConst ``EndToEnd.dispatcherIds)
  let atConst := if papTargets.isEmpty then ``Closing.moduleEntryCountedRefinesAt_linked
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
  let countedArguments := if papTargets.isEmpty then #[mkConst ``Bool.true]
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
  let refinesType := match headerProfile?, papTargets with
    | some (programE, runtimeE, idsE, _), [] =>
      mkAppN (mkConst ``ModuleEntryCountedRefinesAt)
        #[programE, runtimeE, idsE, declarationsE, context.functionE, context.paramsE,
          context.codeE, mkNatLit 0]
    | some (programE, runtimeE, idsE, _), _ =>
      mkAppN (mkConst ``ModuleEntryCountedRefinesWith)
        #[programE, runtimeE, idsE, globalsE, declarationsE, context.functionE, context.paramsE,
          context.codeE, mkNatLit 0]
    | none, [] =>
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
  let callsText := if papTargets.isEmpty then callsText else
    callsText ++ ", and whose partial applications allocate closures at the arities of the \
      members and of the functions of the C file they partially apply"
  let (programText, claimText, modelText) := if inline?.isSome then
      ("the program of its C file checked against the inline-closure header",
        if papTargets.isEmpty then "EndToEnd.ModuleEntryCountedRefinesAt"
        else "EndToEnd.ModuleEntryCountedRefinesWith",
        s!"`clightModel (Closing.Input.headerProgram {ns ++ `input} {ns ++ `inline_closure}) \
          (Closing.Input.headerRuntime {ns ++ `input} {ns ++ `inline_closure})`, over the data \
          runtime layers over `EndToEnd.dispatcherBase` at the generated-main projection \
          identifiers,")
    else (s!"the program `{context.f}.codegen.program`",
      if papTargets.isEmpty then "EndToEnd.ModuleEntryCountedRefines"
      else "EndToEnd.ModuleEntryCountedRefinesWith",
      s!"`clightModel {context.f}.codegen.program (EndToEnd.dispatcher \
        {context.f}.codegen.program)`")
  let refines ← hooks.addTheorem context.refinesName refinesType refinesValue
    s!"The Clight function `{context.f}.codegen.function` of {programText} refines the impure \
      LCNF body `{context.f}.codegen.code` of \
      the declaration of `{context.f}` with the calls of the module of `{context.f}` and its \
      callees closed, from every caller whose memory has the counts, stuck counts accepted, \
      with no room asked for the {increments} nonpersistent increment(s) of the bodies of the \
      module (`{claimText}` at headroom 0, claim level 1 with the premise \
      {premise}): in the model of the top-half primitives {callsText}, every terminating run of \
      the body entered with arguments of the parameter types is an `EntryCountedCallRun` of the \
      function in {modelText} whose result has the generated type of the declaration's \
      result type."
  theorems := theorems.push (context.refinesName, refines)
  return { increments, theorems }

/-- The counted route for `f` (see the module documentation): `some` with the theorems it adds,
or `none`, with the environment restored, when it does not take the body. -/
def certify? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  let env ← getEnv
  try
    let increments ← countedIncs context.codeE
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
        "the arities of the declaration and of the functions of the C file it partially applies"
      else "the arities of the declaration"
    let primitivesE := mkApp2 (mkConst ``LeanCodegen.Runtime.Primitives.withPartialApply)
      (mkConst ``LeanCodegen.Source.Model.prims) globalsE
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
      s!"The body `{context.f}.codegen.code` of `{context.f}`, with {increments} nonpersistent \
        increment(s), is certified over the generated callee of its declaration with counts \
        (`CalleeBodyReadyAt … true`), for the runtime `EndToEnd.dispatcher \
        {context.f}.codegen.program` and the top-half primitives with the partial applications \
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
          header row run their Clight functions `{context.f}.codegen.links`" else
        "whose calls are the primitive calls"
    let refines ← hooks.addTheorem context.refinesName refinesType refinesValue
      s!"The Clight function `{context.f}.codegen.function` of the program \
        `{context.f}.codegen.program` refines the impure LCNF body `{context.f}.codegen.code` \
        of the declaration of `{context.f}` from every caller whose memory has the counts, stuck \
        counts accepted, with no room asked for the {increments} nonpersistent increment(s) of \
        the body (`EndToEnd.EntryCountedRefines` at headroom 0, claim level 1 with the premise \
        {premise}): in the model of the top-half primitives with the \
        partial applications at {aritiesText}, {callsText}, every terminating \
        run of the body entered with arguments of the parameter types is an \
        `EntryCountedCallRun` of the function in `clightModel {context.f}.codegen.program \
        (EndToEnd.dispatcher {context.f}.codegen.program)` whose result has the generated type \
        of the declaration's result type."
    return some
      { increments := increments
        theorems := #[(context.bodyReadyName, bodyReady), (context.refinesName, refines)] }
  catch _ =>
    setEnv env
    return none

/--
Why the counted route does not take a partial application `let x := pap g ys` of the body `code`
of a definition of the C file whose definitions have the declarations `declarations`, or `none`.
`BodyProfile.checkPap` takes it only when every argument is a variable or erased (EmitC passes
`lean_box(0)` for an erased one; the counted profile has the header of `lean_box`) and the
arities of the profile (`GlobalInfo.ofDecls` of the declaration and of the other definitions of
the C file that the body partially applies) give `g` its number of parameters, which is above
the number of arguments and below `2 ^ 16`; so `g` is a definition of the C file. The other routes
of the validator leave a hole at every partial application, so a body with such a `let` ends in
G.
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
declarations of its definitions; `none` when the evaluation failed. -/
def papRejection? (compiled : Except Evaluation.Error Evaluation) (index : Nat) :
    Option String := do
  let .ok evaluation := compiled | none
  let .code code := (← evaluation.definitions[index]?).declaration.value | none
  papReason? (evaluation.definitions.map (·.declaration)) code

end LeanCodegen.Tactic.Codegen.Counted
