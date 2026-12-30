/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Entry
public import CertiLean.EndToEnd.Closing.Joined.Module
public import CertiLean.Tactic.Certify.Calls

/-!
# The joined module route of `certilean`

A body of the join route with call `let`s (`Closing.Input.CalleeEntryReady`) that calls other
functions of the C file is certified with those functions as one module, as on the module route
(`Tactic.Certify.Module`), with members whose bodies may declare join points. For each member `g`
other than `f` the route adds its input `f.certified.callee.g.input` (`Module.addMemberInput`) and
its entry facts `f.certified.callee.g.ready` (`Closing.Input.CalleeEntryReady`, by the indexed
checks of `Closing.Input.of_joinedEntryChecks`). Every member's body, `f`'s included, then has
the facts `JoinStepsBody` with the call `let`s of `JoinCallStep.check` over the call table of the
module, shared as `f.certified.joined_table` with one target per member and one per header row
(one kernel evaluation of `Closing.Input.joinStepsBodyWith`), so its declaration is a
`JoinedModuleCallee` of the module
(`Closing.Input.CalleeEntryReady.joinCallsModuleCallee_check`), and `f.certified.refines`, stated as
`ModuleCallRefines` over the module's declarations, comes from
`Closing.moduleCallRefinesAt_of_joinedMembers` over the links `f.certified.links` of the header
rows (none when there is no row).

The body check of a member other than `f` is the theorem `f.certified.callee.g.join_body`. When the
kernel rejects it (a body with an object `cases`, a reference count instruction or a field read,
which `Closing.Input.joinStepsBodyWith` does not take), the member may be of the line route:
`f.certified.callee.g.ready` is then its `Closing.Input.LineCalleeReady` (`Module.addLineReady`),
its body is certified over the same call table by one kernel evaluation of
`BodyModule.validate` (`Module.memberBodyReady`), and its `ReadyCallee` is an `EntriesCallee`
(`ReadyCallee.entriesCallee`), whose body may also call a member with a void parameter.

When the module route (`Module.certify`) does not take a module with a member whose body declares a
join point, the route takes it with `f` of the line route (`line`): `f.certified.ready` is then the
`Closing.Input.LineCalleeReady` of the line route and the body of `f` is certified like that of a
member of the line route. Before the kernel steps, the selection leaves such a module to the route
when the body validator's search leaves holes only in the members with join points
(`lineCandidate`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.JoinedModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Check a member with the proof `locals` of distinctness of local C names.
The indexed checks agree with the original entry checks. -/
def addEntryWithNames (hooks : Module.Hooks) (context : Module.Context)
    (name readyName : Name) (input locals : Expr) : TermElabM Nat :=
  hooks.addTheorem readyName (mkApp (mkConst ``Closing.Input.CalleeEntryReady) input)
    (mkApp3 (mkConst ``Closing.Input.of_joinedEntryChecks) input locals
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)))
    s!"The declaration of `{name}`, a member of the module of `{context.f}`, has the entry facts \
      of the join route with call `let`s (`Closing.Input.CalleeEntryReady`), by the indexed \
      checks of `Closing.Input.of_joinedEntryChecks`."

/-- Check the first entry of a joined module, including the indexed
distinctness test for the local C names of the recording. -/
def addEntryReady (hooks : Module.Hooks) (context : Module.Context) (name readyName : Name)
    (inputE : Expr) : TermElabM Nat :=
  addEntryWithNames hooks context name readyName inputE
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/--
The joined module route for `f` (see the module docstring), where `ready` is the readiness of the
input of `f`: its `Closing.Input.CalleeEntryReady` or, when `line` holds, its
`Closing.Input.LineCalleeReady`, with the body of `f` certified like that of a member of the line
route. It adds the inputs, the body checks or line bodies and the entry facts of the members other
than `f`, the line body of `f` when `line` holds and `f.certified.refines`, and returns the names of
the theorems with the kernel's heartbeats. It throws when a member is of neither the join route with
call `let`s nor the line route.
-/
def certify (hooks : Module.Hooks) (context : Module.Context) (ready : Expr) (line : Bool) :
    TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let trueE := mkConst ``Bool.true
  let reflE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) trueE
  -- `Eq.refl true` at the type `e = true` (an expected-type hint, which the kernel checks).
  let isTrue (e : Expr) : Expr :=
    mkApp2 (mkConst ``id [Level.zero])
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e trueE) reflE
  let mut costs : Array (Name × Nat) := #[]
  let mut members : Array Module.Member :=
    #[{ name := context.f, input := mkConst (ns ++ `input), ready,
        bodyReady := ns ++ `body_ready }]
  -- The inputs of the other members; their readiness `ready` comes with their body (below).
  for j in context.members.tail do
    let (name, calleeNs, inputE) ← Module.addMemberInput hooks context false j
    members := members.push
      { name, input := inputE, ready := mkConst (calleeNs ++ `ready),
        bodyReady := calleeNs ++ `body_ready }
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let (linksE, linkedE) := context.links?.getD
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let functionsE := mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE linksE
  let first := members[0]!
  let firstEntry ← Module.entryReady ready
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) first.input
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  -- The call table over `program`: one target per member, then the header targets.
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ context.headerNames
  let firstProgramE := mkApp (mkConst ``Closing.Input.program) first.input
  -- Each target carries its proof of lookup and placement. All inputs have the same program
  -- by reduction, so the kernel can check these proofs once and reuse the table for every body.
  let targets := memberTargetsOf firstProgramE ++
    context.headerTargets firstProgramE functionsE namesNodupE
  let targetType := mkApp2 (mkConst ``CallTarget) firstProgramE functionsE
  let table := mkApp3 (mkConst ``BodyModule.ofTargets) firstProgramE functionsE
    (← mkListLit targetType targets)
  let tableName := ns ++ `joined_table
  hooks.addDefinition tableName (← inferType table) table
    s!"The checked call table shared by the members of the joined module of `{context.f}`."
  let moduleE := mkConst tableName
  let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) firstProgramE
  let idsE := mkConst ``EndToEnd.dispatcherIds
  -- `fun member => Nonempty (EntriesCallee ... member.declaration) ∨
  -- Nonempty (JoinedModuleCallee ... member.declaration)` over the program of `f`.
  let nonemptyOf (structureName : Name) (declaration : Expr) : Expr :=
    mkApp (mkConst ``Nonempty [1])
      (mkAppN (mkConst structureName)
        #[firstProgramE, runtimeE, idsE, declarationsE, primitivesE, functionsE, declaration])
  let calleeType (declaration : Expr) : Expr :=
    mkApp2 (mkConst ``Or) (nonemptyOf ``EntriesCallee declaration)
      (nonemptyOf ``JoinedModuleCallee declaration)
  let p ← withLocalDeclD `member inputType fun member =>
    mkLambdaFVars #[member] (calleeType (mkApp (mkConst ``Closing.Input.declaration) member))
  let mut callees : List (Expr × Expr) := []
  for i in [0:members.size] do
    let member := members[i]!
    -- The member's program: that of `f` up to unfolding.
    let programE := mkApp (mkConst ``Closing.Input.program) member.input
    let profileE ← Module.profileAtInput member.input
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let profileArguments := (← inferType profileE).getAppArgs
    let extraCheckE := mkAppN (mkConst ``JoinCallStep.check)
      (profileArguments.push functionsE ++
        #[profileE, moduleE, declarationsE,
          mkApp (mkConst ``Closing.Input.directContext) member.input,
          mkApp (mkConst ``Closing.Input.function) member.input])
    let arityE := mkApp (mkConst ``Closing.lineArity)
      (mkApp (mkConst ``Closing.Input.directContext) member.input)
    let bodyCheck :=
      mkAppN (mkConst ``Closing.Input.joinStepsBodyWith) #[member.input, extraCheckE, arityE]
    -- `profile.field.isSome = true` for a header field of the profile, which the kernel decides.
    let headerIsSome (field : Name) : MetaM Expr := do
      let value := mkAppN (mkConst field) (profileArguments.push profileE)
      let type := (← whnfR (← inferType value)).appArg!
      return isTrue (mkApp2 (mkConst ``Option.isSome [0]) type value)
    let declarationE := mkApp (mkConst ``Closing.Input.declaration) member.input
    let joinedCallee (checkedE : Expr) : MetaM Expr := do
      return mkApp3 (mkConst ``Or.inr) (nonemptyOf ``EntriesCallee declarationE)
        (nonemptyOf ``JoinedModuleCallee declarationE)
        (mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinCallsModuleCallee_check)
          #[member.input, member.ready, declarationsE, functionsE, profileE, moduleE, checkedE,
            Module.lookupOf member, ← headerIsSome ``BodyProfile.scalarBoxHeader,
            ← headerIsSome ``BodyProfile.setterHeader])
    if i == 0 && !line then
      callees := callees ++ [(member.input, ← joinedCallee (isTrue bodyCheck))]
      continue
    if i != 0 then
      -- A member other than `f`: its body check as a theorem, else the line route.
      let readyName := member.ready.constName!
      let joinBodyName := readyName.modifyBase Name.getPrefix ++ `join_body
      let joined? ← try
          some <$> hooks.addTheorem joinBodyName
            (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) bodyCheck trueE) reflE
            s!"The body of `{member.name}`, a member of the module of `{context.f}`, passes the \
              body check of the join route with call `let`s over the call table of the module \
              (`Closing.Input.joinStepsBodyWith` with `JoinCallStep.check`), by the kernel's \
              reduction to `true`."
        catch error =>
          stepFails joinBodyName error
          pure none
      if let some heartbeats := joined? then
        costs := costs.push (joinBodyName, heartbeats)
        let same ← mkEqRefl (mkApp (mkConst ``Closing.Input.recording) member.input)
        let locals := mkApp4 (mkConst ``Closing.Input.localNamesIndexed_of_entry)
          member.input first.input same firstEntry
        let heartbeats ← addEntryWithNames hooks context member.name readyName member.input locals
        costs := costs.push (readyName, heartbeats)
        callees := callees ++ [(member.input, ← joinedCallee (mkConst joinBodyName))]
        continue
      let heartbeats ← try Module.addLineReady hooks context member.name readyName member.input
        catch error =>
          stepFails readyName error
          throwError "the member {member.name} is neither of the join route with call `let`s nor of \
            the line route"
      costs := costs.push (readyName, heartbeats)
    -- A member of the line route, `f` when `line` holds: its `ReadyCallee`
    -- (`Module.memberBodyReady`), as an `EntriesCallee`.
    let (readyCallee, heartbeats) ← Module.memberBodyReady hooks member
      (mkApp (mkConst ``Closing.Input.programCertificate) member.input) programE
      (mkApp (mkConst ``EndToEnd.dispatcher) programE) idsE profileE moduleE declarationsE
      primitivesE functionsE targetNames fun witness =>
        s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified \
          over its generated callee (`CalleeBodyReady`) in the module of the declarations \
          `{ns ++ `callee}`s with `{context.f}` and the function map \
          `Closing.moduleLinkedFunctions`: one kernel evaluation of `BodyModule.validate` under \
          the profile `BodyProfile.dispatcher` on the witness `{witness}` \
          (`BodyModule.validate_sound`)."
    costs := costs.push (member.bodyReady, heartbeats)
    let arguments := (← inferType readyCallee).getAppArgs
    let entriesE := mkAppN (mkConst ``ReadyCallee.entriesCallee)
      (arguments ++ #[readyCallee,
        ← mkEqRefl (mkApp (mkConst ``Concrete.CheckedProgram.input) arguments[8]!)])
    callees := callees ++ [(member.input,
      mkApp3 (mkConst ``Or.inl) (nonemptyOf ``EntriesCallee declarationE)
        (nonemptyOf ``JoinedModuleCallee declarationE)
        (mkApp2 (mkConst ``Nonempty.intro [1]) (nonemptyOf ``EntriesCallee declarationE).appArg!
          entriesE))]
  let calleesE ← Module.forallMem inputType p callees
  -- The checked entry of each member already excludes all modeled extern names.
  let refinesType ← Meta.instantiateForall
    (← inferType (mkConst ``Closing.moduleCallRefinesAt_of_joinedMembers))
    #[first.input, membersE, linksE, linkedE, runtimeE, idsE]
  let .forallE _ _ (.forallE _ notExternType _ _) _ := refinesType
    | throwError "unexpected statement {refinesType}"
  let notExtern ← Module.notExterns notExternType (members.toList.map fun m => (m.input, m.ready))
  let tail ← mkListLit inputType (members.toList.tail.map (·.input))
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
  let codeE := mkConst (ns ++ `code)
  let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) codeE
  let value := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
  let refinesName := ns ++ `refines
  let type := mkAppN (mkConst ``ModuleCallRefines)
    #[mkConst (ns ++ `program), declarationsE, mkConst (ns ++ `function),
      mkConst (ns ++ `declaration), codeE]
  let proof := mkAppN (mkConst ``Closing.moduleCallRefinesAt_of_joinedMembers)
    #[first.input, membersE, linksE, linkedE, runtimeE, idsE, calleesE, notExtern, first.input,
      mem, value, Module.lookupOf first]
  let heartbeats ← hooks.addTheorem refinesName type proof
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls of \
      the module of `{context.f}` and its callees closed (`EndToEnd.ModuleCallRefines`), where \
      the bodies of the members may declare join points: every member's body has the facts \
      `JoinStepsBody` with the call `let`s of `JoinCallStep.check` over the call table of the \
      module (one kernel evaluation of `Closing.Input.joinStepsBodyWith` per member), so its \
      declaration is a `JoinedModuleCallee` of the module \
      (`Closing.Input.CalleeEntryReady.joinCallsModuleCallee_check`), or, for a member of the \
      line route, its body is certified by `BodyModule.validate` and its declaration is an \
      `EntriesCallee` of the module (`ReadyCallee.entriesCallee`) \
      (`Closing.moduleCallRefinesAt_of_joinedMembers`; compiler IR → C refinement)."
  costs := costs.push (refinesName, heartbeats)
  return costs

/-- Certify a joined module inside a call certificate. The caller supplies the
checked recording, evaluation and members. Its definition hook must check that
any existing aliases agree with the expressions requested here. The same
header rows and links are used as in the ordinary module route. -/
def atCallInput (hooks : Module.Hooks) (f : Name) (evaluation : Evaluation)
    (index : Nat) (members : List Nat) : TermElabM Unit := do
  let ns := certileanNamespace (← getEnv) f
  let input := mkConst (ns ++ `input)
  let record := mkConst (ns ++ `record)
  let evaluated := mkConst (ns ++ `evaluation)
  let valid := mkConst (ns ++ `valid)
  let checks := mkConst (ns ++ `checks)
  hooks.addDefinition (ns ++ `input) (mkConst ``Closing.Input)
    (← callsInputOf record evaluated valid checks index) s!"The checked C definition of `{f}`."
  for (suffix, projection) in [(`program, ``Closing.Input.program), (`function, ``Closing.Input.function),
      (`declaration, ``Closing.Input.declaration), (`code, ``Closing.Input.code)] do
    let value := mkApp (mkConst projection) input
    hooks.addDefinition (ns ++ suffix) (← inferType value) value s!"The checked {suffix} of `{f}`."
  let headers ← Calls.lineHeaders evaluation index input
  let links? ← if headers.isEmpty then pure none else do
    let (links, linked) ← Calls.headerLinks headers
    let name := ns ++ `links
    hooks.addDefinition name (mkApp (mkConst ``List [0]) Calls.linkType) links
      s!"The header functions linked with the module of `{f}`."
    pure (some (mkConst name, Calls.externLinked headers (mkConst name) linked))
  let context : Module.Context := {
    f, evaluation, members, recordE := record, evaluationE := evaluated, validE := valid
    checksE := checks, evaluationBits := evaluated, evaluationBitsEq := ← mkEqRefl evaluated
    headerNames := (headers.map fun header => some header.row.function).toArray
    headerTargets := fun program functions distinct =>
      headers.map (·.target program functions distinct)
    links? }
  let readyName := ns ++ `ready
  discard <| addEntryReady hooks context f readyName input
  discard <| certify hooks context (mkConst readyName) false

/-- Whether every node of an impure LCNF body, through its join bodies and its alternatives, is a
`let`, a `jp`, a `jmp`, a `cases` or a `return`: `JoinBodyReady.check` with no leaf, the body check
of the join route with call `let`s (`Closing.Input.joinStepsBodyWith`), rejects every other node
(an increment, a decrement, a setter, a `del`, a local function or `unreach`). -/
partial def joinNodes : Code .impure → Bool
  | .let _ next => joinNodes next
  | .jp declaration next => joinNodes declaration.value && joinNodes next
  | .cases cases => cases.alts.all fun alternative => joinNodes alternative.getCode
  | .jmp .. | .return _ => true
  | _ => false

/-- Whether the module `module` of a body `code` of the line route (`Module.memberBodies?`) has
a member other than `f` whose body declares a join point, every member body that declares a join
point has only the nodes of the join route with call `let`s (`joinNodes`), and the witness search
of the body validator without node checks with the call targets of the module and `headerNames`
(`Module.holeFreeAt` at `counted`) leaves no hole in `code` and in the bodies of the other members
that declare no join point: a module that `certify` with `line` may take, whose members with join
points the body validator does not take. -/
def lineCandidate (module : Option (Array (Option Name) × List (Code .impure)))
    (headerNames : Array (Option Name)) (code : Code .impure) : MetaM Bool := do
  let some (targetNames, bodies) := module | return false
  let joinFree := bodies.filter CodeJoinFree.check
  return joinFree.length < bodies.length &&
    bodies.all (fun body => CodeJoinFree.check body || joinNodes body) &&
    (← Module.holeFreeAt true (targetNames ++ headerNames) (code :: joinFree))

/-- `certify`, or the first line of the message of its exception, with the environment before
it, when it throws. -/
def attempt? (hooks : Module.Hooks) (context : Module.Context) (ready : Expr) (line : Bool) :
    TermElabM (Except String (Array (Name × Nat))) := do
  attemptOr (limits := false) (.ok <$> certify hooks context ready line)
    fun error =>
      return .error (((← error.toMessageData.toString).splitOn "\n").headD "")

end CertiLean.Tactic.Certify.JoinedModule
