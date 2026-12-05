/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Runtime.Contract.Module
import LeanCodegen.Tactic.Codegen.NatToIntCalls
import LeanCodegen.Tactic.Header.Contract

/-!
# The contract route of `certify_codegen` for a module with members

A body of the line route that calls other functions of its C file, where some body of the module
calls a comparison of the contract registry, is not on the module route (`Tactic.Codegen.Module`):
the search over `BodyProfile.dispatcher` leaves a hole at each comparison. It is not on the
single-declaration contract route either: that route closes the calls of `[declaration]` alone, so
a call of another function of the C file is a hole there.

This route takes such a body (`candidate`): every body of the module passes
`ContractLine.check [] []`, none calls `Int.ofNat`, and one of them calls a comparison of the
registry. Its members are those
of the module route (`Module.members?`), with their inputs and readiness theorems for the line
route (`Module.addMembers`), evaluated with the inline-closure header when a body of the module
projects or unboxes an object (`Module.projects`), as on the single-declaration contract route.
Each member's body is certified at every entry world and entry heap by one kernel evaluation of
`BodyModule.validate` under the contract profile (`ContractHeader.runtimeProfileOf`, at the
header of the input's certificate), over the function map `Closing.Input.contractModuleFunctions`
and a call table with one target per member, then the header targets and the comparison, `ofNat`
and `ofInt` targets of the single-declaration route (`BodyModule.validate_sound`).
`f.codegen.refines` states `ContractModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`, or at the header
`HeaderContractModuleCallRefines`, from `contractModuleCallRefinesTied_linked` at the data runtime
layers over `dispatcherBase` at the generated-main projection identifiers (`headerRuntime`).
`Int.ofNat` is not a call target of this route. `attempt` runs `certify` and keeps its error, which
`rejection` adds to the rejection of a candidate that the route does not take (a member whose
witness has holes under the contract profile, such as a member that calls an extern without a
contract or a header row); `keptFailure` keeps that error in the rejection that the decision without
the shaped routes gives a candidate at the inline-closure header.
-/

namespace LeanCodegen.Tactic.Codegen.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the contract module route, and then whether its module is evaluated with the inline-closure
header: `f` reaches other definitions with impure bodies (`Module.memberBodies?`), every body of
the module passes `ContractLine.check [] []` (a body may call a member), no body calls `Int.ofNat`
(`Module.codeCalls`; it is not a call target of this route, and the call route at the dispatcher
takes it, `Calls.dispatcherNodes`), one of them calls a comparison of the contract registry
(`ContractHeader.callsContract`), and the header is taken when one of them projects or unboxes an
object (`Module.projects`). -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) :
    Option Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.findIdx? (·.declaration.name == f) with
    | some index =>
      match evaluation.definitions[index]?, Module.members? evaluation index,
          Module.memberBodies? evaluation index with
      | some definition, some members, some (_, bodies) =>
        match definition.declaration.value with
        | .code code =>
          let all := code :: bodies
          if all.length == members.length && all.all (ContractLine.check [] []) &&
              !all.any (fun body => (Module.codeCalls body).contains ``Int.ofNat) &&
              all.any ContractHeader.callsContract then
            some (all.any Module.projects)
          else none
        | _ => none
      | _, _, _ => none
    | none => none
  | _ => none

/-- The selection of the contract route over the input `inputE` of the evaluation `evaluation`,
with the inline-closure header if `header`: the comparison, `ofNat` and `ofInt` nodes of the
lowered file (`Calls.contractNodes`, `Calls.ofNatNodes`, `Calls.ofIntNodes`), the selection
`Closing.ContractSelection` with no `ofBitVec` kind selected and its slices
(`Closing.ContractSelection.Slices`), and `lean_nat_to_int` not selected
(`Calls.natToIntSelection`): the nodes, the selection, its slices, and the selection of
`lean_nat_to_int` with its slice. -/
def selection (evaluation : Evaluation) (inputE programE namesNodupE : Expr) (header : Bool) :
    MetaM (List Calls.ContractNode × List Calls.OfNatNode × List Calls.OfIntNode × Expr × Expr ×
      Expr × Expr) := do
  let (intSelectedE, intSlicedE) ← Calls.natToIntSelection programE none
  let nodes ← Calls.contractNodes evaluation inputE header
  let ofNatNodes ← Calls.ofNatNodes evaluation inputE header
  let ofIntNodes ← Calls.ofIntNodes evaluation inputE header
  let (selectedE, idsE, slicesE) ← Calls.contractSelection nodes programE namesNodupE
    (ofNat := !ofNatNodes.isEmpty || !ofIntNodes.isEmpty)
  let (ofNatSelectedE, ofNatIdsE, ofNatSlicesE) ←
    Calls.ofNatSelection ofNatNodes programE namesNodupE
  let (ofIntSelectedE, ofIntIdsE, scalarToInt64E, ofIntSlicesE) ←
    Calls.ofIntSelection ofIntNodes programE namesNodupE
  let kindType := mkConst ``Source.ScalarKind
  let ofBitVecSelectedE ← withLocalDeclD `kind kindType fun kind =>
    mkLambdaFVars #[kind] (mkConst ``Bool.false)
  let ofBitVecIdsE ← withLocalDeclD `kind kindType fun kind =>
    mkLambdaFVars #[kind] (mkConst ``EmitC.OfNatClight.sliceIdentifiers)
  let ofBitVecMkE := mkConst ``Contract.OfBitVec.mkIdentifiers
  let decIdsE := mkConst ``Contract.OfBitVec.decIdentifiers
  let ofBitVecSlicesE ← withLocalDeclD `kind kindType fun kind => do
    withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun chosen => do
      mkLambdaFVars #[kind, chosen] (← mkAppOptM ``absurd
        #[none, mkAppN (mkConst ``Contract.OfBitVec.OfBitVecSlice)
            #[programE, kind, mkConst ``EmitC.OfNatClight.sliceIdentifiers,
              mkApp ofBitVecMkE kind, decIdsE],
          chosen, mkConst ``Bool.false_ne_true])
  let selectionE := mkAppN (mkConst ``Closing.ContractSelection.mk)
    #[selectedE, idsE, ofNatSelectedE, ofNatIdsE, ofIntSelectedE, ofIntIdsE, scalarToInt64E,
      ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE]
  let slicedE := mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
    #[selectionE, programE, slicesE, ofNatSlicesE, ofIntSlicesE, ofBitVecSlicesE]
  return (nodes, ofNatNodes, ofIntNodes, selectionE, slicedE, intSelectedE, intSlicedE)

/-- The claim of the route and the theorem that states it: at the inline-closure header
(`header`), `EndToEnd.HeaderContractModuleCallRefines` and
`Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked` (at the arguments of
`headerRuntime`), and otherwise `EndToEnd.ContractModuleCallRefines` and
`Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`. -/
def claimNames (header : Bool) : Name × Name :=
  if header then
    (``EndToEnd.HeaderContractModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked)
  else
    (``EndToEnd.ContractModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked)

/-- The runtime, the projection identifiers and the proof of the `lean_is_scalar` layer at which
`Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked` states
`EndToEnd.HeaderContractModuleCallRefines` over the program `programE`: the arguments of
`ContractModuleCallRefinesTied` in the definition of the claim, the data runtime layers over
`dispatcherBase` at the generated-main projection identifiers, whose `lean_is_scalar` layer is
`DataRuntimeIncludes.dataRuntime`. -/
def headerRuntime (programE : Expr) : MetaM (Array Expr) := do
  let info ← getConstInfo ``EndToEnd.HeaderContractModuleCallRefines
  let body ← lambdaTelescope info.value! fun parameters body => do
    let some programParameter := parameters[0]? | throwError "unexpected claim {info.value!}"
    return body.replaceFVar programParameter programE
  let arguments := body.getAppArgs
  let some runtimeE := arguments[1]? | throwError "unexpected claim {body}"
  let some idsE := arguments[2]? | throwError "unexpected claim {body}"
  let includesE := mkAppN (mkConst ``DataRuntimeIncludes.dataRuntime) runtimeE.getAppArgs
  let isScalarE := mkApp4 (mkConst ``DataRuntimeIncludes.isScalar) runtimeE programE idsE includesE
  return #[runtimeE, idsE, isScalarE]

/-- The documentation of the theorem `CalleeBodyReady` of the body of the member `name` of the
module of `f` on the contract module route, at the inline-closure header if `header`, on the
witness `witness`. -/
def bodyReadyDoc (header : Bool) (f name : Name) (witness : Format) : String :=
  s!"The body of `{name}`, a member of the module of `{f}`, is certified over its generated \
    callee (`CalleeBodyReady`) at every entry world and entry heap, for the runtime \
    `EndToEnd.{ContractHeader.runtimeText header}` with the contracts of the registry comparisons \
    and the top-half primitives with the partial applications at the arities of the module, in \
    the module of the declarations `{f ++ `codegen ++ `callee}`s with `{f}` and the function map \
    `Closing.Input.contractModuleFunctions`: one kernel evaluation of `BodyModule.validate` under \
    the profile `BodyProfile.{if header then "headerContract" else "contract"}` on the witness \
    `{witness}` (`BodyModule.validate_sound`)."

/-- The documentation of the claim of the route (`claimNames`) for the declaration `declaration`
of `f` in the namespace `ns`, at the inline-closure header if `header`. -/
def refinesDoc (header : Bool) (ns f declaration : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with the calls of the \
    module of `{f}` and its callees closed under the contracts \
    (`EndToEnd.{if header then "Header" else ""}ContractModuleCallRefines`, an instance of \
    `EndToEnd.ContractModuleCallRefinesTied`, level 1 under the contract scope): for every entry \
    world `entry` and entry heap `entryHeap`, every terminating run of the body in the model of \
    the top-half primitives whose calls of a member run its body is a `ClightCallRunAt (MpzTied \
    (MpzGhost.withWord entry entryHeap) entry)` of the function in `clightModel {ns ++ `program} \
    (EndToEnd.{ContractHeader.runtimeText header} {ns ++ `program} entry entryHeap)`: a \
    `ClightCallRun` from every caller world that extends `entry` and whose memory the ghost ties \
    to the source heap of the caller (`MpzTied`) to such a world. The ghost's word reading is a \
    satisfiability model of the contracts, not the runtime MPZ layout (`MpzGhost.withWord`)."

/-- The type of the next premise of the statement `type` after the arguments `arguments`. -/
def binderAt (type : Expr) (arguments : Array Expr) : MetaM Expr := do
  let .forallE _ binder _ _ ← Meta.instantiateForall type arguments
    | throwError "unexpected statement {type}"
  return binder

/-- The predicate `p` of a premise `∀ x ∈ list, p x`. -/
def memPredicate (type : Expr) : MetaM Expr := do
  let .forallE name domain (.forallE _ _ body _) info := type
    | throwError "unexpected premise {type}"
  if body.hasLooseBVar 0 then throwError "unexpected premise {type}"
  return .lam name domain (body.lowerLooseBVars 1 1) info

/--
The contract module route for `f` (see the module docstring), with the inline-closure header if
`header`, the header nodes `headers` of the module (`Calls.lineHeaders`) and their links `linksE`
with the proof `linkedE` of `∀ link ∈ links, Header.ExternLink link.1 link.2`. It adds the inputs,
readiness theorems and `CalleeBodyReady` theorems of the members and `f.codegen.refines`, and
returns the names of the theorems with the kernel's heartbeats. It throws when a member is not of
the line route or when the body validator does not certify a member's body.
-/
def certify (hooks : Module.Hooks) (context : Module.Context) (header : Bool)
    (headers : List Calls.HeaderNode) (linksE linkedE : Expr) :
    TermElabM (Array (Name × Nat)) := do
  let ns := context.f ++ `codegen
  let inputType := mkConst ``Closing.Input
  let inputE := mkConst (ns ++ `input)
  let programE := mkConst (ns ++ `program)
  let (callees, calleeCosts) ← Module.addMembers hooks context header
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Module.Member :=
    #[{ name := context.f, input := inputE, ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  let first := members[0]!
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``LeanCodegen.Runtime.Primitives.withPartialApply)
    (mkConst ``LeanCodegen.Source.Model.prims) globalsE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let (nodes, ofNatNodes, ofIntNodes, selectionE, slicedE, intSelectedE, intSlicedE) ←
    selection context.evaluation inputE programE namesNodupE header
  let functionsE := mkAppN (mkConst ``Closing.Input.contractModuleFunctions)
    #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE]
  -- The call table over a program: one target per member, then the header targets, then the
  -- targets of the comparisons and of the `ofNat` and `ofInt` functions.
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ headers.map (·.target program functionsE namesNodupE) ++
      nodes.flatMap (·.targets program functionsE namesNodupE) ++
      ofNatNodes.flatMap (·.targets program functionsE namesNodupE) ++
      ofIntNodes.flatMap (·.targets program functionsE namesNodupE)
  let targetNames := members.map (fun member => some member.name) ++
    (headers.map fun header => some header.row.function).toArray ++
    (nodes.flatMap fun node => node.names.map some).toArray ++
    (ofNatNodes.flatMap fun node => node.names.map some).toArray ++
    (ofIntNodes.flatMap fun node => node.names.map some).toArray
  let blockAllocation := mkConst ``BlockAllocation
  let heapType := mkConst ``LeanCodegen.Runtime.Heap
  -- `CalleeBodyReady` of each member at every entry world and entry heap.
  for member in members do
    let programM := mkApp (mkConst ``Closing.Input.program) member.input
    let certificateM := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let codeM := mkApp (mkConst ``Closing.Input.code) member.input
    let targetType := mkApp2 (mkConst ``CallTarget) programM functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programM functionsE
      (← mkListLit targetType (targets programM))
    let (type, value, witness) ←
      withLocalDeclD `entry blockAllocation fun entry =>
      withLocalDeclD `entryHeap heapType fun entryHeap => do
        -- At a filtered input, the profile at the header of its certificate
        -- (`ContractHeader.runtimeProfileOf`, `Module.profileAtInput`).
        let (runtimeE, profileE) ←
          ContractHeader.runtimeProfileOf header member.input programM globalsE entry entryHeap
        let calleeE ← Module.generatedCalleeE true member.input member.ready programM runtimeE
        let searchContext : Body.SearchContext :=
          { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
            targetNames, checkNodes := false }
        let (witness, holes) ← (Body.search searchContext codeM).run #[]
        unless holes.isEmpty do
          throwError "the witness {Body.witnessFormat witness} of the member {member.name} has \
            holes under the contract profile"
        let witnessE ← Body.witnessExpr witness
        let valid ← mkAppM ``BodyModule.validate
          #[profileE, moduleE, declarationsE, calleeE, witnessE, codeM]
        let idsE := (← inferType profileE).getAppArgs[2]!
        let type ← mkAppM ``CalleeBodyReady
          #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
            calleeE, codeM]
        let goal ← mkFreshExprMVar type
        Body.applyWith goal.mvarId! ``BodyModule.validate_sound
          #[← mkExpectedTypeHint
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
            (← mkEq valid (mkConst ``Bool.true))]
        let value ← instantiateMVars goal
        return (← mkForallFVars #[entry, entryHeap] type,
          ← mkLambdaFVars #[entry, entryHeap] value, Body.witnessFormat witness)
    -- The inline-closure header has no filtered input (`Closing.Input.unfiltered_of_inline`).
    let filteredText ← if header then pure "" else
      pure (Module.profileDoc (← Module.inputFiltered member.input) "BodyProfile.contract")
    let heartbeats ← hooks.addTheorem member.bodyReady type value
      (bodyReadyDoc header context.f member.name witness ++ filteredText)
    costs := costs.push (member.bodyReady, heartbeats)
  let (claim, claimTheorem) := claimNames header
  let entryReadyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) inputE
    first.ready
  let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
  let claimType ← inferType (mkConst claimTheorem)
  -- `callees`: at every entry world and entry heap, `Nonempty (ReadyCallee ...)` of every
  -- declaration of the module, at the predicate of the premise of the claim theorem, from the
  -- proof for every member over the program of `f` (`Closing.Input.LineCalleeReady.readyCallee`)
  -- by `List.forall_mem_map`.
  let runtimeArguments ← if header then headerRuntime programE else pure #[]
  let arguments := #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
    #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE]
  let calleesType ← binderAt claimType arguments
  let declarationOf := mkConst ``Closing.Input.declaration
  let calleesE ←
    withLocalDeclD `entry blockAllocation fun entry =>
    withLocalDeclD `entryHeap heapType fun entryHeap => do
      let p ← memPredicate (← Meta.instantiateForall calleesType #[entry, entryHeap])
      let pMember ← withLocalDeclD `member inputType fun member =>
        mkLambdaFVars #[member] (mkApp p (mkApp declarationOf member)).headBeta
      let proofs ← members.toList.mapM fun member => do
        let programM := mkApp (mkConst ``Closing.Input.program) member.input
        let (runtimeM, profileM) ←
          ContractHeader.runtimeProfileOf header member.input programM globalsE entry entryHeap
        let idsM := (← inferType profileM).getAppArgs[2]!
        let readyCallee := mkAppN (mkConst ``Closing.Input.LineCalleeReady.readyCallee)
          #[member.input, member.ready, programM, runtimeM, idsM, declarationsE, primitivesE,
            functionsE, Module.lookupOf member, mkApp2 (mkConst member.bodyReady) entry entryHeap]
        let .app (.const ``Nonempty _) type := (mkApp pMember member.input).headBeta
          | throwError "unexpected premise {calleesType}"
        return (member.input, mkApp2 (mkConst ``Nonempty.intro [1]) type readyCallee)
      let mapped ← mkAppOptM ``List.forall_mem_map
        #[none, none, some declarationOf, some membersE, some p]
      mkLambdaFVars #[entry, entryHeap]
        (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType pMember proofs])
  -- `notExtern`, decided by the kernel; `lines` by `Closing.Input.contractModuleLines` from the
  -- bodies of the members (`rfl`) and the readiness of each member (`values`).
  let arguments := arguments.push calleesE
  let notExtern ← mkDecideProof (← binderAt claimType arguments)
  let arguments := arguments ++ #[notExtern, excludedE]
  let linesOf := mkApp2 (mkConst ``Closing.Input.contractModuleLines) membersE excludedE
  let linesOfType ← inferType linesOf
  let memberLines ← Module.forallMem inputType (← memPredicate (← binderAt linesOfType #[]))
    (members.toList.map fun member =>
      (member.input, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
        (mkConst ``Bool.true)))
  let value (member : Module.Member) :=
    mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) member.input
      (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) member.input
        member.ready)
  let values ← Module.forallMem inputType
    (← memPredicate (← binderAt linesOfType #[memberLines]))
    (members.toList.map fun member => (member.input, value member))
  let arguments := arguments.push (mkApp2 linesOf memberLines values)
  -- `declaration ∈ members.map Input.declaration` at the declaration of `f`, the head of the list.
  let firstDeclaration := mkApp declarationOf first.input
  let declarationType ← inferType firstDeclaration
  let tail ← mkListLit declarationType
    (members.toList.tail.map fun member => mkApp declarationOf member.input)
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) declarationType firstDeclaration tail
  let refinesName := ns ++ `refines
  let type := mkAppN (mkConst claim)
    #[programE, declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration),
      mkConst (ns ++ `code)]
  let proof := mkAppN (mkConst claimTheorem) (arguments ++
    #[firstDeclaration, mem, mkApp (mkConst ``Closing.Input.code) first.input, value first,
      mkApp (mkConst ``Closing.Input.function) first.input, Module.lookupOf first])
  let heartbeats ← hooks.addTheorem refinesName type proof
    (refinesDoc header ns context.f (ns ++ `declaration))
  costs := costs.push (refinesName, heartbeats)
  return costs

/-- `certify`, with the environment restored when it throws: the names of the theorems with the
kernel's heartbeats, or the error, which says why the route does not take `context.f` (a member's
witness with holes under the contract profile names the member). -/
def attempt (hooks : Module.Hooks) (context : Module.Context) (header : Bool)
    (headers : List Calls.HeaderNode) (linksE linkedE : Expr) :
    TermElabM (Except String (Array (Name × Nat))) := do
  let env ← getEnv
  try
    return .ok (← certify hooks context header headers linksE linkedE)
  catch error =>
    setEnv env
    return .error (← error.toMessageData.toString)

/-- The text between the reason of a rejection and the error of the route (`rejection`). -/
def failureMark : String := "; the contract module route fails: "

/-- The reason `reason` of the rejection of a candidate of the route, with the error of the
route's `attempt` (`attempt?`) when the route was tried and failed, so that the report names the
member the route does not take: `reason` itself when the route was not tried. -/
def rejection {α : Type} (attempt? : Option (Except String α)) (reason : String) : String :=
  match attempt? with
  | some (.error error) => reason ++ failureMark ++ error
  | _ => reason

/-- The reason `reason` of a rejection without the shaped routes (`certifyRecordedCosting`), with
the error of the contract module route that the rejection `first?` with them gives
(`rejection`), so that a candidate at the inline-closure header that the route does not take
keeps the member the route does not take: `reason` itself when `first?` has no such error. -/
def keptFailure (first? : Option String) (reason : String) : String :=
  match first?.map (·.splitOn failureMark) with
  | some (_ :: error :: rest) =>
    if (reason.splitOn failureMark).length > 1 then reason
    else reason ++ failureMark ++ failureMark.intercalate (error :: rest)
  | _ => reason

end LeanCodegen.Tactic.Codegen.ContractModule
