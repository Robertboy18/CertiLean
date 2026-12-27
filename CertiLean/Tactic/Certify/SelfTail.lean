/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.SelfTailModule
public import CertiLean.Simulation.Concrete.Body.SelfTailCheck
public import CertiLean.Tactic.Certify.Calls

/-!
# The self tail module route of `certilean`

A body of the line route (`Closing.Input.LineCalleeReady`) whose module has a self call in tail
position (`moduleTailCalls`) is certified over the module of its definition (`Module.members?` with
`alone`): the definition first, then the other definitions it reaches, as on the module route
(`Tactic.Certify.Module`). The emitter writes each self call in tail position
(`Closing.selfTailCall`) as assignments of the parameters and a jump to the start of the
function, so the module route's witness, whose node at such a call is a `call` node that
`BodyModule.checkCall` rejects, does not pass the validator. For each member with a self call in
tail position (`tailCalls`) this route takes the search's witness at the call table of the module
route with a `hole` at each of them (`tailHoles`), and adds the member's `body_ready`, the body
certified at `tails = true` over its generated callee, from one kernel evaluation of
`BodyModule.checkAt` and one of `BodyProfile.checkSelfTails` (`BodyModule.checkAt_sound_selfTails`,
`addBodyReady`). The other members are certified as on the module route (`Module.addMembers`,
`Module.memberBodyReady`). `f.certified.refines` is stated as `ModuleCallRefines` over the
declarations of the module, at the links `f.certified.links` of the header-table functions that the
bodies call (or none), from `Closing.selfTailsModuleCallRefines_at`, with one `SelfTailCallee`
per member with a self call in tail position.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.SelfTail

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether the impure body has a self call of `current` in tail position (`Closing.selfTailCall`).
-/
partial def tailCall (current : Name) : Code .impure → Bool
  | .let declaration next => Closing.selfTailCall current declaration next || tailCall current next
  | .fun declaration next _ | .jp declaration next =>
      tailCall current declaration.value || tailCall current next
  | .cases cases => cases.alts.any fun alternative => tailCall current alternative.getCode
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => tailCall current next
  | .jmp .. | .return _ | .unreach _ => false

/-- Whether the impure body of the definition `index` of `evaluation` has a self call in tail
position (`tailCall`). -/
def tailCalls (evaluation : Evaluation) (index : Nat) : Bool :=
  match evaluation.definitions[index]? with
  | some definition => match definition.declaration.value with
    | .code code => tailCall definition.declaration.name code
    | .extern _ => false
  | none => false

/-- The witness `witness` of the body `code` with each `call` node at a self call of `current` in
tail position (`Closing.selfTailCall`) replaced by a `hole`, which `BodyProfile.checkSelfTails`
certifies. The walk follows `BodyWitness.holes`. -/
partial def tailHoles (current : Name) : BodyWitness → Code .impure → BodyWitness
  | .call index next, .let declaration rest =>
      if Closing.selfTailCall current declaration rest then .hole
      else .call index (tailHoles current next rest)
  | .value next, .let _ rest => .value (tailHoles current next rest)
  | .setters next, .let declaration rest =>
      .setters (tailHoles current next (ScalarSetChain.strip declaration.fvarId rest))
  | .pap next, .let _ rest => .pap (tailHoles current next rest)
  | .read next, .let _ rest => .read (tailHoles current next rest)
  | .once index next, .let _ rest => .once index (tailHoles current next rest)
  | .arrayCall next, .let _ rest => .arrayCall (tailHoles current next rest)
  | .rowCall index next, .let _ rest => .rowCall index (tailHoles current next rest)
  | .isShared next, .let _ rest => .isShared (tailHoles current next rest)
  | .apply next, .let _ rest => .apply (tailHoles current next rest)
  | .objectSet next, .oset _ _ _ rest _ => .objectSet (tailHoles current next rest)
  | .setTag next, .setTag _ _ rest _ => .setTag (tailHoles current next rest)
  | .rc next, .inc _ _ _ _ rest => .rc (tailHoles current next rest)
  | .rc next, .dec _ _ _ _ _ rest => .rc (tailHoles current next rest)
  | .cases arms, .cases (.mk _ _ _ alternatives) =>
      .cases (List.zipWith (fun arm alternative => tailHoles current arm alternative.getCode) arms
        alternatives.toList)
  | witness, _ => witness

/--
The theorem `member.bodyReady` that the body `code` of the member `member` (the definition of `f`)
is certified with its self calls in tail position over its generated callee at the program
`programE` and the runtime interface `runtimeE` (`CalleeBodyReadyWith` at `tails = true`), in the
module `declarationsE` with the call table `moduleE`: from one kernel evaluation of
`BodyModule.checkAt` under the profile `profileE` on the witness of `Body.search` with a `hole` at
each self call in tail position (`tailHoles`) and one of `BodyProfile.checkSelfTails` at its holes
(`BodyModule.checkAt_sound_selfTails`), with the kernel's heartbeats. `moduleText` names the module
in the docstring. It throws when the body has no self call in tail position or when the kernel
rejects a check.
-/
def addBodyReady (hooks : Module.Hooks) (f : Name) (member : Module.Member) (code : Code .impure)
    (certificateE programE runtimeE idsE profileE moduleE declarationsE primitivesE
      functionsE : Expr)
    (targetNames : Array (Option Name)) (filteredText moduleText : String) :
    TermElabM Nat := do
  let calleeE ← Module.generatedCalleeE true member.input member.ready programE runtimeE
  let codeE := mkApp (mkConst ``Closing.Input.code) member.input
  let searchContext : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
      targetNames, checkNodes := false }
  let (searched, _) ← (Body.search searchContext codeE).run #[]
  let witness := tailHoles f searched code
  if (witness.holes code).isEmpty then
    throwError "the body of {f} has no self call in tail position"
  let witnessE ← Body.witnessExpr witness
  let trueProof (check : Expr) : MetaM Expr := do
    mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq check (mkConst ``Bool.true))
  let checked ← mkAppM ``BodyModule.checkAt
    #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.false, witnessE, codeE]
  let tailsChecked ← mkAppM ``BodyProfile.checkSelfTails #[profileE, calleeE, witnessE, codeE]
  unless ← Body.kernelTrue tailsChecked do
    throwError "a body under a hole of the witness {Body.witnessFormat witness} is not a self \
      call in tail position that the emitter writes in place with the parameters assigned in \
      order (`selfTailCheck`) or through temporaries (`selfTailBufferedCheck`)"
  -- `CalleeBodyReadyWith … false [] [] true false code`: `CalleeBodyReady … code` unfolded, at
  -- `tails = true`.
  let readyType ← mkAppM ``CalleeBodyReady
    #[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE, calleeE,
      codeE]
  let some unfolded ← whnfUntil readyType ``CalleeBodyReadyWith
    | throwError "cannot unfold{indentExpr readyType}"
  unless unfolded.isAppOfArity ``CalleeBodyReadyWith 21 do
    throwError "unexpected statement{indentExpr unfolded}"
  let type := mkAppN unfolded.getAppFn (unfolded.getAppArgs.set! 18 (mkConst ``Bool.true))
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId! ``BodyModule.checkAt_sound_selfTails
    #[← trueProof checked, ← trueProof tailsChecked]
  let bodyReadyProof ← instantiateMVars goal
  let bodyReadyDoc := s!"The body of `{f}` is certified with its self calls in tail \
    position over its generated callee (`CalleeBodyReadyWith` at `tails = true`) in {moduleText} \
    with the function map `Closing.moduleLinkedFunctions`: one kernel \
    evaluation of `BodyModule.checkAt` under the profile `BodyProfile.dispatcher` on the witness \
    `{Body.witnessFormat witness}` and one of `BodyProfile.checkSelfTails` at its holes \
    (`BodyModule.checkAt_sound_selfTails`).{filteredText}"
  try hooks.addTheorem member.bodyReady type bodyReadyProof bodyReadyDoc
    catch error =>
      stepFails member.bodyReady error
      throwError "the kernel rejects the witness {Body.witnessFormat witness} of the body \
        (`BodyModule.checkAt`)"

/-- Whether a member of the module `members` of `evaluation` has a self call in tail position
(`tailCalls`). -/
def moduleTailCalls (evaluation : Evaluation) (members : List Nat) : Bool :=
  members.any (tailCalls evaluation)

/--
The self tail module route for `f` (see the module docstring): `context.members` is the module of
`f`, `f` first. It adds the inputs and readiness theorems of the other members
(`Module.addMembers`), the theorem `body_ready` of every member: at `tails = true` for a member
with a self call in tail position (`addBodyReady`), its `CalleeBodyReady` otherwise
(`Module.memberBodyReady`), and `f.certified.refines`, and returns the names of the theorems with the
kernel's heartbeats. It throws when no member has a self call in tail position, when a witness has
a hole at another node, when a member is not of the line route or when the kernel rejects a
check.
-/
def certify (hooks : Module.Hooks) (context : Module.Context) : TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  unless moduleTailCalls context.evaluation context.members do
    throwError "no member of the module of {context.f} has a self call in tail position"
  let inputType := mkConst ``Closing.Input
  let inputE := mkConst (ns ++ `input)
  let readyE := mkConst (ns ++ `ready)
  let member : Module.Member :=
    { name := context.f, input := inputE, ready := readyE, bodyReady := ns ++ `body_ready }
  let (callees, calleeCosts) ← Module.addMembers hooks context false
  let members := #[member] ++ callees
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let (linksE, linkedE) := context.links?.getD
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let functionsE := mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE linksE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  -- The call table over a program: one target per member, `f` first, then the header targets.
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ context.headerTargets program functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ context.headerNames
  let moduleText := if callees.isEmpty then "the module of its declaration alone"
    else s!"the module of `{context.f}` and its callees"
  let rootProgramE := mkApp (mkConst ``Closing.Input.program) inputE
  let rootRuntimeE := mkApp (mkConst ``EndToEnd.dispatcher) rootProgramE
  let idsE := mkConst ``EndToEnd.dispatcherIds
  let mut costs : Array (Name × Nat) := calleeCosts
  let mut readyCallees : List (Expr × Expr) := []
  -- The members with a self call in tail position: the member, its index among the members and
  -- its `SelfTailCallee` over the program and runtime of `f`.
  let mut tails : Array (Module.Member × Nat × Expr) := #[]
  for (current, j, k) in members.toList.zip (context.members.zip (List.range members.size)) do
    -- The member's program, runtime and certificate: those of `f` up to unfolding.
    let programE := mkApp (mkConst ``Closing.Input.program) current.input
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) current.input
    let profileE ← Module.profileAtInput current.input
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let filteredText :=
      Module.profileDoc (← Module.inputFiltered current.input) "BodyProfile.dispatcher"
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType (targets programE))
    if tailCalls context.evaluation j then
      let some definition := context.evaluation.definitions[j]?
        | throwError "no definition {j} in the evaluation"
      let .code code := definition.declaration.value
        | throwError "the definition {j} has no impure body"
      let heartbeats ← addBodyReady hooks current.name current code certificateE programE
        runtimeE idsE profileE moduleE declarationsE primitivesE functionsE targetNames
        filteredText moduleText
      costs := costs.push (current.bodyReady, heartbeats)
      tails := tails.push
        (current, k, ← Module.selfTailCalleeE current rootProgramE rootRuntimeE)
    else
      let (readyCallee, heartbeats) ← Module.memberBodyReady hooks current certificateE programE
        runtimeE idsE profileE moduleE declarationsE primitivesE functionsE targetNames
        fun witness =>
          s!"The body of `{current.name}`, a member of the module of `{context.f}`, is \
            certified over its generated callee (`CalleeBodyReady`) in the module of the \
            declarations `{ns ++ `callee}`s with `{context.f}` and the function map \
            `Closing.moduleLinkedFunctions`: one kernel evaluation of `BodyModule.validate` \
            under the profile `BodyProfile.dispatcher` on the witness `{witness}` \
            (`BodyModule.validate_sound`).{filteredText}"
      costs := costs.push (current.bodyReady, heartbeats)
      readyCallees := readyCallees ++ [(current.input, readyCallee)]
  let refinesName := ns ++ `refines
  let refinesStatement := mkAppN (mkConst ``ModuleCallRefines)
    #[mkConst (ns ++ `program), declarationsE, mkConst (ns ++ `function),
      mkConst (ns ++ `declaration), mkConst (ns ++ `code)]
  let callsText := if callees.isEmpty then s!"`{context.f}`" else "a member"
  let refinesDoc (closing : String) : String :=
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls of \
      {moduleText} closed (`EndToEnd.ModuleCallRefines`): in the model of the top-half \
      primitives whose calls of {callsText} run its body, every terminating run of the body \
      entered with arguments of the parameter types is a `ClightCallRun` of the function in \
      `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` whose result has \
      the generated type of the declaration's result type (compiler IR → C refinement), from its self tail \
      calls (`{closing}`)."
  let tailType := mkApp2 (mkConst ``SelfTailCallee) rootProgramE rootRuntimeE
  let tailsE ← mkListLit tailType (tails.toList.map (·.2.2))
  let memberInputs := members.toList.map (·.input)
  -- The distinct member names and the members that are not primitives, decided by the kernel,
  -- and the premises over the tails and the members, at the statement of
  -- `Closing.selfTailsModuleCallRefines_at`.
  let refinesType ← Meta.instantiateForall
    (← inferType (mkConst ``Closing.selfTailsModuleCallRefines_at))
    #[inputE, membersE, rootRuntimeE, tailsE, linksE, linkedE, idsE]
  let .forallE _ memberNamesType (.forallE _ notExternType (.forallE _ tailsMemType
      (.forallE _ baseContextType (.forallE _ tailLookupType (.forallE _ calleesType
      (.forallE _ tailsReadyType _ _) _) _) _) _) _) _ := refinesType
    | throwError "unexpected statement{indentExpr refinesType}"
  -- A proof of a premise `∀ tail ∈ tails, p tail` from a proof of `p tail` for each tail.
  let overTails (premise : Expr) (proofOf : Module.Member × Nat × Expr → Expr → MetaM Expr) :
      MetaM Expr := do
    let p ← Module.memPredicate premise
    Module.forallMem tailType p (← tails.toList.mapM fun tail => do
      return (tail.2.2, ← proofOf tail (mkApp p tail.2.2).headBeta))
  let tailsMemE ← overTails tailsMemType fun (_, k, _) type => do
    let some (_, predicate) := type.app2? ``Exists
      | throwError "unexpected premise{indentExpr type}"
    let witness := memberInputs[k]!
    let some (left, right) := (mkApp predicate witness).headBeta.app2? ``And
      | throwError "unexpected premise{indentExpr type}"
    let some (_, lhs, _) := right.eq? | throwError "unexpected premise{indentExpr right}"
    return mkAppN (mkConst ``Exists.intro [1])
      #[inputType, predicate, witness, mkApp4 (mkConst ``And.intro) left right
        (← Module.memAt inputType memberInputs k) (← mkEqRefl lhs)]
  let reflAt (type : Expr) : MetaM Expr := do
    let some (_, lhs, _) := type.eq? | throwError "unexpected premise{indentExpr type}"
    mkEqRefl lhs
  let baseContextE ← overTails baseContextType fun _ type => reflAt type
  let tailLookupE ← overTails tailLookupType fun _ type => reflAt type
  let tailsReadyE ← overTails tailsReadyType fun (current, _, _) _ =>
    pure (mkConst current.bodyReady)
  -- `fun member => (∀ tail ∈ tails, member.declaration.name ≠ tail's name) → Nonempty …`: the
  -- ready callee of a member without a self call in tail position, vacuous at the others.
  let p ← Module.memPredicate calleesType
  let tailsList := tails.toList.map (·.2.2)
  let calleeProofs ← memberInputs.zipIdx.mapM fun (input, k) => do
    let .forallE _ distinct nonempty _ := (mkApp p input).headBeta
      | throwError "unexpected statement of a callee"
    match (tails.toList.zipIdx.find? fun (tail, _) => tail.2.1 == k) with
    | some (_, t) => return (input, ← Module.tailAbsurd distinct nonempty tailType tailsList t)
    | none =>
      let some (_, readyCallee) := readyCallees.find? fun (other, _) => other == input
        | throwError "no ready callee of the member {k}"
      return (input, mkLambda `distinct .default distinct (mkApp2 (mkConst ``Nonempty.intro [1])
        nonempty.appArg! readyCallee))
  let calleesE ← Module.forallMem inputType p calleeProofs
  let mem ← Module.memAt inputType memberInputs 0
  let codeE := mkConst (ns ++ `code)
  let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) codeE
  let value := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
  let proof := mkAppN (mkConst ``Closing.selfTailsModuleCallRefines_at)
    #[inputE, membersE, rootRuntimeE, tailsE, linksE, linkedE, idsE,
      ← mkDecideProof memberNamesType, ← mkDecideProof notExternType, tailsMemE, baseContextE,
      tailLookupE, calleesE, tailsReadyE, inputE, mem, value, Module.lookupOf member]
  let heartbeats ← hooks.addTheorem refinesName refinesStatement proof
    (refinesDoc "Closing.selfTailsModuleCallRefines_at")
  return costs.push (refinesName, heartbeats)

/-- `certify`, or the reason why the route does not take the module of `context.f`, with the
environment restored, when it throws. -/
def attempt (hooks : Module.Hooks) (context : Module.Context) :
    TermElabM (Except String (Array (Name × Nat))) := do
  attemptOr (limits := false) (.ok <$> certify hooks context)
    fun error => do
      return .error s!"the self tail module route does not take the module of {context.f}, which \
        has a self call in tail position: {← error.toMessageData.toString}"

/-- The reason why no route takes the body of `f` of the line route whose module has a self call in
tail position: the error of the route's attempt `attempt?`, or why the route was not tried. -/
def rejection (f : Name) (attempt? : Option (Except String (Array (Name × Nat)))) : String :=
  match attempt? with
  | some (.error reason) => reason
  | _ => s!"the self tail module route does not take the module of {f}, which has a self call in \
      tail position: the route takes a body at the header of the dispatcher and an input that is \
      not filtered"

end CertiLean.Tactic.Certify.SelfTail
