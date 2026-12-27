/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.BuiltClosures
public import CertiLean.Tactic.Certify.Counted.Module

/-!
# The module route of the counted route for bodies that apply closures

`Counted.certifyApplied` certifies a body whose module has closure applications `let x := f y₁ … yₙ`
between the other nodes of the validator: before and after calls of members, partial applications
and increments, and in the arms of `cases` blocks. The bodies have no join points and no
nonpersistent releases, each application passes at most 16 arguments, and the source model steps
only an application that saturates a closure object of total arity at most 16. Every member of the
module, `f` included, is certified by one kernel evaluation of the body validator with its node
`apply` (`BodyModule.validateApplied`), and the claim is `Closing.moduleEntryMatchedRefinesAt`, at
every call relation `call` whose calls are the runs of the functions that the closures point to. For
the functions that the module partially applies itself (`builtClosures`), `Counted.certifyBuilt`
certifies their bodies as members (`builtMembers`) at every nesting depth of closure calls, and the
claim is `Closing.moduleEntryBuiltChecked`, with no premise on their runs. The runs of the functions
that cannot be members, or of all of them when that route does not certify the module, are the
premise `Closing.BuiltClosuresRun` of the claim, which the report lists.
-/

public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- Whether a body applies a closure, a variable to at least one argument, at any position. -/
partial def appliesAnywhere : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .fvar _ arguments => !arguments.isEmpty
        | _ => false) || appliesAnywhere next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .oset _ _ _ next _ | .uset _ _ _ next _
  | .sset _ _ _ _ _ next _ | .setTag _ _ next _ | .del _ next _ => appliesAnywhere next
  | .fun declaration next _ | .jp declaration next =>
      appliesAnywhere declaration.value || appliesAnywhere next
  | .cases cases => cases.alts.any (appliesAnywhere ·.getCode)
  | .return _ | .unreach _ | .jmp .. => false

/-- The impure bodies of the definitions at the positions `members` of `evaluation`. -/
def memberCodes (evaluation : Evaluation) (members : List Nat) : List (Code .impure) :=
  members.filterMap fun index => do
    let definition ← evaluation.definitions[index]?
    let .code code := definition.declaration.value | none
    some code

/-- Whether a body of the definitions at `members` applies a closure (`appliesAnywhere`). -/
def moduleApplies (evaluation : Evaluation) (members : List Nat) : Bool :=
  (memberCodes evaluation members).any appliesAnywhere

/-- The functions that the bodies of the definitions at `members` partially apply
(`Module.codePartialApplications`), without repetitions: the functions of the closures that the
module builds. -/
def builtClosures (evaluation : Evaluation) (members : List Nat) : List Name :=
  ((memberCodes evaluation members).flatMap fun code =>
    (Module.codePartialApplications code).filterMap fun declaration =>
      match declaration.value with
      | .pap name _ => some name
      | _ => none).eraseDups

/-- Whether the bodies of the definitions at `members` partially apply one of these definitions. -/
def buildsMember (evaluation : Evaluation) (members : List Nat) : Bool :=
  let built := builtClosures evaluation members
  members.any fun index =>
    (evaluation.definitions[index]?).any (built.contains ·.declaration.name)

/-- `appliesAnywhere` of the body that `code` reduces to, as the kernel's head normal forms show, by
the first closure application on its paths; nodes that the body validator does not take end a
path. -/
partial def codeApplies (code : Expr) : MetaM Bool := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.let, #[_, declaration, next]) =>
      let value ← Body.kernelWhnf (← mkAppM ``LetDecl.value #[declaration])
      if value.isAppOf ``LetValue.fvar then return true
      codeApplies next
  | (``Code.inc, #[_, _, _, _, _, next, _]) | (``Code.dec, #[_, _, _, _, _, _, next, _])
  | (``Code.oset, #[_, _, _, _, next, _]) | (``Code.setTag, #[_, _, _, next, _]) =>
      codeApplies next
  | (``Code.sset, arguments) =>
      if h : 6 < arguments.size then codeApplies arguments[6] else return false
  | (``Code.uset, arguments) =>
      if h : 4 < arguments.size then codeApplies arguments[4] else return false
  | (``Code.cases, #[_, cases]) =>
      let cases ← Body.kernelWhnf cases
      let #[_, _, _, _, alternatives] := cases.getAppArgs | return false
      let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
      alternatives.anyM fun alternative => do
        codeApplies (← mkAppM ``Alt.getCode #[alternative])
  | _ => return false

/-- The statement and the proof of a claim with its premise `CalleesRun` (or `CalleesRunWith`) split
into `Closing.BuiltClosuresRun` at the functions `built` and `Closing.ArgumentClosuresRun` at the
others (`Closing.calleesRun_of_built`), or `none` when no leading binder of `type` has that form. -/
def splitBuilt? (built : List Name) (type value : Expr) : MetaM (Option (Expr × Expr)) := do
  let builtE ← mkListLit (mkConst ``Name) (built.map toExpr)
  forallTelescope type fun binders conclusion => do
    let some position ← binders.findIdxM? fun binder => do
        let domain := (← inferType binder).consumeMData
        return domain.isAppOfArity ``CalleesRun 5 || domain.isAppOfArity ``CalleesRunWith 6
      | return none
    let callees := binders[position]!
    let domain := (← inferType callees).consumeMData
    let domain ← if domain.isAppOf ``CalleesRun then pure ((← delta? domain).getD domain)
      else pure domain
    unless domain.isAppOfArity ``CalleesRunWith 6 do return none
    let arguments := domain.getAppArgs.push builtE
    let builtType := mkAppN (mkConst ``Closing.BuiltClosuresRun) arguments
    let argumentsType := mkAppN (mkConst ``Closing.ArgumentClosuresRun) arguments
    withLocalDeclD `built builtType fun runs => do
    withLocalDeclD `arguments argumentsType fun others => do
    let proof := mkAppN (mkConst ``Closing.calleesRun_of_built) (arguments ++ #[runs, others])
    let split := binders.extract 0 position ++ #[runs, others] ++
      binders.extract (position + 1) binders.size
    let body := (mkAppN value binders).headBeta.replaceFVar callees proof
    return some (← mkForallFVars split (conclusion.replaceFVar callees proof),
      ← mkLambdaFVars split body)

/-- `hooks` at the pass `context.applies` for a module that partially applies functions
(`context.built`): the claim `context.refinesName` is added with the runs of these functions as the
premise `Closing.BuiltClosuresRun` (`splitBuilt?`); it throws when the claim has no premise
`CalleesRun` to split, so no claim leaves them out silently. -/
def builtHooks (hooks : Module.Hooks) (context : Context) : Module.Hooks :=
  if context.built.isEmpty then hooks else
    { hooks with addTheorem := fun name type value doc => do
        if name != context.refinesName then return ← hooks.addTheorem name type value doc
        let some (type, value) ← splitBuilt? context.built type value
          | throwError "counted: the claim of {context.f} does not state the runs of the closures \
              of {context.built}, which its module partially applies"
        hooks.addTheorem name type value s!"{doc} The runs of the functions {context.built}, which \
          the module partially applies, are the premise `BuiltClosuresRun`: they are not derived \
          from their certificates." }

/-- The proof of the premise `type`, that a runtime has one trace, `∀ trace, trace = emptyTrace`, by
reflexivity: the type of the traces has one constructor without fields. -/
def silentProof (type : Expr) : MetaM Expr := do
  let .forallE name domain body _ := type
    | throwError "counted: unexpected statement {type}"
  let some (traceType, _, emptyTrace) := body.eq?
    | throwError "counted: unexpected statement {type}"
  return .lam name domain
    (mkApp2 (mkConst ``Eq.refl body.getAppFn.constLevels!) traceType emptyTrace) .default

/-- The proof of the premise `type` of `Closing.moduleEntryBuiltChecked` on the C functions of
`built`, for the members `members` with the call targets `targets`: for a member in `built` its call
target, the kernel's evaluation of `Closing.builtCheck` and the equation of the C types by
reflexivity; for another member the decision that it is not in `built`. -/
def builtChecksProof (type : Expr) (built : List Name) (members : List Module.Member)
    (targets : List Expr) : MetaM Expr := do
  let predicate ← Module.memPredicate type
  let proofs ← (members.zip targets).mapM fun (member, target) => do
    let .forallE name memberType claim _ := (mkApp predicate member.input).headBeta
      | throwError "counted: unexpected statement {type}"
    unless built.contains member.name do
      let absent ← mkDecideProof (mkNot memberType)
      return (member.input, .lam name memberType
        (mkApp2 (mkConst ``False.elim [.zero]) claim (.app absent (.bvar 0))) .default)
    let .app (.app (.const ``Exists levels) targetType) exists_ := claim
      | throwError "counted: unexpected statement {type}"
    let some (named, rest) := (exists_.beta #[target]).and?
      | throwError "counted: unexpected statement {type}"
    let some (checked, types) := rest.and? | throwError "counted: unexpected statement {type}"
    let some (_, check, _) := checked.eq? | throwError "counted: unexpected statement {type}"
    unless ← Body.kernelTrue check do
      throwError "counted: the C function of {member.name}, which the module partially applies, \
        does not take objects or is not in the function table"
    let proof := mkApp4 (mkConst ``And.intro) named rest (← reflProof named)
      (mkApp4 (mkConst ``And.intro) checked types (← reflProof checked) (← reflProof types))
    return (member.input, .lam name memberType
      (mkApp4 (mkConst ``Exists.intro levels) targetType exists_ target proof) .default)
  Module.forallMem (mkConst ``Closing.Input) predicate proofs

/--
The counted route for `f` when a body of its module applies a closure at any position (see the
module documentation), with `increments` nonpersistent increments in the bodies of the module. The
members of the module other than `f` are those of `addMembers`, of the line route, the validator
route or the line route after partial applications. It adds their inputs and readiness, the theorem
`BodyReadyWith … true [] [] false false true` of every body for every call relation `call`, and
`f.certified.refines`, `ModuleEntryClosureCountedRefinesAt` read at the reached memories
(`initialClaim`). Without `derived?` the claim is `Closing.moduleEntryMatchedRefinesAt`. With
`derived? = some (built, outside)`, the members in `built` and the other functions `outside` that
the module partially applies, the bodies are certified at every nesting depth of closure calls, and
the claim is `Closing.moduleEntryBuiltChecked` at every depth, with the premise
`Closing.BuiltClosuresRun` at `outside` only. It throws when a member is of no route, when the
search leaves a hole in a body or when the kernel rejects a check.
-/
def certifyApplied (hooks : Module.Hooks) (context : Context) (increments : Nat)
    (derived? : Option (List Name × List Name) := none) : TermElabM Outcome := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let (callees, calleeCosts) ← match context.module? with
    | some module => addMembers hooks module context.header (papLine := true)
    | none => pure (#[], #[])
  let mut theorems : Array (Name × Nat) := calleeCosts
  let inline? ← if context.header then pure (some (← addInlineClosure hooks context))
    else pure none
  if let some inline := inline? then theorems := theorems.push inline
  let first : Module.Member :=
    { name := context.f, input := context.inputE, ready := mkConst context.readyName,
      bodyReady := context.bodyReadyName }
  let route := if context.line then ``Closing.Input.LineCalleeReady
    else if context.papLine then ``Closing.Input.PapLineCalleeReady else ``Closing.Input.CalleeReady
  let members := #[(first, route)] ++ callees
  let membersE ← mkListLit inputType (members.toList.map (·.1.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let targetsE? := match context.module? with
    | some module => targetDeclarationsE? module.evaluationE
        (Module.memberPapTargets module.evaluation module.members)
        (module.members.flatMap (tablePapTargets module.evaluation)).eraseDups
    | none => context.papTargetsE?
  let globalsE ← match targetsE? with
    | none => pure (mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE)
    | some targetsE => do
      pure (mkApp (mkConst ``GlobalInfo.ofDecls)
        (← mkAppM ``List.append #[declarationsE, targetsE]))
  let (linksE, linkedE) ← match context.links? with
    | some links => pure links
    | none => do
      let nilE ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Function]) []
      pure (nilE, mkApp2 (mkConst ``Header.externLinks_of_headerLinks) nilE
        (mkConst ``Header.headerLinks_nil))
  let functionsE := mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE linksE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) context.inputE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let (programE, baseE, idsE) ← match inline? with
    | some (inlineName, _) => do
      let inlineE := mkConst inlineName
      pure (mkApp2 (mkConst ``Closing.Input.headerProgram) context.inputE inlineE,
        mkApp2 (mkConst ``Closing.Input.headerRuntime) context.inputE inlineE,
        ← mkProjection (mkConst
            ``CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
          `projection)
    | none =>
      let programE := mkApp (mkConst ``Closing.Input.program) context.inputE
      pure (programE, mkApp (mkConst ``EndToEnd.dispatcher) programE,
        mkConst ``EndToEnd.dispatcherIds)
  let depthText := if derived?.isSome then "Depth" else ""
  let profileText := (if inline?.isSome then "BodyProfile.closurePapHeader"
    else "BodyProfile.closureApplication") ++ depthText
  let claimName := if derived?.isSome then ``Closing.moduleEntryBuiltChecked
    else ``Closing.moduleEntryMatchedRefinesAt
  let claim ← mkAppOptM claimName #[context.inputE, membersE, programE, baseE, idsE]
  let .forallE _ checkedType _ _ ← inferType claim
    | throwError "counted: unexpected statement of {claimName}"
  let claim := mkApp3 (mkApp claim (← reflProof checkedType)) linksE linkedE globalsE
  let namesE (names : List Name) := mkListLit (mkConst ``Name) (names.map toExpr)
  let builtE ← namesE ((derived?.map (·.1)).getD [])
  let claim ← match derived? with
    | some (_, outside) => pure (mkApp2 claim builtE (← namesE outside))
    | none => pure claim
  let callType ← do
    let .forallE _ callType _ _ ← inferType claim
      | throwError "counted: unexpected statement of {claimName}"
    pure callType
  let targetsOf ← Module.memberTargets (members.map (·.1)) functionsE namesNodupE
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      (targetsOf programE ++ context.headerTargets programE functionsE namesNodupE))
  let targetNames := members.map (fun member => some member.1.name) ++ context.headerNames
  withLocalDeclD `call callType fun call => do
  withLocalDeclD `depth (mkConst ``Nat) fun depth => do
  let claim := mkApp claim call
  let claim ← if derived?.isNone then pure claim else do
    let .forallE _ silentType _ _ ← inferType claim
      | throwError "counted: unexpected statement of {claimName}"
    pure (mkApp claim (← silentProof silentType))
  let .forallE _ calleesType rest _ ← inferType claim
    | throwError "counted: unexpected statement of {claimName}"
  -- The premise on the callees is at every depth with `derived?`.
  let calleesType ← if derived?.isNone then pure calleesType else
    Meta.instantiateForall calleesType #[depth]
  let variables := if derived?.isSome then #[call, depth] else #[call]
  let .forallE memberName memberType (.forallE _ _ calleeType _) _ := calleesType
    | throwError "counted: unexpected statement {calleesType}"
  if calleeType.hasLooseBVar 0 || rest.hasLooseBVars then
    throwError "counted: unexpected statement {calleesType}"
  let p := Expr.lam memberName memberType (calleeType.lowerLooseBVars 1 1) .default
  let callsE := if derived?.isSome then mkAppN (mkConst ``nestedCalls)
      #[mkConst ``Source.Model.prims, globalsE, declarationsE, builtE, call, depth] else call
  let applyE := mkApp (mkConst ``MatchedApplyClosure) callsE
  -- With `derived?`, one layer of closure applications above `depth`.
  let layers ← if derived?.isSome then pure #[← mkAppM ``HAdd.hAdd #[depth, mkNatLit 1]]
    else pure #[]
  let profileE ← match inline? with
    | some (inlineName, _) => do
      mkAppM (if derived?.isSome then ``BodyProfile.closurePapHeaderDepth
          else ``BodyProfile.closurePapHeader)
        (#[certificateE, ← mkListLit (mkConst ``String) [],
          ← mkAppM ``inlineHeader_eq #[mkConst inlineName], globalsE, applyE] ++ layers)
    | none => pure (mkAppN (mkConst (if derived?.isSome then
          ``BodyProfile.closureApplicationDepth else ``BodyProfile.closureApplication))
        (#[programE, globalsE, applyE] ++ layers))
  let runtimeE := if derived?.isSome then
      mkAppN (mkConst ``closureRuntime) (#[programE, baseE] ++ layers)
    else mkApp2 (mkConst ``ClosureApplicationRuntimeLayer.extend) programE baseE
  let mut theorems := theorems
  let mut calleeProofs : List (Expr × Expr) := []
  for (member, route) in members do
    let calleeE ← memberCalleeE route member programE runtimeE
    let codeE := mkApp (mkConst ``Closing.Input.code) member.input
    let search : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
        targetNames, checkNodes := false, counted := true, applies := true }
    let (witness, holes) ← (Body.search search codeE).run #[]
    unless holes.isEmpty do
      throwError "counted: the witness {Body.witnessFormat witness} of {member.name} has holes"
    let valid ← mkAppM ``BodyModule.validateApplied
      #[profileE, moduleE, declarationsE, calleeE, ← Body.witnessExpr witness, codeE]
    unless ← Body.kernelTrue valid do
      throwError "counted: the validator with closure applications rejects the witness \
        {Body.witnessFormat witness} of {member.name}"
    let validEq ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq valid (mkConst ``Bool.true))
    -- `BodyReadyWith …` of the body, the last conjunct of the premise at the callee.
    let .app (.app (.const ``Exists levels) generatedType) exists_ := (mkApp p member.input).headBeta
      | throwError "counted: unexpected statement {calleesType}"
    let conjuncts := exists_.beta #[calleeE]
    let some (declarationEq, rest) := conjuncts.and?
      | throwError "counted: unexpected statement {calleesType}"
    let some (contextEq, rest') := rest.and?
      | throwError "counted: unexpected statement {calleesType}"
    let some (lookupType, readyType) := rest'.and?
      | throwError "counted: unexpected statement {calleesType}"
    let type := mkApp readyType.appFn! codeE
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId! ``BodyModule.validateApplied_sound #[validEq]
    let heartbeats ← hooks.addTheorem member.bodyReady (← mkForallFVars variables type)
      (← mkLambdaFVars variables (← instantiateMVars goal))
      s!"The body of `{member.name}`, a member of the module of `{context.f}`, which applies \
        closures, is certified over the generated callee of its readiness with counts and closure \
        applications between its other nodes, without join points and nonpersistent releases \
        (`BodyReadyWith … true [] [] false false true`), in the \
        module of the declarations of the members, with the function map \
        `Closing.moduleLinkedFunctions` and the top-half primitives with the closure applications \
        `{if derived?.isSome then "MatchedApplyClosure (nestedCalls … call depth)" else
          "MatchedApplyClosure call"}`, for every call relation `call`\
        {if derived?.isSome then " and nesting depth `depth`" else ""}: one kernel evaluation of \
        `BodyModule.validateApplied` under the profile `{profileText}` on the witness \
        `{Body.witnessFormat witness}` (`BodyModule.validateApplied_sound`)."
    theorems := theorems.push (member.bodyReady, heartbeats)
    let proof := mkApp4 (mkConst ``And.intro) declarationEq rest (← reflProof declarationEq)
      (mkApp4 (mkConst ``And.intro) contextEq rest' (← reflProof contextEq)
        (mkApp4 (mkConst ``And.intro) lookupType readyType (Module.lookupOf member)
          (mkAppN (mkConst member.bodyReady) variables)))
    calleeProofs := calleeProofs ++
      [(member.input, mkApp4 (mkConst ``Exists.intro levels) generatedType exists_ calleeE proof)]
  let calleesE ← Module.forallMem inputType p calleeProofs
  let claim := mkApp claim (← if derived?.isSome then mkLambdaFVars #[depth] calleesE
    else pure calleesE)
  let .forallE _ notExternType (.forallE _ nodupType (.forallE _ guardedType _ _) _) _ ←
      inferType claim
    | throwError "counted: unexpected statement of {claimName}"
  let some (_, checked, _) := guardedType.eq?
    | throwError "counted: unexpected statement of {claimName}"
  unless ← Body.kernelTrue checked do
    throwError "counted: a field store or tag update of a member of the module acts on an object \
      that is not counted since the last call or closure application"
  let guarded ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) guardedType
  let tail ← mkListLit inputType (members.toList.tail.map (·.1.input))
  let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) context.codeE
  let notExtern ← Module.notExterns notExternType (members.toList.map fun (member, _) => (member.input, member.ready))
  let claim := mkAppN claim #[notExtern, ← mkDecideProof nodupType, guarded]
  let claim ← match derived? with
    | none => pure claim
    | some (built, _) => do
      let .forallE _ checksType _ _ ← inferType claim
        | throwError "counted: unexpected statement of {claimName}"
      pure (mkApp claim (← builtChecksProof checksType built (members.toList.map (·.1))
        (targetsOf programE)))
  let claim := mkAppN claim #[first.input,
    mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail,
    context.functionE, Module.lookupOf first, context.codeE,
    mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE]
  -- The premises of the claim: the code map, the callees and `pointers`, and with `derived?` the
  -- nesting depth.
  let .forallE codeName codeType _ _ ← inferType claim
    | throwError "counted: unexpected statement of {claimName}"
  withLocalDeclD codeName codeType fun code => do
  let claim := mkApp claim code
  let outside := (derived?.map (·.2)).getD []
  -- The premise on the functions `outside` holds when there is none.
  let claim ← if derived?.isNone || !outside.isEmpty then pure claim else do
    let .forallE _ outsideType _ _ ← inferType claim
      | throwError "counted: unexpected statement of {claimName}"
    pure (mkApp claim (mkAppN (mkConst ``Closing.builtClosuresRun_nil)
      (outsideType.consumeMData.getAppArgs.extract 0 5)))
  let count := if derived?.isNone then 4 else if outside.isEmpty then 5 else 6
  forallBoundedTelescope (← inferType claim) (some count) fun premises conclusion => do
    let binders := #[call, code] ++ premises
    let (conclusion, initial) := initialClaim true context.inputE inline? conclusion
    let runsText := match derived? with
      | none => "every call of the relation call is a run of the function that code points to, of \
          the callee type of lean_apply_n at its number of arguments (CalleesRun), keeps"
      | some (built, _) => s!"every call of the relation call of a function that the module does \
          not partially apply is a run of the function that code points to, of the callee type of \
          lean_apply_n at its number of arguments (ArgumentClosuresRun)\
          {if outside.isEmpty then "" else s!", and so is every call of {outside}, which the \
            module partially applies and whose bodies the route does not certify \
            (BuiltClosuresRun)"}; the calls of {built} are the runs of their bodies, certified \
          here, at every bound depth on the nesting of these calls; a call of the relation keeps"
    let premiseText := s!"{premise}; {runsText} the locals of the caller and returns an object; \
      code maps every function to the block of its emitted C function"
    let refines ← hooks.addTheorem context.refinesName
      (← mkForallFVars binders conclusion)
      (← mkLambdaFVars binders (initial (mkAppN claim premises)))
      s!"The Clight function of the input `{ns ++ `input}` refines the impure LCNF body of the \
        declaration of `{context.f}`, whose module applies closures, with the calls of the module \
        closed, from every caller whose memory has the counts, stuck counts accepted, and the \
        closure blocks of the source heap, with no room asked for the {increments} nonpersistent \
        increment(s) of the bodies of the module (compiler IR → C refinement with the premises {premiseText}): \
        in the model of the top-half primitives with the closure applications \
        `{if derived?.isSome then "MatchedApplyClosure (nestedCalls … call depth)" else
          "MatchedApplyClosure call"}`, every terminating run of the body entered with arguments \
        of the parameter types is a run of the function at the code map `code` whose result has the \
        generated type of the declaration's result type \
        (`{claimName}`)."
    return { increments, premise := premiseText,
             theorems := theorems.push (context.refinesName, refines) }

/-- `certifyApplied` at the module `context.closed?`, whose members include the functions that it
partially applies and that the route may certify (`builtMembers`): the runs of these functions come
from their certificates, and those of the other functions that it partially applies are a premise of
the claim. It throws when there is no such module. -/
def certifyBuilt (hooks : Module.Hooks) (context : Context) : TermElabM Outcome := do
  let some module := context.closed?
    | throwError "counted: no function that the module of {context.f} partially applies joins it"
  let codes := memberCodes module.evaluation module.members
  let names := (module.members.filterMap (module.evaluation.definitions[·]?)).map
    (·.declaration.name)
  let (built, outside) := (builtClosures module.evaluation module.members).partition
    (names.contains ·)
  certifyApplied hooks { context with module? := some module } (codes.map codeCountedIncs).sum
    (some (built, outside))

end CertiLean.Tactic.Certify.Counted
