/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Covered.JoinsPresentWrapper
public import CertiLean.EndToEnd.Closing.Covered.JoinsWrapper
public import CertiLean.EndToEnd.Closing.Covered.JumpsWrapper
public import CertiLean.Tactic.Certify.Covered.JoinsRoute

/-!
# The covered route of a wrapper of a joins member

The terms of the claim of a wrapper `let y := m args; return y` of the member `m` of its module,
whose body has reset blocks or join points: `Closing.Input.coveredJoinsWrapperPresentRefines`,
with one kernel evaluation of `checkJoinsMember` at `arms = true` on the member
(`checkScalarJoinsOn … true … true` when the member reads scalar fields before its join points or reset blocks,
`checkCoveredJoinsOn` otherwise; both at the field layouts of the reset blocks of fields of the
member's parameters when it has some),
one of `checkJoinsWrapper` on the wrapper and one of `checkCoveredBody` per other member
(`certify?`). A call-free member whose join points its body reaches by jumps, which every joins
check rejects, takes `Closing.Input.coveredJumpsWrapperPresentRefines` instead, with one kernel
evaluation of `checkShapedJumpsOnAt` at the tables of its join points (`jumpsWrapperTerms`), in the
module of the member and the wrapper. The claim is at the C arguments of the wrapper's parameters
that are not void
(`CoveredJoinsPresentEntryRefines`) when the wrapper has a void parameter, at all of them
(`CoveredJoinsEntryRefines`) otherwise; the member may have void parameters.
-/

public meta section

namespace CertiLean.Tactic.Certify.CoveredJoinsWrapperRoute

open Lean Meta
open Lean.Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- Whether the first body of a module, the claimed one, is a wrapper `let y := m args; return y`
of the second member `m`. -/
def joinsWrapper : List (Name × Code .impure) → Bool
  | (_, .let declaration (.return result)) :: (second, _) :: _ =>
      match declaration.value with
      | .fap callee _ => result == declaration.fvarId && callee == second
      | _ => false
  | _ => false

/-- The statement and the proof of the covered claim of the wrapper `input` of the member
`member` (with the readiness `memberReady`, the layouts `layouts`, the field layouts `fields?`, the
fuel `memberFuel` and the cost `budget`), as terms: `CoveredJoinsEntryRefines` of the wrapper at its
function (`CoveredJoinsPresentEntryRefines`, at the C arguments of its parameters that are not
void, when `void` holds), `budget`, the layouts `layoutsTop` and the field layouts `fieldsTop?`
(`fun _ => none` for `none`, as for `fields?`), in the module of the declarations of `member`,
`input` and `others`, by `Closing.Input.coveredJoinsWrapperPresentRefines` (with
`CoveredJoinsEntryRefinesAt.allArguments` at `JoinedCallee.parameters_length` unless `void`).
`table` is the call table of `others`, `wrapperTable` the one of `member` and `others`; per other
member its generated callee with three equations and one kernel evaluation of `checkCoveredBody`
with the fuel and budget of `fuels` and `budgets`; the kernel's evaluations of `unboxedCheck` and
`checkJoinsMember` at `scalar` and `arms = true` (`checkScalarJoinsOn … true … true` when `scalar`
holds, `checkCoveredJoinsOn` otherwise, at `fields?`) on the member and of `checkJoinsWrapper` on
the wrapper (`validate_rfl`); the names decided to be no modeled extern and distinct and the
parameters to be distinct. -/
def joinsWrapperTerms (inline input inputCallee member memberReady layouts layoutsTop : Ident)
    (fields? fieldsTop? : Option Ident) (others callees : Array Ident)
    (table wrapperTable costs shaped : Term)
    (fuels budgets : Array Nat) (memberFuel budget : Nat) (scalar : Bool) (void : Bool := false) :
    MacroM (Term × Term) := do
  let declarations ← `(List.map Closing.Input.declaration [$member, $input, $others,*])
  let fieldsArguments : Array Term := match fieldsTop? with
    | some fieldsTop => #[fieldsTop]
    | none => #[]
  let fields ← match fields? with
    | some fields => pure (fields : Term)
    | none => `(fun _ => none)
  let fieldsTop ← match fieldsTop? with
    | some fieldsTop => pure (fieldsTop : Term)
    | none => `(fun _ => none)
  let head ← if void then `(CoveredJoinsPresentEntryRefines) else `(CoveredJoinsEntryRefines)
  let type ← `($head (($input).headerProgram $inline)
      (($input).headerRuntime $inline)
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
      $declarations ($input).declaration ($input).function $(quote budget) $layoutsTop
      $fieldsArguments*)
  let list ← `(([$others,*] : List Closing.Input))
  let nodup := mkIdent `nodup
  let wrapperNodup := mkIdent `wrapperNodup
  -- The joined callee of the member, in place: a `let` of it would leave the kernel evaluations
  -- of its checks under a bound callee.
  let callee ← `(($memberReady).joinedCallee (($input).headerProgram $inline)
    (($input).headerRuntime $inline))
  let mut proofs : Array Term := #[]
  for i in [0:others.size] do
    let mut mem ← `(List.Mem.head _)
    for _ in [0:i] do mem ← `(List.Mem.tail _ $mem)
    proofs := proofs.push (← `(⟨$(callees[i]!) _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem $nodup $mem).trans rfl, $(quote fuels[i]!),
      $(quote budgets[i]!), Nat.le_of_ble_eq_true (by validate_rfl), by validate_rfl⟩))
  let calleesProof ← proofs.foldrM (fun proof rest => `(List.forall_mem_cons.mpr ⟨$proof, $rest⟩))
    (← `(List.forall_mem_nil _))
  let profile ← `(BodyProfile.header ($input).programCertificate []
      (($input).inlineHeader_build_eq $inline) (GlobalInfo.ofDecls $declarations))
  let claim ← `(Closing.Input.coveredJoinsWrapperPresentRefines $input $inline
    (members := $list) $member $profile $table $wrapperTable $costs $calleesProof $callee rfl rfl
    ⟨($member).declaration_mem, ($callee).info, ($callee).context_eq, ($callee).functionInfo,
      ($callee).active, ($callee).value, ($callee).functionEmission⟩
    (fun boxed => Nat.not_lt.mpr
      (of_decide_eq_true (by validate_rfl : ($member).unboxedCheck = true)) boxed.1)
    (scalar := $(quote scalar)) (arms := true) (memberFuel := $(quote memberFuel))
    (budget := $(quote budget)) (shaped := $shaped)
    (layoutsOf := $layouts) (fieldLayoutsOf := $fields) (by validate_rfl) ($inputCallee _ _) rfl
    ((Closing.moduleFunctions_of_mem $wrapperNodup (List.Mem.head _)).trans rfl)
    (layoutsTop := $layoutsTop) (fieldLayoutsTop := $fieldsTop) (by validate_rfl)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel))
  -- Without a void parameter the claim is at all the arguments.
  let claim ← if void then pure claim else
    `(CoveredJoinsEntryRefinesAt.allArguments
      (JoinedCallee.parameters_length (GeneratedCallee.toJoinedCallee
        ($inputCallee (($input).headerProgram $inline) (($input).headerRuntime $inline))))
      $claim)
  let value ← `(by
    have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
    have $wrapperNodup : (List.map (·.declaration.name) ($member :: $list)).Nodup := by
      decide +kernel
    haveI := ($input).sameInput_headerProgram $inline
    haveI : Closing.Input.SameInput (($input).headerProgram $inline) ($member).program := ⟨rfl⟩
    exact $claim)
  return (type, value)

/-- The statement and the proof of the covered claim of the wrapper `input` of the call-free member
`member` whose join points its body reaches by jumps (with the readiness `memberReady`, the layouts
`layouts`, the field layouts `fields?`, the fuel `memberFuel`, the cost `budget`, the owned locals
`ownedAt` and the headrooms `roomAt` of its join points and the tagged box `let`s when `boxes`
holds), as terms: `CoveredJoinsEntryRefines` of the wrapper at its function
(`CoveredJoinsPresentEntryRefines`, at the C arguments of its parameters that are not void, when
`void` holds), `budget`, the layouts `layoutsTop` and the field layouts `fieldsTop?` (`fun _ =>
none` for `none`, as for `fields?`), in the module of the declarations of `member` and `input`, by
`Closing.Input.coveredJumpsWrapperPresentRefines` (with `CoveredJoinsEntryRefinesAt.allArguments`
at `JoinedCallee.parameters_length` unless `void`). `wrapperTable` is the call table of
`member` and `costs` its cost; the kernel's evaluations of `unboxedCheck` and `checkShapedJumpsOnAt
boxes true true true` on the member and of `checkJoinsWrapper` on the wrapper (`validate_rfl`); the
names decided to be no modeled extern and distinct and the parameters to be distinct. -/
def jumpsWrapperTerms (inline input inputCallee member memberReady layouts layoutsTop : Ident)
    (fields? fieldsTop? : Option Ident) (wrapperTable costs shaped ownedAt roomAt : Term)
    (memberFuel budget : Nat) (boxes : Bool) (void : Bool := false) : MacroM (Term × Term) := do
  let declarations ← `(List.map Closing.Input.declaration [$member, $input])
  let fieldsArguments : Array Term := match fieldsTop? with
    | some fieldsTop => #[fieldsTop]
    | none => #[]
  let fields ← match fields? with
    | some fields => pure (fields : Term)
    | none => `(fun _ => none)
  let fieldsTop ← match fieldsTop? with
    | some fieldsTop => pure (fieldsTop : Term)
    | none => `(fun _ => none)
  let head ← if void then `(CoveredJoinsPresentEntryRefines) else `(CoveredJoinsEntryRefines)
  let type ← `($head (($input).headerProgram $inline)
      (($input).headerRuntime $inline)
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
      $declarations ($input).declaration ($input).function $(quote budget) $layoutsTop
      $fieldsArguments*)
  let wrapperNodup := mkIdent `wrapperNodup
  -- The joined callee of the member, in place, as in `joinsWrapperTerms`.
  let callee ← `(($memberReady).joinedCallee (($input).headerProgram $inline)
    (($input).headerRuntime $inline))
  let claim ← `(Closing.Input.coveredJumpsWrapperPresentRefines $input $inline $member $callee rfl
    rfl
    ⟨($member).declaration_mem, ($callee).info, ($callee).context_eq, ($callee).functionInfo,
      ($callee).active, ($callee).value, ($callee).functionEmission⟩
    (fun boxed => Nat.not_lt.mpr
      (of_decide_eq_true (by validate_rfl : ($member).unboxedCheck = true)) boxed.1)
    (boxes := $(quote boxes)) (resetCalls := true) (resetEntry := true)
    (memberFuel := $(quote memberFuel)) (budget := $(quote budget)) (shaped := $shaped)
    (layoutsOf := $layouts) (fieldLayoutsOf := $fields) (ownedAt := $ownedAt) (roomAt := $roomAt)
    (by validate_rfl) ($inputCallee _ _) rfl $wrapperTable $costs
    ((Closing.moduleFunctions_of_mem $wrapperNodup (List.Mem.head _)).trans rfl)
    (layoutsTop := $layoutsTop) (fieldLayoutsTop := $fieldsTop) (by validate_rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  let claim ← if void then pure claim else
    `(CoveredJoinsEntryRefinesAt.allArguments
      (JoinedCallee.parameters_length (GeneratedCallee.toJoinedCallee
        ($inputCallee (($input).headerProgram $inline) (($input).headerRuntime $inline))))
      $claim)
  let value ← `(by
    have $wrapperNodup : (List.map (·.declaration.name) [$member]).Nodup := by decide +kernel
    haveI := ($input).sameInput_headerProgram $inline
    haveI : Closing.Input.SameInput (($input).headerProgram $inline) ($member).program := ⟨rfl⟩
    exact $claim)
  return (type, value)

/-- Each claim `(x, c)` of the member on a parameter `x` (a claim of an object `cases` or a field
claim), moved to the argument `id` of the wrapper's call with `(x, id) ∈ params.zip ids`; claims on
no such parameter are dropped. -/
def wrapperClaims {β : Type} (params : List (Param .impure)) (ids : List FVarId)
    (claims : List (FVarId × β)) : List (FVarId × β) :=
  claims.filterMap fun (x, claim) =>
    ((params.zip ids).find? (·.1.fvarId == x)).map fun pair => (pair.2, claim)

/-- The claims and the budget of the covered route with reset blocks at the member `m` of the
definition `f` of the evaluation `compiled?` under `Config.lp64` when the bodies of the module of
`f` (`CoveredRoute.bodies?`) are a wrapper of `m` (`joinsWrapper`): the claims of the join route
at `m` (`JoinShaped.candidate?`), else those of its reset blocks
(`CoveredJoinsRoute.resetCandidate?`, none when it has no claim and the body declares a reset block
of a field of a parameter), and a budget of `CoveredJoinsRoute.candidate?` at them, with no field
claim, else with the field claims of the reset blocks of fields of parameters
(`CoveredJoinsRoute.resetFields?`, the argument `nested`), also at the join route's claims, so that
a member with an object `cases` on a parameter and a reset block of a field of it (a nested reset,
as `Std.DTreeMap.Internal.Cell.getEntry?`) is a candidate; `none` otherwise. -/
def candidate? (recording : Recording) (compiled? : Option (Except Evaluation.Error Evaluation))
    (f : Name) :
    MetaM (Option (List (FVarId × Name × List CtorInfo) × CoveredJoinsRoute.Budget)) := do
  let some (.ok evaluation) := compiled? | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some bodies := CoveredRoute.bodies? evaluation index | return none
  unless joinsWrapper bodies do return none
  let some (member, _) := bodies[1]? | return none
  let shaped? ← JoinShaped.candidate? compiled? member
  let claims? ← if shaped?.isSome then pure shaped?
    else CoveredJoinsRoute.resetCandidate? recording compiled? member
  let nested ← CoveredJoinsRoute.resetFields? compiled? member
  if claims?.isNone && nested.isEmpty then return none
  let claims := claims?.getD []
  let some budget := CoveredJoinsRoute.candidate? recording compiled? member claims [] nested
    | return none
  return some (claims, budget)

/-- The covered route for a wrapper `context.f` of its second member `m`
(`joinsWrapper`), a candidate of the covered route with reset blocks with the claims `claims` and
the budget `budget` (`CoveredJoinsRoute.candidate?` at `m`): `f.certified.inline_closure`, the
input of `m` and its readiness `JoinLineCalleeReady`, the inputs and line readinesses of the other
members (from the third on), the layouts of `m` (`f.certified.layouts`) and of the wrapper's
arguments (`f.certified.layoutsTop`, `wrapperClaims`), with fields shapes among the field claims of
`budget` the field layouts of `m` (`f.certified.fieldLayouts`) and of the wrapper's arguments
(`f.certified.fieldLayoutsTop`), and `refinesName`, the claim of `joinsWrapperTerms`. `none`, with
the environment and the messages restored, when a step fails. -/
def certify? (hooks : Module.Hooks) (context : Module.Context) (refinesName : Name)
    (claims : List (FVarId × Name × List CtorInfo)) (budget : CoveredJoinsRoute.Budget) :
    TermElabM (Option CoveredRoute.Outcome) := do
  let some index := context.members.head? | return none
  let some memberIndex := context.members[1]? | return none
  let some bodies := CoveredRoute.bodies? context.evaluation index | return none
  unless joinsWrapper bodies do return none
  let some (_, .let declaration _) := bodies.head? | return none
  let .fap _ arguments := declaration.value | return none
  let some memberDefinition := context.evaluation.definitions[memberIndex]? | return none
  -- The call passes erased arguments at the void parameters of the member and locals at the
  -- others (`BodyModule.coveredPresentCallAt`); without a void parameter, all its arguments.
  let memberParams := memberDefinition.declaration.params.toList
  let presentParams := nonvoidEntries memberParams memberParams
  let some ids := OwnedLocals.ofArguments (nonvoidEntries memberParams arguments.toList)
    | return none
  let some topDefinition := context.evaluation.definitions[index]? | return none
  let void := topDefinition.declaration.params.any (·.type.isVoid)
  let .code memberCode := memberDefinition.declaration.value | return none
  let others := bodies.drop 2
  -- The member with jumps takes no call, so the module is the member and the wrapper.
  if budget.jumps.isSome && !others.isEmpty then return none
  let some otherCosts := CoveredRoute.moduleCosts? others | return none
  let costs (name : Name) : Nat :=
    if name == memberDefinition.declaration.name then budget.cost else otherCosts name
  attemptOr (do
    let ns := certileanNamespace (← getEnv) context.f
    let inputE := mkConst (ns ++ `input)
    let inlineName := ns ++ `inline_closure
    let _ ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let (memberName, memberNs, memberE) ← Module.addMemberInput hooks context true memberIndex
    let memberReadyName := memberNs ++ `join_ready
    let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let _ ← hooks.addTheorem memberReadyName
      (mkApp (mkConst ``Closing.Input.JoinLineCalleeReady) memberE)
      (mkAppN (mkConst ``Closing.Input.of_joinLineCalleeCheck_of_evaluation_eq)
        #[memberE, context.evaluationBits, context.evaluationBitsEq, trueRefl])
      s!"The body of `{memberName}`, a member of the module of `{context.f}`, is ready for the \
        line route with join points (`Closing.Input.JoinLineCalleeReady`), from the kernel's \
        reduction of `Closing.Input.joinLineCalleeCheck` to `true`."
    let othersContext := { context with members := index :: context.members.drop 2 }
    let (otherMembers, _) ← Module.addMembers hooks othersContext true
    let member : Module.Member :=
      { name := memberName, input := memberE, ready := mkConst memberReadyName,
        bodyReady := .anonymous }
    let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) inputE (mkConst inlineName)
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    -- The call table with one target per member of `members` over `Closing.moduleFunctions`.
    let table (members : Array Module.Member) : TermElabM Term := do
      let membersE ← mkListLit (mkConst ``Closing.Input) (members.toList.map (·.input))
      let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
      Term.exprToSyntax <| mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
        (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
          ((← Module.memberTargets members functionsE namesNodupE) programE))
    let layoutsType ← mkArrow (mkConst ``FVarId)
      (mkApp (mkConst ``Option [.zero]) (mkApp (mkConst ``List [.zero])
        (mkConst ``ConstructorLayout)))
    let layoutsName := ns ++ `layouts
    let layoutsTopName := ns ++ `layoutsTop
    hooks.addDefinition layoutsName layoutsType (← CoveredJoinsRoute.layoutsOfE claims)
      s!"The layouts of the parameters {claims.map (·.1.name)} of `{memberName}` that its \
        object `cases` are on: those of all the constructors of their inductive types."
    let topClaims := wrapperClaims presentParams ids claims
    hooks.addDefinition layoutsTopName layoutsType (← CoveredJoinsRoute.layoutsOfE topClaims)
      s!"The layouts of the arguments {topClaims.map (·.1.name)} of the call of \
        `{memberName}` in `{context.f}`: those of the parameters of `{memberName}`."
    let ident (name : Name) : Ident := mkIdent (`_root_ ++ name)
    -- The roots of the fields shapes of the field claims, whose field layouts the claim names.
    let roots := budget.fields.filterMap fun
      | (localId, .fields _) => some localId.name
      | _ => none
    let fieldsName := ns ++ `fieldLayouts
    let fieldsTopName := ns ++ `fieldLayoutsTop
    unless roots.isEmpty do
      let fieldsE ← CoveredJoinsRoute.fieldLayoutsOfE budget.fields
      hooks.addDefinition fieldsName (← inferType fieldsE) fieldsE
        s!"The field layouts of the parameters {roots} of `{memberName}` out of whose fields its \
          body reads locals before reset blocks of them: at each position read, the layouts of \
          all the constructors of the inductive type of the constructor that the reset block \
          reuses; none for another local."
      let topFields := wrapperClaims presentParams ids budget.fields
      let fieldsTopE ← CoveredJoinsRoute.fieldLayoutsOfE topFields
      hooks.addDefinition fieldsTopName (← inferType fieldsTopE) fieldsTopE
        s!"The field layouts of the arguments {topFields.map (·.1.name)} of the call of \
          `{memberName}` in `{context.f}`: those of the parameters of `{memberName}`."
    let fields? := if roots.isEmpty then none else some (ident fieldsName)
    let fieldsTop? := if roots.isEmpty then none else some (ident fieldsTopName)
    let fieldsText := if roots.isEmpty then "" else s!" and the field layouts `{fieldsTopName}`"
    let premise := if roots.isEmpty then CoveredJoinsRoute.premise
      else CoveredJoinsRoute.premise ++ CoveredJoinsRoute.nestedPremise
    let shapedE ← mkListLit (mkConst ``FVarId)
      (memberDefinition.declaration.params.toList.map fun parameter =>
        mkApp (mkConst ``FVarId.mk) (toExpr parameter.fvarId.name))
    let entries ← (bodies.drop 1).toArray.mapM fun (name, _) =>
      `(($(quote name), $(quote (costs name))))
    let costsStx ← `(fun name => (List.lookup name [$entries,*]).getD 0)
    let (typeStx, valueStx) ← match budget.jumps with
      | some tables =>
        liftMacroM <| jumpsWrapperTerms (ident inlineName) (ident (ns ++ `input))
          (ident (ns ++ `ready ++ `callee)) (ident memberE.constName!) (ident memberReadyName)
          (ident layoutsName) (ident layoutsTopName) fields? fieldsTop? (← table #[member])
          costsStx (← Term.exprToSyntax shapedE)
          (← Term.exprToSyntax (← CoveredJumpsRoute.ownedAtE tables))
          (← Term.exprToSyntax (← CoveredJumpsRoute.roomAtE tables))
          (CoveredJoinsRoute.fuel memberCode) budget.cost budget.boxes void
      | none =>
        liftMacroM <| joinsWrapperTerms (ident inlineName)
          (ident (ns ++ `input)) (ident (ns ++ `ready ++ `callee)) (ident memberE.constName!)
          (ident memberReadyName) (ident layoutsName) (ident layoutsTopName) fields? fieldsTop?
          (otherMembers.map (ident ·.input.constName!))
          (otherMembers.map (ident <| ·.ready.constName! ++ `callee))
          (← table otherMembers) (← table (#[member] ++ otherMembers)) costsStx
          (← Term.exprToSyntax shapedE) (others.toArray.map (CoveredRoute.fuel ·.2))
          (others.toArray.map (CoveredRoute.budget costs ·.2)) (CoveredJoinsRoute.fuel memberCode)
          budget.cost budget.scalar void
    let (type, value) ← Term.withoutErrToSorry do
      let type ← Term.elabType typeStx
      let value ← Term.elabTermEnsuringType valueStx type
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars type, ← instantiateMVars value)
    if type.hasMVar || value.hasMVar || value.hasSorry then
      throwError "covered joins wrapper: the claim of {context.f} has holes"
    let claimName := if void then "`CoveredJoinsPresentEntryRefines`, at the arguments of the \
        parameters that are not void," else "`CoveredJoinsEntryRefines`"
    let memberCheck := if budget.jumps.isSome then "checkShapedJumpsOnAt"
      else if budget.scalar then "checkScalarJoinsOn … true" else "checkCoveredJoins"
    let source := if budget.jumps.isSome then "coveredJumpsWrapperPresentRefines"
      else "coveredJoinsWrapperPresentRefines"
    let jumpsText := if budget.jumps.isSome then
        ", whose join points its body reaches by jumps, at the owned locals and headrooms of them"
      else ""
    let heartbeats ← hooks.addTheorem refinesName type value
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body of `{context.f}`, \
        a call of `{memberName}`, whose object `cases` may declare reset blocks and join points, \
        in the module of the declarations of its members: {claimName} at cost \
        {budget.cost}, the layouts `{layoutsTopName}`{fieldsText} (compiler IR → C refinement, from \
        `Closing.Input.{source}`, one kernel evaluation of `{memberCheck}` on the \
        callee{jumpsText}, one of `checkJoinsWrapper` on the wrapper and one of \
        `checkCoveredBody` per other member), with the premise {premise}."
    return some { cost := budget.cost,
                  theorems := #[(refinesName, heartbeats)],
                  premise })
    fun error => do
      stepFails ((certileanNamespace (← getEnv) context.f).str "covered route of a wrapper") error
      return none

end CertiLean.Tactic.Certify.CoveredJoinsWrapperRoute
