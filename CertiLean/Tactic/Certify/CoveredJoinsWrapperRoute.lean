/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.CoveredJoinsRoute
import CertiLean.EndToEnd.Closing.CoveredJoinsWrapper

/-!
# The covered route of a wrapper of a joins member

The terms of the claim of a wrapper `let y := m args; return y` of the member `m` of its module,
whose body has reset blocks or join points: `Closing.Input.coveredJoinsWrapperRefines`, with one
kernel evaluation of `checkCoveredJoins` on the member, one of `checkJoinsWrapper` on the wrapper
and one of `checkCoveredBody` per other member (`certify?`).
-/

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
`member` (with the readiness `memberReady`, the layouts `layouts`, the fuel `memberFuel` and the
cost `budget`), as terms: `CoveredJoinsEntryRefines` of the wrapper at its function, `budget` and
the layouts `layoutsTop`, in the module of the declarations of `member`, `input` and `others`, by
`Closing.Input.coveredJoinsWrapperRefines`. `table` is the call table of `others`,
`wrapperTable` the one of `member` and `others`; per other member its generated callee with three
equations and one kernel evaluation of `checkCoveredBody` with the fuel and budget of `fuels` and
`budgets`; the kernel's evaluations of `unboxedCheck`, `nonvoidCheck` and `checkCoveredJoins` on
the member and of `checkJoinsWrapper` on the wrapper (`validate_rfl`); the names decided to be no
modeled extern and distinct and the parameters to be distinct. -/
def joinsWrapperTerms (inline input inputCallee member memberReady layouts layoutsTop : Ident)
    (others callees : Array Ident) (table wrapperTable costs shaped : Term)
    (fuels budgets : Array Nat) (memberFuel budget : Nat) : MacroM (Term × Term) := do
  let declarations ← `(List.map Closing.Input.declaration [$member, $input, $others,*])
  let type ← `(CoveredJoinsEntryRefines (($input).headerProgram $inline)
      (($input).headerRuntime $inline)
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
      $declarations ($input).declaration ($input).function $(quote budget) $layoutsTop)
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
  let value ← `(by
    have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
    have $wrapperNodup : (List.map (·.declaration.name) ($member :: $list)).Nodup := by
      decide +kernel
    haveI := ($input).sameInput_headerProgram $inline
    haveI : Closing.Input.SameInput (($input).headerProgram $inline) ($member).program := ⟨rfl⟩
    exact Closing.Input.coveredJoinsWrapperRefines $input $inline (members := $list) $member
      $profile $table $wrapperTable $costs $calleesProof $callee rfl rfl
      ⟨($member).declaration_mem, ($callee).info, ($callee).context_eq, ($callee).functionInfo,
        ($callee).active, ($callee).value, ($callee).functionEmission⟩
      (fun boxed => Nat.not_lt.mpr
        (of_decide_eq_true (by validate_rfl : ($member).unboxedCheck = true)) boxed.1)
      (Closing.Input.nonvoid_of_nonvoidCheck (by validate_rfl : ($member).nonvoidCheck = true))
      (memberFuel := $(quote memberFuel)) (budget := $(quote budget)) (shaped := $shaped)
      (layoutsOf := $layouts) (by validate_rfl) ($inputCallee _ _) rfl
      ((Closing.moduleFunctions_of_mem $wrapperNodup (List.Mem.head _)).trans rfl)
      (layoutsTop := $layoutsTop) (by validate_rfl) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
  return (type, value)

/-- Each claim `(x, n, cs)` of the member on a parameter `x`, moved to the argument `id` of the
wrapper's call with `(x, id) ∈ params.zip ids`; claims on no such parameter are dropped. -/
def wrapperClaims (params : List (Param .impure)) (ids : List FVarId)
    (claims : List (FVarId × Name × List CtorInfo)) : List (FVarId × Name × List CtorInfo) :=
  claims.filterMap fun (x, type, constructors) =>
    ((params.zip ids).find? (·.1.fvarId == x)).map fun pair => (pair.2, type, constructors)

/-- The claims and the budget of the covered route with reset blocks at the member `m` of the
definition `f` of the evaluation `compiled?` under `Config.lp64` when the bodies of the module of
`f` (`CoveredRoute.bodies?`) are a wrapper of `m` (`joinsWrapper`): the claims of the join route
at `m` (`JoinShaped.candidate?`), else those of its reset blocks
(`CoveredJoinsRoute.resetCandidate?`), and a budget of `CoveredJoinsRoute.candidate?` at them with
no field claims and not scalar; `none` otherwise. -/
def candidate? (recording : Recording) (compiled? : Option (Except Evaluation.Error Evaluation))
    (f : Name) :
    MetaM (Option (List (FVarId × Name × List CtorInfo) × CoveredJoinsRoute.Budget)) := do
  let some (.ok evaluation) := compiled? | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some bodies := CoveredRoute.bodies? evaluation index | return none
  unless joinsWrapper bodies do return none
  let some (member, _) := bodies[1]? | return none
  let some claims ← (do
      if let some claims ← JoinShaped.candidate? compiled? member then return some claims
      CoveredJoinsRoute.resetCandidate? recording compiled? member : MetaM _) | return none
  let some budget := CoveredJoinsRoute.candidate? recording compiled? member claims | return none
  return if budget.scalar || !budget.fields.isEmpty then none else some (claims, budget)

/-- The covered route for a wrapper `context.f` of its second member `m`
(`joinsWrapper`), a candidate of the covered route with reset blocks with the claims `claims` and
the budget `budget` (`CoveredJoinsRoute.candidate?` at `m`, with no field claims and not scalar):
`f.certified.inline_closure`, the input of `m` and its readiness `JoinLineCalleeReady`, the inputs
and line readinesses of the other members (from the third on), the layouts of `m`
(`f.certified.layouts`) and of the wrapper's arguments (`f.certified.layoutsTop`, `wrapperClaims`),
and `refinesName`, the claim of `joinsWrapperTerms`. `none`, with the environment and the messages
restored, when a step fails. -/
def certify? (hooks : Module.Hooks) (context : Module.Context) (refinesName : Name)
    (claims : List (FVarId × Name × List CtorInfo)) (budget : CoveredJoinsRoute.Budget) :
    TermElabM (Option CoveredRoute.Outcome) := do
  let some index := context.members.head? | return none
  let some memberIndex := context.members[1]? | return none
  let some bodies := CoveredRoute.bodies? context.evaluation index | return none
  unless joinsWrapper bodies && !budget.scalar && budget.fields.isEmpty do return none
  let some (_, .let declaration _) := bodies.head? | return none
  let .fap _ arguments := declaration.value | return none
  let some ids := OwnedLocals.ofArguments arguments.toList | return none
  let some memberDefinition := context.evaluation.definitions[memberIndex]? | return none
  let .code memberCode := memberDefinition.declaration.value | return none
  let others := bodies.drop 2
  let some otherCosts := CoveredRoute.costs? others | return none
  let costs (name : Name) : Nat :=
    if name == memberDefinition.declaration.name then budget.cost else otherCosts name
  let env ← getEnv
  let messages := (← getThe Core.State).messages
  tryCatchRuntimeEx (do
    let ns := context.f ++ `certified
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
    let topClaims := wrapperClaims memberDefinition.declaration.params.toList ids claims
    hooks.addDefinition layoutsTopName layoutsType (← CoveredJoinsRoute.layoutsOfE topClaims)
      s!"The layouts of the arguments {topClaims.map (·.1.name)} of the call of \
        `{memberName}` in `{context.f}`: those of the parameters of `{memberName}`."
    let shapedE ← mkListLit (mkConst ``FVarId)
      (memberDefinition.declaration.params.toList.map fun parameter =>
        mkApp (mkConst ``FVarId.mk) (toExpr parameter.fvarId.name))
    let ident (name : Name) : Ident := mkIdent (`_root_ ++ name)
    let entries ← (bodies.drop 1).toArray.mapM fun (name, _) =>
      `(($(quote name), $(quote (costs name))))
    let costsStx ← `(fun name => (List.lookup name [$entries,*]).getD 0)
    let (typeStx, valueStx) ← liftMacroM <| joinsWrapperTerms (ident inlineName)
      (ident (ns ++ `input)) (ident (ns ++ `ready ++ `callee)) (ident memberE.constName!)
      (ident memberReadyName) (ident layoutsName) (ident layoutsTopName)
      (otherMembers.map (ident ·.input.constName!))
      (otherMembers.map (ident <| ·.ready.constName! ++ `callee))
      (← table otherMembers) (← table (#[member] ++ otherMembers)) costsStx
      (← Term.exprToSyntax shapedE) (others.toArray.map (CoveredRoute.fuel ·.2))
      (others.toArray.map (CoveredRoute.budget costs ·.2)) (CoveredJoinsRoute.fuel memberCode)
      budget.cost
    let (type, value) ← Term.withoutErrToSorry do
      let type ← Term.elabType typeStx
      let value ← Term.elabTermEnsuringType valueStx type
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars type, ← instantiateMVars value)
    if type.hasMVar || value.hasMVar || value.hasSorry then
      throwError "covered joins wrapper: the claim of {context.f} has holes"
    let heartbeats ← hooks.addTheorem refinesName type value
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body of `{context.f}`, \
        a call of `{memberName}`, whose object `cases` may declare reset blocks and join points, \
        in the module of the declarations of its members: `CoveredJoinsEntryRefines` at cost \
        {budget.cost} and the layouts `{layoutsTopName}` (claim level 1, from \
        `Closing.Input.coveredJoinsWrapperRefines`, one kernel evaluation of `checkCoveredJoins` \
        on the callee, one of `checkJoinsWrapper` on the wrapper and one of `checkCoveredBody` \
        per other member), with the premise {CoveredJoinsRoute.premise}."
    return some { cost := budget.cost,
                  theorems := #[(refinesName, heartbeats)],
                  premise := CoveredJoinsRoute.premise })
    fun _ => do
      setEnv env
      modifyThe Core.State fun state => { state with messages }
      return none

end CertiLean.Tactic.Certify.CoveredJoinsWrapperRoute
