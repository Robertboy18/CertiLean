/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Route.Decisions
public meta import CertiLean.Tactic.Certify.Route.Total

public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Retained
public import CertiLean.Tactic.Certify.Route.Decisions
public import CertiLean.Tactic.Certify.Route.Total

/-!
# `f.certified.total` in the counted route

`addTotal` adds total correctness beside the claim of the counted route, by the first of these ways that applies:

* through the call route (`addCallsTotal`), for scalars and small `Nat` and `Int` numbers, with one theorem for each C
  function that the call reaches;
* from the claim `HeaderRouteModuleCallRefines` (`countedTotalTheorem?`), at every runtime, for scalar arguments and a
  scalar or one-valued result, or one that is a number in compiled code, such as a `Nat` or a `BitVec n` (`numberOf?`).
  The kernel checks the readback equation of the source, by cases on the comparisons of the body (`decisionLeaf`), and
  that the C functions that the call reaches (`reachedNames`) call no external function;
* from the claim at every reached memory (`addRetainedTotal`), for a function that returns an argument, or a field of
  one, with a new count.

Types and proofs among the parameters, which the compiler erases, are quantified in the statement. `addReturned` states
the value that the call returns.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.EndToEnd
open Lean.Compiler.LCNF (Param)

/-- `result` applied to the arguments that `values` lists under the names of its binders, up to the
first binder that it does not list. -/
private def applyNamed (result : Name) (values : List (Name × Expr)) : MetaM Expr := do
  let head := mkConst result
  let mut type ← inferType head
  let mut arguments := #[]
  while true do
    let .forallE name _ body _ := type | break
    let some value := values.lookup name | break
    arguments := arguments.push value
    type := body.instantiate1 value
  return mkAppN head arguments

/-- The names of the C functions that a call of the C function `name` reaches, `name` first, or the first
external function that one of them calls. The conversions of small words to `Nat`
(`wordToNatFunctions`) are left out with what they call. -/
def reachedNames (evaluation : Evaluation) (name : String) : Except String (List String) := do
  let words := wordToNatFunctions.map fun entry => LP64ClightContext.sourceIdentifier entry.1
  let definitions := (Calls.dispatcherDefinitions evaluation).filter (!words.contains ·.1)
  let reached := Calls.reachedFunctions definitions (LP64ClightContext.sourceIdentifier name)
  for identifier in reached do
    let some (.function (.internal function)) := definitions.lookup identifier | continue
    if let some callee := function.body.calleeIdentifiers.find? (!(reached ++ words).contains ·) then
      throw s!"the C function {identifierText identifier} calls {identifierText callee}, which has no \
        body in the program"
  return reached.map identifierText

/-- A proof of `goal`, a `DefinedAs` for a list of functions: `Eq.refl` for each equation, which the
kernel checks when the theorem is added. -/
private partial def definedAsProof (goal : Expr) : MetaM Expr := do
  match_expr ← whnfD goal with
  | And equation rest =>
    let some (type, left, _) := equation.eq? | throwError "not an equation: {equation}"
    return mkApp4 (mkConst ``And.intro) equation rest (mkApp2 (mkConst ``Eq.refl [1]) type left)
      (← definedAsProof rest)
  | _ => return mkConst ``True.intro

/-- The immediate arguments of a call with the proof that they fit, as a list and one proof: the number `0`
for each parameter that `slots` marks as erased, and the scalars `encoded`, in order, for the others. -/
private def immediates : List Bool → List Expr → Expr × Expr
  | true :: slots, encoded =>
    cons (mkApp (mkConst ``Source.Claim.Immediate.tagged) (mkNatLit 0)) (mkConst ``fits_erased)
      (immediates slots encoded)
  | false :: slots, value :: encoded =>
    cons (mkApp (mkConst ``Source.Claim.Immediate.scalar) value) (mkConst ``trivial)
      (immediates slots encoded)
  | _, _ => (mkApp (mkConst ``List.nil [0]) type,
      mkApp2 (mkConst ``List.forall_mem_nil [0]) type (mkConst ``Source.Claim.Immediate.Fits))
where
  type := mkConst ``Source.Claim.Immediate
  cons (argument fits : Expr) : Expr × Expr → Expr × Expr
    | (rest, restFit) => (mkApp3 (mkConst ``List.cons [0]) type argument rest,
        mkApp4 (mkConst ``fits_cons) argument rest fits restFit)

/-- The number that a value of `type` is in compiled code, as a function, and a proof that equal numbers
are of equal values: for `Nat`, and for a structure with one field of such a type beside types and
proofs, such as `Fin n` and `BitVec n` (`hasTrivialStructure?`). `none` for another type. -/
partial def numberOf? (type : Expr) : Elab.TermElabM (Option (Expr × Expr)) := do
  let type ← whnfR type
  if type.isConstOf ``Nat then
    return some (← Elab.Term.elabTermAndSynthesize (← `(fun n : Nat => n)) none,
      ← Elab.Term.elabTermAndSynthesize (← `(fun (n n' : Nat) (h : n = n') => h)) none)
  let .const name _ := type.getAppFn | return none
  unless isStructure (← getEnv) name do return none
  let some trivial ← Lean.Compiler.LCNF.hasTrivialStructure? name | return none
  let some field := (getStructureFields (← getEnv) name)[trivial.fieldIdx]? | return none
  withLocalDeclD `b type fun b => withLocalDeclD `b' type fun b' => do
    let (value, value') := (← mkProjection b field, ← mkProjection b' field)
    let some (number, injective) ← numberOf? (← inferType value) | return none
    let numbers ← mkEq (number.beta #[value]) (number.beta #[value'])
    let proof ← withLocalDeclD `h numbers fun h => do
      -- Equal fields are of equal values: the other fields are proofs.
      let determined ← Elab.Term.elabTermAndSynthesize
        (← `(by intro h; cases $(← Elab.Term.exprToSyntax b):term; cases $(← Elab.Term.exprToSyntax b'):term
                cases h; rfl)) (← mkArrow (← mkEq value value') (← mkEq b b'))
      mkLambdaFVars #[b, b', h] (mkApp determined (mkApp3 injective value value' h))
    return some (← mkLambdaFVars #[b] (number.beta #[value]), proof)

/-- `countedTotalTheorem?` for a function with the signature `signature` over its parameters that are not
erased. `slots` says for each C parameter whether it is erased. -/
def countedTotalOf (f : Name) (signature : ParameterSignature) (slots : List Bool) (claim : Expr)
    (names? : Except String (List String)) (normalize : Bool) :
    Elab.TermElabM (Except String TotalStatement) := do
  let type ← inferType claim
  unless type.isAppOfArity ``HeaderRouteModuleCallRefines 9 do
    return .error "the claim is not that of a closed module"
  let parts := type.getAppArgs
  unless parts[6]!.isConstOf ``Source.Model.Externs.none && parts[7]!.isConstOf ``Bool.false do
    return .error "the module calls a standard extern or needs the bound on the tags of a `cases`"
  let some (inputType, input :: members) := parts[2]!.appArg!.listLit?
    | return .error "the members are not a list literal"
  if let some reason := LeanScalar.intParameter? signature.scalars then return .error reason
  let splits := signature.scalars.toList.filterMap LeanScalar.cases?
  let leaves := splits.foldl (fun n (_, constructors) => n * constructors.length) 1
  unless leaves ≤ 64 do
    return .error s!"the readback equation has {leaves} cases (more than 64)"
  let (rule, result, output) ← if signature.resultType.isConstOf ``Nat then
      pure (``Closing.Input.totalCorrect_nat, [], TotalRepresentation.taggedNat)
    else match ← signature.scalarSignature? with
      | .ok scalar =>
        pure (``Closing.Input.totalCorrect_scalar,
          [(`res, scalar.res), (`injective, ← scalar.result.injective)], .scalar)
      | .error reason =>
        if let some unique ← singleValued? signature.resultType then
          pure (``Closing.Input.totalCorrect_single, [(`unique, unique)], .single)
        else
          let some (number, injective) ← numberOf? signature.resultType | return .error reason
          pure (``Closing.Input.totalCorrect_number,
            [(`number, number), (`injective, injective)], .taggedNat)
  let names ← match names? with
    | .ok names => pure names
    | .error reason => return .error reason
  let words ← mkListLit (mkConst ``String) (wordToNatFunctions.map (mkStrLit ·.1))
  let some (namesE, closed) ← namesClosedProof? parts[1]! words [names.map mkStrLit]
    | return .error "the C functions that the call reaches do not call only each other"
  let defined ← definedAsProof (mkApp2 (mkConst ``DefinedAs) parts[1]! (mkConst ``wordToNatFunctions))
  let named ← match ← firstNamedFunction? namesE
      (mkApp3 (mkConst ``Source.Claim.NamedFunctions) parts[1]! namesE parts[3]!) with
    | .error reason => return .error reason
    | .ok proof => pure proof
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- The arguments, the proof that they fit, and the scalars of the same C values, which the statement has.
  let (arguments, fits, scalars) ← withLocalDeclD `a signature.inputType fun a => do
    let some (scalarType, encoded) := (mkApp signature.enc a).headBeta.listLit?
      | throwError "the encoding of the arguments is not a list literal"
    let (arguments, fits) := immediates slots encoded
    let scalars ← mkListLit scalarType (withErased slots encoded)
    return (← mkLambdaFVars #[a] arguments, ← mkLambdaFVars #[a] fits, ← mkLambdaFVars #[a]
      (← mkAppM ``List.map #[mkConst ``scalarValue, scalars]))
  let route := type.getAppFn.constName!
  -- The claim at the runtime with the contracts that it asks for. The statement is at every runtime.
  let (own, unfolded) := Answers.leastArguments Answers.emptyE (((← getConstInfo route).value!).beta parts)
  let over := unfolded.getAppArgs
  let head ← applyNamed rule ([(`A, signature.inputType), (`B, signature.resultType),
    (`need, over[0]!), (`base, over[1]!), (`ids, over[3]!), (`input, input),
    (`members, ← mkListLit inputType members), (`names, namesE), (`refines, mkAppN claim own),
    (`value, ← mkEqRefl (← mkAppM ``Lean.Compiler.LCNF.DeclValue.code
      #[mkApp (mkConst ``Closing.Input.code) input])),
    (`nonvoid, yes), (`joins, yes), (`closed, closed), (`defined, defined), (`named, named),
    (`arguments, arguments), (`fits, fits), (`typed, .lam `a signature.inputType yes .default),
    (`f, signature.fn)] ++ result)
  -- The readback equation, at the fuel of the number of members.
  let .forallE _ (.forallE _ _ equation _) _ _ ← whnfR (← inferType head)
    | throwError "expected the readback equation"
  let fuel := mkNatLit (members.length + 1)
  let leaf (goal : Expr) : MetaM Expr := do
    let .app (.app (.const ``Exists [level]) natural) body ← whnfR goal
      | throwError "not an existential: {goal}"
    let goal := (mkApp body fuel).headBeta
    return mkApp4 (mkConst ``Exists.intro [level]) natural body fuel
      (← if normalize then normalizedLeaf f goal else decisionLeaf goal)
  let kinds := signature.scalars.toList
  let binders := kinds.mapIdx fun i scalar =>
    (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => (pure scalar.leanType : Elab.TermElabM Expr))
  let readback ← withLocalDeclsD binders.toArray fun xs => do
    let goal ← Core.betaReduce (equation.instantiate1 (← tupleOf xs.toList))
    let cases := (xs.toList.zip kinds).filterMap fun (x, scalar) =>
      scalar.cases?.map fun (casesOn, constructors) => (x, casesOn, constructors)
    let curried ← mkLambdaFVars xs (← casesProve leaf goal cases)
    withLocalDeclD `a signature.inputType fun a => do
      let components ← if kinds.isEmpty then pure #[]
        else Tactic.Header.tupleComponents a kinds.length
      mkLambdaFVars #[a] (mkAppN curried components)
  let value := mkApp head readback
  -- The statement names the program and the function as the claim does.
  let programOf := mkApp (mkConst ``Closing.Input.program) input
  let functionOf := mkApp (mkConst ``Closing.Input.function) input
  let statement := ((← Core.betaReduce (← inferType value)).replace fun e =>
      if e.isAppOfArity ``Source.Claim.clightCallInputs 4 then some (mkApp e.appFn! scalars)
      else none).replace fun e =>
    if e == programOf then some parts[1]! else if e == functionOf then some parts[3]! else none
  let inputs := kinds.map fun _ => TotalRepresentation.scalar
  return .ok { type := statement, value, scope := { runtime := .every, inputs, output } }
where
  /-- The scalars of the C values of the arguments: that of `lean_box(0)` for each erased parameter. -/
  withErased : List Bool → List Expr → List Expr
    | true :: slots, encoded => Calls.erasedScalar :: withErased slots encoded
    | false :: slots, value :: encoded => value :: withErased slots encoded
    | _, _ => []

/-- The statement, proof and scope of `f.certified.total` from the claim `claim` of the counted route on
a closed module (`HeaderRouteModuleCallRefines`), or why there is none. The arguments are scalars, and
the result is a scalar, a number (`numberOf?`) or the one value of its type. The erased parameters of `f` (types and
proofs) are quantified outside, and their C arguments are `lean_box(0)`. The C functions `names?`, the one
of `f` first, must call only each other and those of `wordToNatFunctions`. The statement is at every
runtime (`Closing.Input.totalCorrect_scalar` and its three companions). The readback equation holds by
evaluation on each constructor of the `Bool` and enumeration parameters and in each branch of the
comparisons (`decisionLeaf`), with `normalize` by evaluation after rewriting its right side with
`readbackLemmas`. -/
def countedTotalTheorem? (f : Name) (parameters : List (Param .impure)) (claim : Expr)
    (names? : Except String (List String)) (normalize : Bool := false) :
    Elab.TermElabM (Except String TotalStatement) := do
  match ← parameterSignature? f parameters with
  | .ok signature =>
    countedTotalOf f signature (parameters.map fun _ => false) claim names? normalize
  | .error reason =>
    let answer ← withErasedParameters f parameters fun erased slots fn type kept => do
      if erased.isEmpty then return .error reason
      let signature ← match ← parameterSignatureOf? fn type kept with
        | .error reason => return .error reason
        | .ok signature => pure signature
      match ← countedTotalOf f signature slots claim names? normalize with
      | .error reason => return .error reason
      | .ok { type, value, scope } =>
        return .ok { type := ← mkForallFVars erased type, value := ← mkLambdaFVars erased value, scope }
    return answer.bind id

namespace CountedRoute

/-- Adds `f.certified.total` from the claim `f.certified.refines` of the counted route on the module of
`context`, when the function is one of `countedTotalTheorem?`: the scope of the theorem, or why there
is none. When the kernel does not accept the readback equation by evaluation alone, its right side is
rewritten first. -/
def addClaimTotal (hooks : Module.Hooks) (context : Module.Context) (ns : Name) :
    Elab.TermElabM (Except String TotalScope) := do
  let { f, evaluation, members, .. } := context
  let some index := members.head? | return .error s!"no definition of {f}"
  let some definition := evaluation.definitions[index]? | return .error s!"no definition of {f}"
  let refines := ns ++ `refines
  let names? := reachedNames evaluation definition.definition.name
  let add (normalize : Bool) : Elab.TermElabM (Except String TotalScope) := do
    match ← countedTotalTheorem? f definition.declaration.params.toList (mkConst refines) names?
        normalize with
    | .error reason => return .error reason
    | .ok { type, value, scope } =>
      let doc := s!"**Total correctness of the C function of `{f}` at every runtime.** From every memory of \
        the caller the call on the Clight values of the arguments terminates, and every outcome \
        represents the value of the Lean definition `{specName (← getEnv) f}`. From the claim \
        `{refines}` and the readback equation of the source, since the C functions that the call \
        reaches call no external function (`Closing.Input.totalCorrect_immediates`)."
      let doc := if definition.declaration.params.any (·.type.isConstOf ``lcErased) then
          s!"{doc} The erased parameters of `{f}` (types and proofs) are quantified outside, and their \
            C arguments are `lean_box(0)`."
        else doc
      discard <| hooks.addTheorem (ns ++ `total) type value doc
      return .ok scope
  try add false catch first =>
    stepFails (ns ++ `total) first
    try add true catch second =>
      claimFails (ns ++ `total) second
      let reason := (← first.toMessageData.toString).takeWhile (· ≠ '\n')
      return .error s!"no proof that the source of {f} returns the value of {f}: {reason}"

/-- Adds `f.certified.total` for a function that returns an argument, or a field of one, with a new count, from the
claim `f.certified.refines_reached` (`retainedTotal?`): the scope of the theorem, or `none` for another function. -/
def addRetainedTotal (hooks : Module.Hooks) (context : Module.Context) (ns : Name) :
    Elab.TermElabM (Option TotalScope) := do
  let { f, evaluation, members, .. } := context
  let some { declaration, .. } := members.head?.bind (evaluation.definitions[·]?) | return none
  let .code code := declaration.value | return none
  let environment ← getEnv
  try
    let some { type, value, scope } ← retainedTotal? f ns declaration.params.toList code (route := true)
      | return none
    discard <| hooks.addTheorem (ns ++ `total) type value s!"Every represented call of `{f}` on the \
      checked input tree returns its Lean result in {scope.runtime.text}. Erased parameters use tagged \
      zero. The result image is read from the final memory after the increment."
    return some scope
  catch error =>
    setEnv environment
    claimFails (ns ++ `total) error
    return none

/-- Adds `f.certified.total` through the call route (`callsTotal`), with a `Computes` theorem for `f` and for
each function that it calls: the scope of the theorem, or why there is none. This route also takes small
`Nat` and `Int` arguments and the functions of `lean.h` with a row at `EndToEnd.dispatcher`, the runtime of the
theorem then. The hooks record the total alone: its audit covers the theorems that it uses. -/
def addCallsTotal (hooks : Module.Hooks) (context : Module.Context) :
    Elab.TermElabM (Except String TotalScope) := do
  let { f, evaluation, members, recordE, evaluationE, validE, checksE, .. } := context
  let some index := members.head? | return .error s!"no definition of {f}"
  let environment ← getEnv
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { phase := "C (calls)", reason }
  match ← (callsTotal (← IO.mkRef (0, #[])) f ``Config.lp64InlineClosure evaluation index recordE
      evaluationE validE checksE fail none
      (addTotal := fun name type value doc =>
        return { heartbeats := ← hooks.addTheorem name type value doc })).run with
  | .ok (_, _, scope, _) => return .ok scope
  | .error rejection =>
    setEnv environment
    return .error rejection.reason

/-- Adds what the theorem `f.certified.total` says about the value that the call returns:
`f.certified.returnsValue` for a total at every runtime, `f.certified.returnsAtCalls` for one at fewer. -/
def addReturned (hooks : Module.Hooks) (f ns : Name) : Elab.TermElabM Unit := do
  let total := ns ++ `total
  unless (← getEnv).contains total do return
  if let some (type, value) ← returnsValueTheorem? total then
    discard <| hooks.addTheorem (ns ++ `returnsValue) type value (returnsValueDoc f total)
  else if let some (type, value) ← returnsAtCallsTheorem? total then
    discard <| hooks.addTheorem (ns ++ `returnsAtCalls) type value (returnsAtCallsDoc f total)

/-- Adds `f.certified.total` by steps of `optional`, each with a limit of its own: through the call route
(`addCallsTotal`), which proves each C function that the call reaches once, and when that has none from the
claims of the counted route (`addClaimTotal`, `addRetainedTotal`). Then `total` has the scope of the theorem, or why
there is none. -/
def addTotal (hooks : Module.Hooks) (optional : String → Elab.TermElabM Unit → Elab.TermElabM Unit)
    (context : Module.Context) (ns : Name) (total : IO.Ref (Except String TotalScope)) :
    Elab.TermElabM Unit := do
  -- What stands when `optional` ends a step at its limit.
  let stopped := s!"the proof of {ns ++ `total} stopped at its limit"
  total.set (.error stopped)
  let set (scope : TotalScope) : Elab.TermElabM Unit := do
    addReturned hooks context.f ns
    total.set (.ok scope)
  optional "total through calls" do
    match ← addCallsTotal hooks context with
    | .ok scope => set scope
    | .error reason => total.set (.error reason)
  optional "total" do
    let .error calls ← total.get | return
    total.set (.error (if calls == stopped then stopped else s!"{stopped}; the call route: {calls}"))
    match ← addClaimTotal hooks context ns with
    | .ok scope => set scope
    | .error reason =>
      if let some scope ← addRetainedTotal hooks context ns then set scope
      else total.set (.error (if calls == reason then reason else s!"{reason}; the call route: {calls}"))

end CountedRoute

end CertiLean.Tactic.Certify
