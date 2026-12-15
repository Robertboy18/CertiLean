/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.CoveredJoinsRoute
import CertiLean.EndToEnd.Closing.CalleeJoins

/-!
# The counted route with join points

A body with join points whose `let`s are scalar literals or full applications of the functions of
`lean.h` with a header row (`Calls.lineHeaders`), whose increments are not persistent and whose
`cases` are on `UInt8` locals that the emitter lowers to an `if` (`CalleeJoinsReady.check` at
`counted = true`), and that passes `Closing.joinLexicalCheck`, is certified by
`Closing.Input.CalleeEntryReady.joinsCountedRefines_profile`: the claim `EntryCountedRefines` at
headroom 0, from every caller memory with `CountsReady 0`, at the profile
`BodyProfile.dispatcher` and the call table of the header targets. The theorem holds for every
program; the route decides one declaration by two kernel evaluations
(`Closing.Input.joinCallsEntryCheck` and `Closing.Input.calleeJoinsBodyWith`).

* `callStep` and `candidate`: the test of the route on the compiled evaluation, which approximates
  the call check `JoinCallStep.check` by the names of the header targets and runs before the
  kernel steps;
* `claim`: the term of `joinsCountedRefines_profile` at an input, its entry facts, its links, a
  profile and a call table, with the body check `Eq.refl true`, which the kernel evaluates;
* `certify`: the input, the program, function, declaration and body of the input,
  `f.certified.ready`, `f.certified.links` and the claim `f.certified.refines` of the route, or the
  rejection of the decision unchanged for a body that is not a candidate and extended by the
  reason of the step that failed otherwise.

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.CountedJoins

open Lean Meta
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The `let` check of `candidate`: the full application of a function of `names` other than
`current`. -/
def callStep (current : Name) (names : List Name) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap name _ => name != current && names.contains name
  | _ => false

/-- Whether the definition `f` of the evaluation `evaluation` is a candidate of the route: its
body declares a join point, `CalleeJoinsReady.check` accepts it at `counted = true` in the emitter
context of its declaration in `recording` (`CoveredJoinsRoute.context?`) with the `let` check
`callStep` over the functions of the header targets of the definition (`Calls.lineHeaders`), and
it passes `Closing.joinLexicalCheck` from its parameters over the arities `Closing.lineArity` of
that context. -/
def candidate (recording : Recording) (evaluation : Evaluation) (f : Name) : MetaM Bool := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return false
  let some definition := evaluation.definitions[index]? | return false
  let declaration := definition.declaration
  let .code code := declaration.value | return false
  if CodeJoinFree.check code then return false
  let some context := CoveredJoinsRoute.context? recording declaration | return false
  let names := (← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map (·.row.function)
  let parameters := declaration.params.toList.map (·.fvarId)
  return CalleeJoinsReady.check (callStep context.currentFunction names) context true code &&
    Closing.joinLexicalCheck (Closing.joinTagRoot code) (Closing.lineArity context) parameters
      parameters [] code

/-- The term `Closing.Input.CalleeEntryReady.joinsCountedRefines_profile ready links linked
profile module (Eq.refl true)` at the input `inputE` and its type, the claim
`EntryCountedRefines` of the input at the globals of the profile: the implicit arguments are
those of the type of `profileE`, and the kernel evaluates the body check
`Closing.Input.calleeJoinsBodyWith` against `Eq.refl true` when the theorem is added. -/
def claim (inputE readyE linksE linkedE profileE moduleE : Expr) : MetaM (Expr × Expr) := do
  let info ← getConstInfo ``Closing.Input.CalleeEntryReady.joinsCountedRefines_profile
  let (arguments, _, conclusion) ← forallMetaTelescope info.type
  let rec binderNames : Expr → List Name
    | .forallE name _ body _ => name :: binderNames body
    | _ => []
  let names := binderNames info.type
  let argument (name : Name) : MetaM MVarId := do
    let some argument := (names.idxOf? name).bind (arguments[·]?)
      | throwError "joinsCountedRefines_profile has no binder {name}"
    return argument.mvarId!
  let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  for (name, value) in [(`input, inputE), (`ready, readyE), (`links, linksE),
      (`linked, linkedE), (`module, moduleE), (`checked, trueRefl)] do
    (← argument name).assign value
  let profile ← argument `profile
  unless ← isDefEq (← profile.getType) (← inferType profileE) do
    throwError "the profile type does not unify{indentExpr (← inferType profileE)}"
  profile.assign profileE
  let value ← instantiateMVars (mkAppN (mkConst info.name) arguments)
  let type ← instantiateMVars conclusion
  if value.hasMVar || type.hasMVar then
    throwError "the claim has unassigned arguments{indentExpr type}"
  return (value, type)

/-- The counted route with join points for `f`, whose definition in the evaluation `evaluation`
(with the record `recordE` and the constants `f.certified.evaluation`, `f.certified.valid` and
`f.certified.checks`, under the header with the inline closure when `inline` holds) is a
`candidate` in `recording`: the input `f.certified.input` (`callsInputOf`), its program, function,
declaration and body, the entry facts `f.certified.ready` (`Closing.Input.CalleeEntryReady`, from
the kernel's evaluation of `Closing.Input.joinCallsEntryCheck` on the input with the evaluation
whose identifiers are computed from character lists, `Quote.unquoteSourceIdentifiers`), the links
`f.certified.links` of the header targets when there are some (`Calls.headerLinks`), and the claim
`f.certified.refines` (`claim`): `EntryCountedRefines` at headroom 0 at the profile
`BodyProfile.dispatcher` over the globals of the declaration and the call table of the header
targets, with the kernel's evaluation of `Closing.Input.calleeJoinsBodyWith`. The rejection
`rejection` unchanged when `f` is not a candidate; with its reason extended by `countedJoins: `
and the reason of the step that fails otherwise. -/
def certify (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (recording : Recording)
    (evaluation : Evaluation) (inline : Bool) (recordE : Expr)
    (kernelHeartbeats : Array (String × Nat)) (rejection : Rejection) : DecisionM Certified := do
  unless ← candidate recording evaluation f do throwThe Rejection rejection
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection
      { rejection with reason := s!"{rejection.reason}\n  countedJoins: {reason}" }
  let attempt {α : Type} (step : String) (action : TermElabM α) : DecisionM α := do
    let result : TermElabM (Except String α) :=
      tryCatchRuntimeEx (Except.ok <$> action) fun error =>
        return .error (← error.toMessageData.toString)
    match ← result with
    | .ok value => pure value
    | .error reason => fail s!"{step}: {reason}"
  let ns := f ++ `certified
  let evaluationName := ns ++ `evaluation
  let (evaluationBits, evaluationBitsEq) ←
    Quote.unquoteSourceIdentifiers (← getConstInfo evaluationName).value!
  let mut mark ← Mark.now
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | fail s!"{f} has no C definition in the evaluation"
  let some definition := evaluation.definitions[index]?
    | fail s!"{f} has no C definition in the evaluation"
  let .code code := definition.declaration.value | fail "the declaration is extern"
  let inputName := ns ++ `input
  let inputE := mkConst inputName
  let parts : List (Name × Name × String) :=
    [(ns ++ `program, ``Closing.Input.program,
        s!"The CompCert program assembled from the C file of `{ns ++ `record}`."),
      (ns ++ `function, ``Closing.Input.function,
        s!"The Clight function of the C definition of `{f}`."),
      (ns ++ `declaration, ``Closing.Input.declaration,
        s!"The impure LCNF declaration of `{f}`."),
      (ns ++ `code, ``Closing.Input.code, s!"The impure LCNF body of `{f}`.")]
  attempt "the input" do
    addDefinition inputName (mkConst ``Closing.Input)
      (← callsInputOf recordE (mkConst evaluationName) (mkConst (ns ++ `valid))
        (mkConst (ns ++ `checks)) index inline)
      s!"The C definition of `{f}` in `{ns ++ `evaluation}`: the input of the counted route \
        with join points."
    for (name, field, doc) in parts do
      let value := mkApp (mkConst field) inputE
      addDefinition name (← inferType value) value doc
  push (← StepCost.since mark "input" (inputName :: parts.map (·.1)))
  mark ← Mark.now
  let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let readyName := ns ++ `ready
  let readyKernel ← attempt "the entry facts" do
    addTheorem readyName (mkApp (mkConst ``Closing.Input.CalleeEntryReady) inputE)
      (mkAppN (mkConst ``Closing.Input.of_joinCallsEntryCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq, trueRefl])
      s!"The declaration of `{f}` has the entry facts of the counted route with join points \
        (`Closing.Input.CalleeEntryReady`): it has a body, it is an active function of the \
        emitter context, its parameters are scalars of the rows or objects and its names are \
        distinct, from the kernel's reduction of `Closing.Input.joinCallsEntryCheck` to `true` \
        on the input with the evaluation's identifiers computed from character lists."
  push (← StepCost.since mark "ready" [readyName] readyKernel)
  mark ← Mark.now
  let linksName := ns ++ `links
  let refinesName := ns ++ `refines
  let refinesKernel ← attempt "the counted claim" do
    let headers ← Calls.lineHeaders evaluation index inputE
    let (linksE, linkedE) ← if headers.isEmpty then
        pure (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
      else do
        let (linksE, linkedE) ← Calls.headerLinks headers
        addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
          s!"The functions of `lean.h` that the body of `{f}` calls, with their Clight \
            functions in the lowered file, whose bodies are those of their rows of the header \
            table or of the narrow conversions (`Header.ExternLink`)."
        pure (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE)
    let programE := mkApp (mkConst ``Closing.Input.program) inputE
    let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls)
      (← mkListLit (← inferType declarationE) [declarationE])
    let functionsE := mkApp2 (mkConst ``Closing.Input.linkedFunctions) inputE linksE
    let profileE ← Module.profileAtInput inputE
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      (headers.map (·.target programE functionsE namesNodupE))
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
    let (value, type) ← claim inputE (mkConst readyName) linksE linkedE profileE moduleE
    unless type.isAppOfArity ``EntryCountedRefines 6 do
      throwError "the claim is not EntryCountedRefines{indentExpr type}"
    let type := mkAppN (mkConst ``EntryCountedRefines)
      (#[ns ++ `program, ns ++ `function, ns ++ `declaration, ns ++ `code].map (mkConst ·) ++
        type.getAppArgs.extract 4 6)
    addTheorem refinesName type value
      s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
        the impure LCNF body `{ns ++ `code}` of `{f}`, which declares join points, from every \
        caller memory with `CountsReady 0` (`EntryCountedRefines` at headroom 0, claim level 1, \
        from `Closing.Input.CalleeEntryReady.joinsCountedRefines_profile`): the kernel \
        evaluates the body check `Closing.Input.calleeJoinsBodyWith` at the profile \
        `BodyProfile.dispatcher` over the globals of the declaration and the call table of the \
        {headers.length} functions of `lean.h` that the body calls."
  push (← StepCost.since mark "refines" [refinesName] refinesKernel)
  mark ← Mark.now
  let theorems := #[readyName, refinesName]
  let found ← inPhase "A (audit)" (Axioms.offenders theorems Axioms.defaultAllowed)
  unless found.isEmpty do
    reject "A (audit)" s!"axioms outside {Axioms.defaultAllowed}: \
      {found.toList.map fun (name, axioms) => s!"{name}: {axioms.toList}"}"
  let axioms ← inPhase "A (audit)" do
    let mut all : Array Name := #[]
    for name in theorems do
      for axiomName in ← collectAxioms name do
        unless all.contains axiomName do all := all.push axiomName
    return all
  push (← StepCost.since mark "audit" [])
  return {
    fragment := "countedJoins"
    refines := refinesName
    returns? := none
    totalReason? := some s!"the counted route with join points states no total; {refinesName} \
      holds for every terminating run of the body from every caller memory with CountsReady 0"
    axioms
    kernelHeartbeats := kernelHeartbeats ++
      #[("ready", readyKernel.heartbeats), ("refines", refinesKernel.heartbeats)]
    nodes := code.size, costs := (← spent.get).2 }

end CertiLean.Tactic.Certify.CountedJoins
