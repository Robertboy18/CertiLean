/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.WordLiteral

public import CertiLean.EndToEnd.Closing.WordLiteral
public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Verdict.State

/-!
# Checking word literals

Build a refinement proof when evaluation recognizes a nonallocating literal body.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open CertiLean.EndToEnd CertiLean.Tactic

/-- Supply the remaining equations by reflexivity on their right sides. The kernel
checks the reductions against the selected declaration and its actual lowering. -/
private def equations (proof : Expr) : MetaM (Expr × Expr) := do
  let mut type ← inferType proof
  let mut term := proof
  while type.isForall do
    let some (_, _, rhs) := type.bindingDomain!.eq? | throwError "expected a word literal equation"
    let eq ← mkEqRefl rhs
    term := mkApp term eq
    type := type.bindingBody!.instantiate1 eq
  return (type, term)

/-- Add the supplemented program and specialize the refinement to this literal. -/
private def wordProof (v : Evaluated) (idx : Nat) (fe : FunctionEvaluation) :
    Term.TermElabM (KernelCost × KernelCost) := do
  let { f, ns, recordE, evaluationE, validName, checksName, .. } := v
  let input ← callsInputOf recordE evaluationE (mkConst validName) (mkConst checksName) idx
  addDefinition (ns ++ `input) (mkConst ``Closing.Input) input
    s!"The selected lowering of `{f}`, before adding the word header."
  let i := mkConst (ns ++ `input)
  let linked := mkApp2 (mkConst ``WordLiteral.link) i RunCheck.trueRefl
  addDefinition (ns ++ `linked) (← inferType linked) linked
    s!"The checked assembly with the word header demanded by the file of `{f}`."
  let link := mkConst (ns ++ `linked)
  let program ← mkAppM ``Config.WordLinked.program #[link]
  addDefinition (ns ++ `program) (← inferType program) program
    s!"The assembled program of `{f}` including the internal word wrapper."
  for (name, proj, doc) in [(`function, ``Closing.Input.function, "Clight function"),
      (`params, ``Closing.Input.parameters, "impure parameters"),
      (`code, ``Closing.Input.code, "impure body")] do
    let value := mkApp (mkConst proj) i
    addDefinition (ns ++ name) (← inferType value) value s!"The {doc} of `{f}`."
  let (type, member) ← equations (mkApp2 (mkConst ``WordLiteral.member) i link)
  let m ← addTheorem (ns ++ `member) type member
    s!"The program with the word header defines the selected Clight function of `{f}`."
  let parts := mkApp (mkConst ``WordLiteral.parts?) (mkApp (mkConst ``Closing.Input.functionEvaluation) i)
  let p := mkApp3 (mkConst ``Option.get [0]) (mkConst ``WordLiteral.Parts) parts RunCheck.trueRefl
  let names ← ClosureRoute.namesProof (mkConst (ns ++ `function))
  let byValue ← Calls.byValueParametersProof fe.lowered.function.parameters
  let (_, proof) ← equations (mkAppN (mkConst ``WordLiteral.checked)
    #[i, link, mkConst validName, RunCheck.trueRefl, p, names, byValue])
  let type := mkApp5 (mkConst ``Refines) (mkConst (ns ++ `program)) (mkConst (ns ++ `function))
    (mkConst (ns ++ `params)) (mkConst (ns ++ `code))
    (mkApp (mkConst ``Fragment.Contract) (mkConst ``Fragment.straightLine))
  let r ← addTheorem (ns ++ `refines) type proof
    s!"compiler IR → C refinement for `{f}` at every runtime through the internal word wrapper."
  return (m, r)

/-- A word literal whose tagged representation fits. Allocation and
external calls are outside this route. -/
def word? (v : Evaluated) (costs : Array (String × Nat)) : DecisionM (Option Certified) := do
  let { ns, f, evaluation, .. } := v
  if v.inline || v.filtered || !v.memberRoots.isEmpty || v.closeResidual?.isSome then return none
  let some idx := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some fe := evaluation.definitions[idx]? | return none
  let .code code := fe.declaration.value | return none
  let some p := WordLiteral.parts? fe | return none
  unless fe.declaration.params.size == fe.lowered.function.parameters.length &&
      2 ^ 32 ≤ p.value && p.value < 2 ^ 63 do return none
  let mark ← Mark.now
  let (m, r) ← inPhase "B (word literal)" (wordProof v idx fe)
  let refines := ns ++ `refines
  v.push (← StepCost.since mark "word" [ns ++ `member, refines]
    ⟨m.heartbeats + r.heartbeats, m.milliseconds + r.milliseconds⟩)
  let mut kernelHeartbeats := costs.push ("member", m.heartbeats) |>.push ("refines", r.heartbeats)
  let mut total? := none
  let mut totalScope? := none
  let mut totalReason? := v.noTotal?
  if totalReason?.isNone then
    let mark ← Mark.now
    let total := ns ++ `total
    match ← totalAttempt f fe.declaration.params.toList fe (mkConst (ns ++ `program)) (mkConst (ns ++ `function))
        (mkConst (ns ++ `params)) (mkConst (ns ++ `code)) (mkConst ``Fragment.straightLine)
        refines ns total false with
    | .ok (k, scope) =>
      total? := some total
      totalScope? := some scope
      kernelHeartbeats := kernelHeartbeats.push ("total", k.heartbeats)
      v.push (← StepCost.since mark "total" [total] k)
    | .error why => totalReason? := some why
  let mut returnsValue? := none
  let mut returnsReason? := none
  if let some total := total? then
    let mark ← Mark.now
    match ← returnsValueAttempt f total with
    | .ok (some (name, k)) =>
      kernelHeartbeats := kernelHeartbeats.push ("returnsValue", k.heartbeats)
      returnsValue? := some name
      v.push (← StepCost.since mark "returnsValue" [name] k)
    | .ok none => pure ()
    | .error why => returnsReason? := some why
  let mark ← Mark.now
  let axioms ← auditedAxioms ([ns ++ `member, refines] ++ total?.toList ++ returnsValue?.toList)
  v.push (← StepCost.since mark "audit" [])
  return some {
    fragment := "wordLiteral", refines, total?, totalReason?, totalScope?,
    returns? := none, returnsAtCalls? := none, returnsValue?, returnsReason?, axioms, kernelHeartbeats,
    nodes := code.size, costs := (← v.spent.get).2 }

end CertiLean.Tactic.Certify.Verdict
