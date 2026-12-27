/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.ToClight.Identifier

public import CertiLean.EndToEnd.Evaluation.KernelForm
public import CertiLean.Tactic.Certify.CheckedDecl
public import CertiLean.ToClight.Identifier

/-!
# Kernel proofs for large recordings

The result is the same evaluation constant and equation consumed by the
other checks. Separate declarations let the kernel release the intermediate
reductions before starting the next proof.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

open Lean Lean.Meta CertiLean.EndToEnd

/-- Share the quoted identifier bits before replacing them by their source
names so that each identifier needs decoding only once. -/
def quoteEvaluationNames (literal : Expr) : Expr :=
  Quote.quoteSourceIdentifiers (_root_.ShareCommon.shareCommon' literal)

/-- Suffixes of the independent checks, in the order of the premises
of `evaluate_of_phases`. The certificate reader recognizes these names. -/
def evaluationParts : List Name :=
  [`resolved, `definitions, `emitted, `initialized, `lowered]

/-- The forms of the parts of the pipeline in the stages, in the order of
`evaluate_of_phases`, each with the theorem that it is the same function. -/
def phaseForms : Array (Name × Name) :=
  #[(``EmitC.FunctionSectionReadiness.checkOnce, ``EmitC.FunctionSectionReadiness.checkOnce_eq),
    (``evaluateFunctionsInKernel, ``evaluateFunctionsInKernel_eq),
    (``initializationTextInKernel, ``initializationTextInKernel_eq),
    (``buildInKernel, ``buildInKernel_eq),
    (``lowerWithDefinitionsInKernel, ``lowerWithDefinitionsInKernel_eq)]

/-- Check each grouped equation by reflexivity, in the forms `phaseForms`, then
instantiate the assembly theorem. `equation` is the equation of the single
check, `evaluateInKernel cfg record = .ok name`. The equation of a stage is
named `parts ++ stage`. -/
def checkPhases (cfg record proposed : Expr) (name equation parts : Name)
    (doc : String) : MetaM (Nat × Nat) := do
  let literal := _root_.ShareCommon.shareCommon' (quoteEvaluationNames proposed)
  addDefinition name (mkConst ``Evaluation) literal doc
  let start ← IO.monoMsNow
  let mut heartbeats := 0
  let mut proof := mkAppN (mkConst ``evaluate_of_phases) <| #[cfg, record, mkConst name] ++
    phaseForms.map (mkConst ·.1) ++ phaseForms.map (mkConst ·.2)
  let mut goal ← inferType proof
  for phase in evaluationParts do
    let .forallE _ type rest _ := goal | throwError "missing evaluation stage {phase}"
    let some (_, lhs, _) := type.eq? | throwError "expected an equation at {phase}"
    let part := parts ++ phase
    let cost ← addTheorem part type (← mkEqRefl lhs) s!"The {phase} stage of `{name}`."
    trace[CertiLean.kernel] "{part} in {cost.milliseconds} ms, {cost.heartbeats}k heartbeats"
    heartbeats := heartbeats + cost.heartbeats
    proof := mkApp proof (mkConst part)
    goal := rest.instantiate1 (mkConst part)
  let some (type, _, result) := goal.eq? | throwError "incomplete evaluation proof for {name}"
  let form := mkApp2 (mkConst ``evaluateInKernel) cfg record
  let cost ← addTheorem equation (mkApp3 (mkConst ``Eq [1]) type form result)
    (mkApp4 (mkConst ``evaluateInKernel_of) cfg record (mkConst name) proof)
    s!"The pipeline computed `{name}`."
  return (heartbeats + cost.heartbeats, (← IO.monoMsNow) - start)

end CertiLean.Tactic.Certify
