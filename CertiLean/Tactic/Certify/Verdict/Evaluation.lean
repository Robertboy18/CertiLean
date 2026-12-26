/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Verdict.Routes
import CertiLean.Tactic.Certify.Reuse

/-!
# Step K of the certification decision

`checkEvaluation` is the kernel evaluation of a recording: the constants `evaluation`, `valid`, `sections`,
`sections_render` and `checks` under `f.certified`, with the kernel cost of each. The routes
(`Tactic.Certify.Verdict`) and the closed execution of `Tactic.Decide` run it. It is meta code and states no
theorem itself.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The configuration of the decision, with the names of the configuration, of its facts, of its reserved
numbers and of the equation of those: with the inline closure when `inline`, else LP64. -/
def pipelineConfig (inline : Bool) : EndToEnd.Config × Name × Name × Name × Name :=
  if inline then
      (Config.lp64InlineClosure, ``Config.lp64InlineClosure, ``Config.lp64InlineClosureFacts,
        ``lp64InlineClosureReservedNumbers, ``lp64InlineClosureFacts_reservedNumbers)
    else (Config.lp64, ``Config.lp64, ``Config.lp64Facts, ``lp64ReservedNumbers,
      ``lp64Facts_reservedNumbers)

/-- K. Check the recording, rendering, global names and resolved calls before building a
`Closing.Input`. Both the general routes and closed execution use these same kernel checks.
`evaluation_eq` is checked once per environment, recording, configuration and options
(`checkOnceUsing`). -/
def checkEvaluation (spent : IO.Ref (Nat × Array StepCost)) (f ns : Name) (inline : Bool)
    (compiled : Except Evaluation.Error Evaluation) (prior? : Option String := none) :
    DecisionM (Evaluation × Bool × Expr × Expr × Array (String × Nat)) := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let recordName := ns ++ `record
  let (_, configName, factsName, reservedName, reservedEqName) := pipelineConfig inline
  let lp64 := mkConst configName
  let facts := mkConst factsName
  let recordE := mkConst recordName
  let evaluationName := ns ++ `evaluation
  let evaluationE := mkConst evaluationName
  let inKernel {α : Type} (action : TermElabM α) : DecisionM α :=
    tryCatchThe Rejection (inPhase "K (kernel evaluation)"
        (withOptions (maxRecDepth.set · recordingRecDepth) action)) fun rejection =>
      match prior? with
      | some reason => do
        trace[CertiLean.kernel] "certilean {f}: K rejects ({rejection.reason}); the \
          rejection before K is kept"
        throwThe Rejection { phase := "G (residual)", reason, timedOut := rejection.timedOut }
      | none => throwThe Rejection rejection
  let mut kernelHeartbeats : Array (String × Nat) := #[]
  let mut mark ← Mark.now
  -- Selection has already run the pipeline. Quote its result only on a cache miss.
  -- On failure keep the interpreter's diagnostic for the recorded term.
  let check := match compiled with
    | .ok e => checkOnceUsing (fun _ => return .ok (toExpr e))
    | .error _ => checkOnce
  let (heartbeats, milliseconds) ← inKernel <|
    check evaluationName (ns ++ `evaluation_eq) (mkConst ``Evaluation)
      (mkApp2 (mkConst ``evaluate) lp64 recordE)
      s!"The evaluation of the pipeline under `{configName}` on `{recordName}`, \
        checked by the kernel in `{ns ++ `evaluation_eq}`."
  kernelHeartbeats := kernelHeartbeats.push ("evaluation_eq", heartbeats)
  push (← StepCost.since mark "evaluation_eq"
    [evaluationName, ns ++ `evaluation_eq] { heartbeats, milliseconds })
  mark ← Mark.now
  let validName := ns ++ `valid
  let kernel ← inKernel <|
    addTheorem validName (mkApp3 (mkConst ``Evaluation.Valid) lp64 recordE evaluationE)
      (mkApp4 (mkConst ``evaluate_valid) lp64 recordE evaluationE
        (mkConst (ns ++ `evaluation_eq)))
      s!"The facts of every stage of `{evaluationName}`, the evaluation of the pipeline \
        under `{configName}` on `{recordName}`."
  kernelHeartbeats := kernelHeartbeats.push ("valid", kernel.heartbeats)
  push (← StepCost.since mark "valid" [validName] kernel)
  mark ← Mark.now
  -- The sections of the evaluation, as the constant `sections` that the later declarations
  -- of the module with the same sections share, and their rendering, proved once for it.
  let evaluation ← match compiled with
    | .ok evaluation => pure evaluation
    | .error _ => reject "K (kernel evaluation)" "the compiled evaluation fails"
  let sectionsType := mkConst ``EmitC.Clight.GeneratedSections
  let sectionsLiteral :=
    _root_.ShareCommon.shareCommon' (Quote.quoteSourceIdentifiers (toExpr evaluation.sections))
  let sectionsName ← match ← localDefinition? isSectionsName sectionsType sectionsLiteral with
    | some existing => pure existing
    | none => inKernel do
        let name := ns ++ `sections
        addDeclSync <| .defnDecl {
          name, levelParams := [], type := sectionsType, value := sectionsLiteral
          hints := .regular 0, safety := .safe }
        modifyEnv (addNoncomputable · name)
        enableRealizationsForConst name
        addDocStringCore name s!"The typed initialization sections of `{evaluationName}`, \
          the evaluation of `{recordName}` (`{ns ++ `sections_eq}`), and of every later \
          declaration of the module with the same sections."
        pure name
  let sectionsE := mkConst sectionsName
  let evaluationSections := mkApp (mkConst ``Evaluation.sections) evaluationE
  let sectionsEqName := ns ++ `sections_eq
  let kernel ← inKernel <|
    addTheorem sectionsEqName (← mkEq evaluationSections sectionsE) (← mkEqRefl sectionsE)
      s!"The sections of `{evaluationName}` are `{sectionsName}`."
  kernelHeartbeats := kernelHeartbeats.push ("sections_eq", kernel.heartbeats)
  push (← StepCost.since mark "sections_eq" [ns ++ `sections, sectionsEqName] kernel)
  mark ← Mark.now
  let render := mkConst ``EmitC.Clight.GeneratedSections.render
  let renderName := sectionsName.getPrefix ++ `sections_render
  let text := mkApp (mkConst ``Recording.initializationText) recordE
  let string := mkConst ``String
  -- `evaluation.sections.render = text` for every valid evaluation, with no evaluation by the
  -- kernel (`EntryCheck.Render.render_eq_of_valid`).
  let renderEq := mkApp4 (mkConst ``CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid)
    lp64 recordE evaluationE (mkConst validName)
  unless (← getEnv).contains renderName do
    -- `sections.render = evaluation.sections.render = text`.
    let type ← mkEq (mkApp render sectionsE) text
    let value := mkAppN (mkConst ``Eq.trans [Level.one])
      #[string, mkApp render sectionsE, mkApp render evaluationSections, text,
        mkAppN (mkConst ``Eq.symm [Level.one])
          #[string, mkApp render evaluationSections, mkApp render sectionsE,
            mkAppN (mkConst ``congrArg [Level.one, Level.one])
              #[sectionsType, string, evaluationSections, sectionsE, render,
                mkConst sectionsEqName]],
        renderEq]
    let kernel ← inKernel <| addTheorem renderName type value
      s!"The sections `{sectionsName}` render to the initialization text of `{recordName}` \
        (`EntryCheck.Render.render_eq_of_valid` on `{validName}` and `{sectionsEqName}`)."
    kernelHeartbeats := kernelHeartbeats.push ("sections_render", kernel.heartbeats)
    push (← StepCost.since mark "sections_render" [renderName] kernel)
    mark ← Mark.now
  -- The interpreter runs the first two tests of `Evaluation.globalsCheck` on the evaluation,
  -- so that a program whose lowered globals repeat a name, or take a name of the CompCert
  -- helpers or of the header, is rejected with the names instead of a kernel type error.
  -- A unit that defines an internal `lean_dec`, which the LP64 header declares external, fails
  -- these tests; the lowering itself adds none. Under `Config.lp64` (the Clight1 header)
  -- its input is the `filtered` input against the header without the declarations that the unit
  -- defines (`Closing.Input.ofDefinedChecks`) when the interpreter's
  -- `Evaluation.definedGlobalsTest` passes on the evaluation; the kernel checks the same test on
  -- the evaluation with its identifiers folded from character lists
  -- (`Evaluation.definedChecks_of_definedGlobalsTest_of_eq`).
  let globalsReason? := globalsRejection? evaluation inline configName
  let filtered := globalsReason?.isSome && !inline &&
    (match Config.lp64.header, EmitC.Program.helperDefinitions Config.lp64.context with
      | .ok header, .ok helpers =>
          Evaluation.definedGlobalsTest Config.lp64.context helpers header evaluation
      | _, _ => false)
  if !filtered then
    if let some reason := globalsReason? then
      reject "K (kernel evaluation)" reason
  let checksName := ns ++ `checks
  -- The tests of `checks` and `ready` run on the evaluation with its identifiers folded from
  -- character lists.
  let (evaluationBits, evaluationBits_eq) ←
    Quote.unquoteSourceIdentifiers (← getConstInfo evaluationName).value!
  let kernel ← inKernel do
    if filtered then
      let value := mkAppN (mkConst ``Evaluation.definedChecks_of_definedGlobalsTest_of_eq)
        #[lp64, facts, recordE, evaluationE, evaluationBits, renderEq, evaluationBits_eq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)]
      addTheorem checksName (← inferType value) value
        s!"The checks of `{evaluationName}` that `evaluate` does not compute, against the header \
          of `{configName}` without the declarations that its lowered definitions define \
          (`Evaluation.DefinedChecks`): its sections render to the initialization text of \
          `{recordName}` (`EntryCheck.Render.render_eq_of_valid`), and, from \
          `Evaluation.definedGlobalsTest`, the names \
          of its lowered globals are distinct, the CompCert helpers and the filtered header \
          define none of them, every direct call to a function whose prototype the lowering \
          drops names one of the assembled definitions, and the lowered definitions define no \
          header declaration outside `Closing.definableHeaderNames`."
    else
      addTheorem checksName (mkApp4 (mkConst ``Evaluation.Checks) lp64 facts recordE evaluationE)
        (mkAppN (mkConst ``Evaluation.checks_of_globalsCheck_of_eq)
          #[lp64, facts, mkConst reservedName, recordE, evaluationE, evaluationBits,
            mkConst reservedEqName, renderEq, evaluationBits_eq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
        s!"The checks of `{evaluationName}` that `evaluate` does not compute: its sections \
          render to the initialization text of `{recordName}` \
          (`EntryCheck.Render.render_eq_of_valid`), and, from \
          `Evaluation.globalsCheck`, the names of its lowered globals are distinct, the \
          CompCert helpers and the header of `{configName}` define none of them, and every \
          direct call to a function whose prototype the lowering drops names one of the \
          assembled definitions."
  kernelHeartbeats := kernelHeartbeats.push ("checks", kernel.heartbeats)
  push (← StepCost.since mark "checks" [checksName] kernel)
  return (evaluation, filtered, evaluationBits, evaluationBits_eq, kernelHeartbeats)

end CertiLean.Tactic.Certify
