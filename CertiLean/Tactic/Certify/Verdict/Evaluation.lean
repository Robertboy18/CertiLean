/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Reuse
public import CertiLean.Tactic.Certify.Verdict.Routes

/-!
# Step K of the certification decision

`checkEvaluation` is the kernel evaluation of a recording: the constants `evaluation`, `valid`, `sections`,
`sections_render` and `checks` under `f.certified`, with the kernel cost of each. The routes
(`Tactic.Certify.Verdict`) and the closed execution of `Tactic.Decide` run it. It is meta code and states no
theorem itself.
-/

public meta section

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

/-- The theorem in which the kernel evaluated the pipeline on the recording of the certificate `ns`, under
`Config.lp64`. No report names it. -/
private def checkedEquation (ns : Name) : Name := ns ++ `evaluation_eq ++ `_proof_1

/-- A second module can give the same recording a new name, for example
when extending its world with the functions held in closed terms. Reuse
the checked equation (`checkedEquation`) only for a literal alias.
Both the new definition and the equation at its new name go through the
kernel. The remaining checks still run on the new module. -/
private def aliasedEvaluation? (ns : Name) (doc : String) : MetaM (Option KernelCost) := do
  let env ← getEnv
  let record := ns ++ `record
  let some (.defnInfo aliasInfo) := env.find? record | return none
  let .const original [] := aliasInfo.value | return none
  let source := original.modifyBase Name.getPrefix
  unless source ++ `record == original do return none
  let proof := checkedEquation source
  let some (.thmInfo checked) := env.find? proof | return none
  let some (_, lhs, rhs) := checked.type.eq? | return none
  let evaluateAt := mkApp (mkConst ``evaluateInKernel) (mkConst ``Config.lp64)
  let value := source ++ `evaluation
  unless lhs == mkApp evaluateAt (mkConst original) && rhs.isAppOfArity ``Except.ok 3 &&
      rhs.appArg! == mkConst value do return none
  let some (.defnInfo result) := env.find? value | return none
  let name := ns ++ `evaluation
  addDefinition name (mkConst ``Evaluation) result.value doc
  let goal ← mkEq (mkApp evaluateAt (mkConst record)) (mkApp rhs.appFn! (mkConst name))
  return some (← addTheorem (checkedEquation ns) goal (mkConst proof)
    s!"The checked equation `{proof}` on the same recording under its new name.")

/-- Check the configuration-independent part of the translation. The CLI
can evaluate this equation as its own step for a large call graph. A later
use still needs identical constants, options and term in `checkedOnce`. -/
def checkPipeline (ns : Name) (compiled : Except Evaluation.Error Evaluation) :
    TermElabM KernelCost := do
  let recordName := ns ++ `record
  let recordE := mkConst recordName
  let evaluationName := ns ++ `evaluation
  let equationName := ns ++ `evaluation_eq
  let checkedName := checkedEquation ns
  -- Selection has already run the pipeline. Quote its result only on a cache miss.
  -- On failure keep the interpreter's diagnostic for the recorded term.
  -- The form of the kernel has no code, so the interpreter evaluates `evaluate`.
  let shared := mkConst ``Config.lp64
  let propose : Expr → MetaM (Except String Expr) := fun _ => do
    if let .ok e := compiled then return .ok (toExpr e)
    let (_, quoted, _) ← quotation (mkConst ``Evaluation) (mkApp2 (mkConst ``evaluate) shared recordE)
    evalQuoted quoted
  let doc := s!"The evaluation of the pipeline on `{recordName}`, checked by the kernel (`{equationName}`)."
  if let some cost ← aliasedEvaluation? ns doc then return cost
  let (heartbeats, milliseconds) ← checkOnceUsing propose evaluationName checkedName
    (mkConst ``Evaluation) (mkApp2 (mkConst ``evaluateInKernel) shared recordE) doc
    (reported := equationName)
  return { heartbeats, milliseconds }

/-- K. Check the recording, rendering, global names and resolved calls before building a
`Closing.Input`. Both the general routes and closed execution use these same kernel checks.
The kernel evaluates the pipeline under `Config.lp64` (`evaluation_eq._proof_1`), once per recording,
constants and options (`checkOnceUsing`), in the cheaper form `evaluateInKernel`. `evaluation_eq` is that
equation for `evaluate` (`evaluate_of_inKernel`) under the configuration of the decision, which has the same
lowering context (`evaluate_of_context`). So a decision that tries the other configuration, or adds the
claims of a second decision beside its own (`graft`), has the kernel evaluate nothing again. -/
def checkEvaluation (spent : IO.Ref (Nat × Array StepCost)) (_f ns : Name) (inline : Bool)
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
  let equationName := ns ++ `evaluation_eq
  let checkedName := checkedEquation ns
  let inKernel {α : Type} (action : TermElabM α) : DecisionM α :=
    tryCatchThe Rejection (inPhase "K (kernel evaluation)"
        (withOptions (maxRecDepth.set · recordingRecDepth) action)) fun rejection =>
      match prior? with
      | some reason => do
        noteDropped (ns.str "evaluation in the kernel") rejection.summary
        throwThe Rejection { phase := "G (residual)", reason, timedOut := rejection.timedOut }
      | none => throwThe Rejection rejection
  let mut kernelHeartbeats : Array (String × Nat) := #[]
  let mut mark ← Mark.now
  let shared := mkConst ``Config.lp64
  let kernel : KernelCost ← inKernel do
    let checked ← checkPipeline ns compiled
    let same ← mkEqRefl (mkApp (mkConst ``Config.context) lp64)
    let proof := mkApp6 (mkConst ``evaluate_of_context) lp64 shared recordE evaluationE same
      (mkApp4 (mkConst ``evaluate_of_inKernel) shared recordE evaluationE (mkConst checkedName))
    let cost ← addTheorem equationName (← inferType proof) proof
      s!"`{evaluationName}` is the evaluation of the pipeline under `{configName}` on `{recordName}`: \
        the kernel evaluated it in `{checkedName}`, in the form `evaluateInKernel` and under a \
        configuration with the same lowering context (`evaluate_of_context`)."
    return ⟨checked.heartbeats + cost.heartbeats, checked.milliseconds + cost.milliseconds⟩
  kernelHeartbeats := kernelHeartbeats.push ("evaluation_eq", kernel.heartbeats)
  push (← StepCost.since mark "evaluation_eq"
    (evaluationName :: checkedName :: equationName :: (← evaluationPartNames equationName)) kernel)
  mark ← Mark.now
  let validName := ns ++ `valid
  let kernel ← inKernel <|
    addTheorem validName (mkApp3 (mkConst ``Evaluation.Valid) lp64 recordE evaluationE)
      (mkApp4 (mkConst ``evaluate_valid) lp64 recordE evaluationE
        (mkConst equationName))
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
  let renderName := sectionsName.modifyBase Name.getPrefix ++ `sections_render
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
  -- the evaluation with its identifiers given by their digits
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
  -- Filtered headers and the downstream readiness rules can use folded identifiers.
  -- Standard headers already resolve every omitted prototype, so the common check
  -- needs only the names of the original evaluation and no body conversion.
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
      -- The declarations keep their original bodies. The proofs of the numbers of
      -- their names check both projections in the kernel.
      let (strings, stringsEq) := Quote.numbersProof (evaluation.lowered.stringGlobals.map (·.1))
      let (numbers, numbersEq) := Quote.numbersProof (evaluation.lowered.definitions.map (·.1))
      let (index, complete, covered) := if inline then
          (``lp64InlineClosureReservedIndex, ``lp64InlineClosureReservedIndex_complete,
            ``Evaluation.lp64InlineClosureCovers)
        else (``lp64ReservedIndex, ``lp64ReservedIndex_complete, ``Evaluation.lp64Covers)
      addTheorem checksName (mkApp4 (mkConst ``Evaluation.Checks) lp64 facts recordE evaluationE)
        (mkAppN (mkConst ``Evaluation.checks_of_globalNumbers)
          #[lp64, facts, mkConst reservedName, mkConst index, recordE, evaluationE, strings, numbers,
            mkConst reservedEqName, mkConst complete, renderEq, mkConst covered, stringsEq, numbersEq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
        s!"The checks of `{evaluationName}` that `evaluate` does not compute: its sections \
          render to the initialization text of `{recordName}` \
          (`EntryCheck.Render.render_eq_of_valid`), and, from \
          `Evaluation.checks_of_globalNumbers`, the names of its lowered globals are distinct, the \
          CompCert helpers and the header of `{configName}` define none of them, and every \
          direct call to a function whose prototype the lowering drops names one of the \
          assembled definitions."
  kernelHeartbeats := kernelHeartbeats.push ("checks", kernel.heartbeats)
  push (← StepCost.since mark "checks" [checksName] kernel)
  return (evaluation, filtered, evaluationBits, evaluationBits_eq, kernelHeartbeats)

end CertiLean.Tactic.Certify
