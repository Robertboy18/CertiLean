/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Verdict.Phases

/-!
# One kernel check of the evaluation per constants and options

`checkOnce name equationName type term doc` evaluates `term` and has the kernel check
`equationName : term = name` (`addValueUsing`), as one step of `checkedOnce`: the evaluation is made once from
the same constants in one call, and quoted once. `checkEvaluation` uses `checkOnceUsing` to propose the
evaluation it already computed. Only the checked equation is reused, so the method of computing a candidate
need not enter the key.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd (addValueUsing evalQuoted evaluateInKernel Evaluation quotation)

/-- Split only a large recording of the pipeline. The size is the count of
shared expression nodes reported by the recording step. -/
private def largePipeline (type term : Expr) : CoreM Bool := do
  unless type.isConstOf ``Evaluation && term.isAppOfArity ``evaluateInKernel 2 do return false
  let .const record _ := term.appArg! | return false
  let some value := (← getConstInfo record).value? | return false
  return (← value.numObjs) ≥ 128 * 1024

/-- Check the proposed result on a cache miss. The phase proof consumes the
same quoted value and proves the same equation as the single check. Its stages are named under
`reported`. -/
private def checkProposed (propose : Expr → MetaM (Except String Expr))
    (name equation reported : Name) (type term : Expr) (doc : String) :
    TermElabM (Nat × Nat) := do
  if ← largePipeline type term then
    let (_, quoted, _) ← quotation type term
    match ← propose quoted with
    | .ok literal => checkPhases term.appFn!.appArg! term.appArg! literal name equation reported doc
    | .error message => throwError "kernel_eval: the computation failed: {message}"
  else
    let (_, heartbeats, milliseconds) ← addValueUsing propose 0 none name equation type term
      (some doc) false quoteEvaluationNames
    return (heartbeats, milliseconds)

/-- Unless the call made this step before (`checkedOnce`), use `propose` to quote the value of `term`, add it
as the noncomputable `name : type` with docstring `doc`, and have the kernel check
`equationName : term = name`, with the source identifiers of the value quoted as constants
(`Quote.quoteSourceIdentifiers`). Return the heartbeats in thousands and the milliseconds of the check, `(0, 0)`
for a reused one. An error of a limit names `reported` (`naming`), and so do the stages of a large evaluation
(`checkPhases`). -/
def checkOnceUsing (propose : Expr → MetaM (Except String Expr))
    (name equationName : Name) (type term : Expr) (doc : String)
    (reported : Name := equationName) :
    TermElabM (Nat × Nat) :=
  checkedOnce (.evaluation name equationName type term doc) (0, 0) <| naming reported <|
    checkProposed propose name equationName reported type term doc

/-- Check the equation once, using the interpreter to propose its value on a cache miss. -/
def checkOnce (name equationName : Name) (type term : Expr) (doc : String) :
    TermElabM (Nat × Nat) :=
  checkOnceUsing evalQuoted name equationName type term doc

end CertiLean.Tactic.Certify
