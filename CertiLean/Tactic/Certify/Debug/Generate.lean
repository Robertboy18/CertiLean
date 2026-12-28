/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish
public meta import CertiLean.Tactic.Certify.Debug.HeaderGenerate
public import CertiLean.Tactic.Certify.Debug.Endpoint

/-!
# Generating a certificate for debug continuation wrappers

Only calls of the actual two external declarations select a continuation
witness. The full application, body and prototype are independently checked.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Recognize the two host operations followed by a callback. -/
def debugOp? (name : Name) : Option Expr :=
  if name == ``dbgStackTrace then some (mkConst ``Debug.Op.stack)
  else if name == ``dbgSleep then some (mkConst ``Debug.Op.sleep)
  else none

/-- The named operations are outside the standard runtime tables. -/
private def debugOutside : MetaM Expr :=
  withLocalDeclD `op (mkConst ``Debug.Op) fun op =>
    mkLambdaFVars #[op] (.proj ``And 1 (mkApp (mkConst ``Debug.outside) op))

/-- Check every enabled definition against the exact emitted prototype. -/
private def debugLinks (program : Expr) : MetaM Expr := do
  let required := mkApp (mkConst ``Debug.Matches) program
  let some eq ← unfoldDefinition? required | throwError "expected the debug prototype check"
  return mkApp2 (mkConst ``Debug.linked_of_check) program (← Counted.reflProof eq)

/-- Select the stored reader with a verified local timer when the file
reads globals. With no globals, verify all containing programs directly. -/
def checkDebug (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) := do
  let empty := (CountedRoute.readsOf recording ctx.evaluation ctx.members).isEmpty
  let p ← prepare hooks ctx ns recording input (mkConst ``Debug.Op) debugOp?
    (fun need => { need with closures := true }) empty
  let program := mkApp (mkConst ``Closing.Input.program) input
  let defined ← p.addDefined hooks ctx ns
  let layout ← withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun apply => do
    p.addLayout hooks ns #[apply] (mkApp (mkConst ``Debug.table) apply)
      (mkConst ``Debug.operations) (mkConst ``Debug.all) (← debugOutside)
  unless empty do
    return (← checkStaticDebug p hooks ctx ns recording program layout defined
      (← debugLinks program), p)
  let proof := mkAppN (mkConst ``Debug.certify)
    #[input, input, p.file, RunCheck.trueRefl, layout, ← p.internal]
  let (_, proof) ← finishChecks proof
  let proof := mkAppN proof #[defined, CountedRoute.falseE, RunCheck.trueRefl, ← debugLinks program]
  let body ← p.bodiesWithin (← inferType proof).bindingDomain!
  let proof := mkAppN proof #[body, ← p.firstMem, ← mkEqRefl p.file]
  let name := ns ++ `refines
  if let some checked ← thunkProof? p hooks ctx ns recording proof then
    discard <| hooks.addTheorem name (← inferType checked) checked
      "Counted graphs with a checked local continuation for every duration and object world, plus the linked-program result."
  else
    discard <| hooks.addTheorem name (mkApp3 (mkConst ``Debug.ProgramRuns) input p.file input) proof
      "Counted caller graphs in every containing program, with host requests in the wrapper trace and counted closure calls."
  return (mkConst name, p)

/-- Return the audited root independently of its optional startup proof. -/
def addDebug (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr :=
  (·.1) <$> checkDebug hooks ctx ns recording input

end CertiLean.Tactic.Certify.TableRoute
