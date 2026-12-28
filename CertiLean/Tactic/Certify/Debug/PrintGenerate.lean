/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish
public import CertiLean.Tactic.Certify.Debug.PrintEndpoint

/-!
# Checking a wrapper that calls `dbgTrace`

The wrapper needs the release and string-write invariants of its stderr
implementation. Both translation units must use the same configuration.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Select the actual external function whose implementation calls stderr. -/
def traceOp? (name : Name) : Option Expr :=
  if name == ``dbgTrace then some (mkConst ``Unit.unit) else none

/-- Check all recorded calls with the writer and continuation relations
abstract. The final theorem specializes both to the linked program. -/
def addTrace (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr := do
  let op := mkConst ``Unit
  let unit := mkConst ``Unit.unit
  let p ← prepare hooks ctx ns recording input op traceOp?
    (fun need => { need with
      drops := true, closures := true, arrays := true
      stringWrites := true }) true
  let defined ← p.addDefined hooks ctx ns
  let layout ← withLocalDeclD `writer (mkConst ``Debug.Print.Writer) fun writer =>
    withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun apply => do
      let table := mkApp2 (mkConst ``Debug.Print.table) writer apply
      let all := mkLambda `op .default op <| mkApp3 (mkConst ``List.Mem.head [0])
        op unit (← mkListLit op [])
      let outside := mkLambda `op .default op <| .proj ``And 1 (mkConst ``Debug.Print.outside)
      p.addLayout hooks ns #[writer, apply] table (← mkListLit op [unit]) all outside
  let (_, proof) ← finishChecks <| mkAppN (mkConst ``Debug.Print.certify)
    #[input, input, p.file, RunCheck.trueRefl, layout, ← p.internal]
  let (type, proof) ← finishChecks <| mkAppN proof #[defined, CountedRoute.falseE, RunCheck.trueRefl]
  let proof := mkApp2 proof (← p.bodiesWithin type.bindingDomain!) (← p.firstMem)
  let name := ns ++ `refines
  discard <| hooks.addTheorem name (mkApp3 (mkConst ``Debug.Print.ProgramRuns) input p.file input)
    proof "The linked stderr implementation returns and releases its IO result before the continuation."
  return mkConst name

end CertiLean.Tactic.Certify.TableRoute
