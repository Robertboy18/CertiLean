/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module


public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public import CertiLean.Tactic.Certify.FloatData.Module

/-!
# Generating a counted proof for callers of `FloatArray.data`

Every call to the projection has a witness at its actual position. All
other calls, including recursive helpers, use the file's standard routes.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Check a caller and all its helper definitions using the counted
binary64 array projection and all the selected header functions. -/
def addFloatData (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr := do
  let op? (n : Name) := if n == ``FloatArray.data then some (mkConst ``Unit.unit) else none
  let p ← prepare hooks ctx ns recording input (mkConst ``Unit)
    op? (fun need => { need with floats := true, drops := true, arrays := true }) false
  let program := mkApp (mkConst ``Closing.Input.program) input
  let table := mkConst ``FloatData.table
  let layout ← p.addSingletonLayout hooks ns table (mkConst ``FloatData.disjoint)
  let bodies ← p.addBodies hooks ns #[] table (mkConst ``FloatData.bindings) (some p.application)
  let defined ← p.addDefined hooks ctx ns
  let entries := mkConst ``FloatData.entries
  let asked ← Answers.appended #[p.targets.askedE, entries]
  withLocalDeclD `gives Answers.typeE fun gives => do
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProof rt gives defined
      let head := mkAppN (mkConst ``FloatData.graphs)
        #[input, p.file, gives, rt.base, RunCheck.trueRefl, input, layout, bodies,
          rt.fact ``RouteRuntime.layers, ← rt.contracts entries, tables, map,
          ← p.firstMem, ← p.lookup]
      let (_, proof) ← finishChecks head
      let body ← mkLambdaFVars #[gives, rt.base, rt.proof] proof
      let name := ns ++ `refines
      discard <| hooks.addTheorem name (← inferType body) body
        "The emitted member runs on arbitrary caller graphs. The array projection returns \
         the actual boxed binary64 words and releases the input after the copy."
      return mkConst name

end CertiLean.Tactic.Certify.TableRoute
