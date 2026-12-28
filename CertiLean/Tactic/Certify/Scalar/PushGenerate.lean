/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.Scalar.PushEndpoint

/-!
# Generate certificates for scalar array writes

Use the same checked module for the root and for each recursive call.
The program lookup, the use of stored values and the array
writer flags are equalities checked by the kernel.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Check a file with arbitrary recursive uses of binary64 array push.
The root and its helpers are selected from the recorded declarations. -/
def checkScalarPush (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) := do
  let op? (n : Name) := if n == ``FloatArray.push then some (mkConst ``Unit.unit) else none
  let p ← prepare hooks ctx ns recording input (mkConst ``Unit)
    op? (fun need => {need with floats := true}) true
  let table := mkConst ``ScalarPush.floatTable
  let layout ← p.addSingletonLayout hooks ns table (mkConst ``ScalarPush.distinct)
  let bodies ← p.addBodies hooks ns #[] table (mkConst ``ScalarPush.bindings)
  let empty := (CountedRoute.readsOf recording ctx.evaluation ctx.members).isEmpty
  let rule := if empty then ``ScalarPush.graphsOfFile else ``ScalarPush.warmGraphs
  let head := mkAppN (mkConst rule)
    #[input, p.file, input, RunCheck.trueRefl, layout, bodies, ← p.internal, ← p.firstMem]
  let (type, proof) ← finishChecks head
  let name := ns ++ `refines
  let summary := if empty then
      "Construct each argument graph over the empty initial world and check every scalar array write."
    else
      "Check each caller graph over an initialized heap with the recorded layout and buffer ownership."
  discard <| hooks.addTheorem name type proof summary
  return (mkConst name, {p with replayOrdered := ``CertiLean.EndToEnd.CheckedStartup.replay})

/-- Apply the checked array writer after running the assignments and
once initializers of the file. -/
def scalarWriterStep (p : Prepared) (ns : Name) (_init more ids : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``ScalarPush.WarmGraphs.afterTied)
    #[p.first, p.file, p.first, mkConst (ns ++ `refines), more, ids, ← p.coversFile more]

end CertiLean.Tactic.Certify.TableRoute
