/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish

/-!
# Initializers of calls checked by a table

The reader and every initializer share their checked entries, selected
symbols and C program. The postcondition must follow from the heap and
slots left by the stores.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd

/-- Share the recorded entries, declarations and table expressions across
readers of the completed startup or of the final publication. -/
def Prepared.startupWith (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (recording : Recording) (consume : CountedRoute.Consumption)
    (atCodes? : Option (Expr → Expr → MetaM Expr) := none) :
    TermElabM Unit := do
  let some first := p.members[0]? | throwError "the table has no reader"
  let inputs := p.members.toList.map (·.input)
  let membersE ← mkListLit (mkConst ``Closing.Input) inputs
  let idsE := (← ContractModule.headerRuntime p.targets.selected.plan.programE)[1]!
  CountedRoute.startup hooks ctx recording p.first {
    ns, selection := p.targets.selected.selection, first, inputs, membersE, idsE
    staticsE := p.targets.table.staticsE, cellsE := p.targets.table.cellsE
    askedE := ← Answers.appended #[], consume, adjust := p.adjust,
    replayOrdered := p.replayOrdered, atCodes? }

/-- Check the initializer sequence and then use its filled cells in the
table reader. Require the source replay before publishing the claim. -/
def Prepared.startup (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (recording : Recording) (step : Expr → Expr → Expr → MetaM Expr)
    (atCodes? : Option (Expr → Expr → MetaM Expr) := none) :
    TermElabM Unit :=
  p.startupWith hooks ctx ns recording (.checked step) atCodes?

end CertiLean.Tactic.Certify.TableRoute
