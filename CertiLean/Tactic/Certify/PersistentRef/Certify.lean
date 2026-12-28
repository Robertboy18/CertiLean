/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.PersistentRef.Generate
public meta import CertiLean.Tactic.Certify.LiveRoot.Access
public meta import CertiLean.Tactic.Certify.PersistentRef.Installation
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.PersistentRef.Nested

/-! # Checked direct and scheduled access to a supplied persistent reference

Generate supplementary readers at the original registered slot. All helper
bodies and storage switches must pass the persistent-reference profile.
Retain the ordinary proof and its distinct scheduled reference relation.
-/

public meta section

namespace CertiLean.Tactic.Certify.PersistentRef

open Lean Meta Elab CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Restrict the actual initialized heap to the reader's checked layout
and apply the verified file at the program code map. -/
private def readerLayout (p : TableRoute.Prepared) (more : Option Expr) :
    MetaM (Expr × Expr) := do
  let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
  let flags := mkApp (mkConst ``RouteConfig.toRouteNeeds) need
  let (layout, le) ← match more with
    | some config => do
      let ext ← p.coversFile config
      pure (mkApp (mkConst ``RouteConfig.toRouteNeeds) config,
        mkApp3 (mkConst ``RouteConfig.Extends.toExtends) config need ext)
    | none => pure (mkConst ``RouteNeeds.all, mkApp (mkConst ``RouteNeeds.all_extends) flags)
  return (layout, le)

/-- Apply the first-order proof at the ordinary reader's code map. -/
private def readerStep (p : TableRoute.Prepared) (runs codes : Expr) (more : Option Expr) :
    MetaM Expr := do
  let (layout, le) ← readerLayout p more
  let base := mkApp (mkConst ``accessBase) (← Answers.runtime).base
  let member (field : Name) := mkApp (mkConst field) p.first
  return mkAppN (mkConst ``graphs)
    #[p.first, p.file, layout, codes, base, member ``Closing.Input.function,
      member ``Closing.Input.declaration, member ``Closing.Input.code, le,
      ← mkEqRefl (toExpr false), mkApp (← Answers.constE runs.constName!) codes]

/-- Check each partially applied member against this file's targets.
Keep the exact list from the original reader, including its order. -/
private def builtAt (p : TableRoute.Prepared) (codes built : Expr) : MetaM (Expr × Expr) := do
  unless codes.isAppOfArity ``codePointerMap 3 do throwError "expected the program code map"
  let program := codes.getArg! 0
  let context := codes.getArg! 1
  let pointers := mkAppN (mkConst ``codePointers_codePointerMap) codes.getAppArgs
  let names ← (← Body.listElements built).toList.mapM fun e => do
    let some n := e.name? | throwError "expected a literal member name"
    return n
  let ty ← withLocalDeclD `codes (← inferType codes) fun c =>
    withLocalDeclD `pointers (mkApp3 (mkConst ``CodePointers) program context c) fun h => do
      let result := mkAppN (mkConst ``Closing.BuiltCode)
        #[program, mkConst ``Interface.empty, p.targets.functionsE,
          p.targets.selected.plan.declarationsE, c, built]
      mkForallFVars #[c, h] result
  let proof ← CountedRoute.builtCode ty names p.members.toList p.targets.targetsE
  return (pointers, mkApp2 proof codes pointers)

/-- Carry the checked scheduling policy from the runtime binder into
both the source relation and the target contracts. -/
private def scheduledStep (p : TableRoute.Prepared) (valid post codes : Expr)
    (more : Option Expr) : MetaM Expr := do
  let (layout, le) ← readerLayout p more
  let rt ← Answers.runtime
  let ready ← rt.asking rt.externs p.targets.askedE
  let args := #[p.first, p.file, ← Answers.current, codes, p.targets.askedE, rt.base]
  if post.isAppOfArity ``AfterCells.graphs 8 then
    return mkAppN (mkConst ``Scheduled.Valid.direct)
      (args ++ #[layout, valid, ready, CountedRoute.falseE, le])
  unless post.isAppOfArity ``AfterCells.closureGraphs 16 do throwError "unknown reader postcondition"
  let built := post.getArg! 9
  let (pointers, proof) ← builtAt p codes built
  return mkAppN (mkConst ``Scheduled.Valid.nested)
    (args ++ #[built, layout, valid, ready, RunCheck.trueRefl, le, pointers, proof])

/-- Use only a graph exposing an actual reference access and a checked
installation. The installation proof is replayed with stronger slot facts. -/
private def candidate (ns : Name) : MetaM (Option (Name × Expr)) := do
  let env ← getEnv
  let some graph := [ns ++ `refines_defined_graph, ns ++ `refines_imported_graph].find? env.contains
    | return none
  let some (.thmInfo thm) := env.find? graph | return none
  let claim := thm.type.getForallBody.consumeMData
  unless claim.isApp && claim.appFn!.isApp && claim.appFn!.appArg!.isConstOf ``Bool.true do
    return none
  return some (graph, claim.appArg!)

/-- The two optional proofs are checked and audited independently.
A failure in either one leaves every successful earlier proof intact. -/
def certify (hooks : Module.Hooks) (optional : String → TermElabM Unit → TermElabM Unit)
    (ctx : Module.Context) (ns : Name) (recording : Recording) (input : Expr) : TermElabM Unit := do
  unless LiveRoot.directAccess (CountedRoute.declarationsOf ctx.evaluation ctx.members) do return
  let saved ← IO.mkRef (none : Option TableRoute.Prepared)
  let reader := ns ++ `persistent
  let publish (graph name : Name) (step : Expr → Option Expr → MetaM Expr) (doc : String) :=
    Answers.scopeOf graph do
      let (type, proof) ← installReader graph step
      let (type, proof) ← Answers.closed false type proof
      discard <| hooks.addTheorem (ns ++ name) type proof doc
  optional "persistent reference graph" do
    let some (graph, post) ← candidate ns | return
    unless post.isAppOfArity ``AfterCells.graphs 8 do return
    let (p, runs) ← TableRoute.addPersistentReader hooks ctx reader recording input
    publish graph `refines_persistent_graph (readerStep p runs)
      "After checked startup, every returning noninterleaved access to the installed \
       persistent reference runs at the original code map. The value slot is writable."
    saved.set (some p)
  optional "scheduled reference graph" do
    let some (graph, post) ← candidate ns | return
    let previous ← if (← getEnv).contains (ns ++ `refines_persistent_graph)
      then saved.get else pure none
    let (p, valid) ← TableRoute.addScheduledReader hooks ctx reader recording input previous
    publish graph `refines_scheduled_graph (scheduledStep p valid post)
      "Every ordinary runtime call remains available after startup, including all permitted \
       interleavings. The proof also covers scheduled accesses to persistent references."

end CertiLean.Tactic.Certify.PersistentRef
