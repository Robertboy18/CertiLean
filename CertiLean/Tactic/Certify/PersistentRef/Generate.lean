/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public import CertiLean.Tactic.Certify.PersistentRef.File
public import CertiLean.Tactic.Certify.PersistentRef.Nested

/-!
# Closing a file over the two persistent-reference operations

Keep ordinary arithmetic header selection. Check every member under the
restricted profile and expose exactly the original runtime premises.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef

/-- The borrowed reference operations have their actual full Lean names. -/
def persistentOp? (name : Name) : Option Expr :=
  if name == ``ST.Prim.Ref.get then some (mkConst ``Op.get)
  else if name == ``ST.Prim.Ref.swap then some (mkConst ``Op.swap)
  else none

/-- The checker dispatches entire families. Keep the seven other
members, including finished task construction, on their original rules. -/
private def referenceOp? (name : Name) : Option Expr := do
  let index := Source.Model.RefOp.all.findIdx (·.name == name)
  guard (index < Source.Model.RefOp.all.length)
  return mkApp4 (mkConst ``List.getD [.zero]) (mkConst ``Source.Model.RefOp)
    (mkConst ``Source.Model.RefOp.all) (toExpr index) (mkConst ``Source.Model.RefOp.get)

/-- Reuse the checked file when adding reference-family witnesses to
a file whose two noninterleaved actions have already been certified. -/
private def referencesFor (p : Prepared) (ctx : Module.Context) : MetaM Prepared := do
  let op := mkConst ``Source.Model.RefOp
  let target? (name : Name) := p.targets.table.targetNames.findIdx? (· == some name)
  let decls := CountedRoute.declarationsOf ctx.evaluation ctx.members
  let bodies ← decls.mapM <| bodyWitness op referenceOp? p.targets.selected.reads target?
  return { p with witnesses := bodies.toArray, opType := op }

/-- Generate and check every selected helper against the real runtime profile. -/
private def persistentBodies (p : Prepared) (hooks : Module.Hooks) (ns : Name) (full : Bool) :
    TermElabM Expr := do
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  withLocalDeclD `gives Answers.typeE fun gives =>
  withLocalDeclD `value valueType fun value =>
  withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun apply =>
    withLocalDecl `target .implicit (mkConst ``Interface) fun rt =>
    withLocalDecl `ghost .implicit (mkConst ``MpzGhost) fun g => do
      let layerType := mkApp4 (mkConst ``RouteLayers) program rt g (toExpr true)
      withLocalDeclD `layers layerType fun layers => do
        let (table, binds, app, keep, args) := if full then
            (mkApp (mkConst ``PersistentRef.Scheduled.family) gives, ``PersistentRef.Scheduled.familyBindings,
              apply, mkConst ``PersistentRef.Scheduled.keep, #[gives, value, apply])
          else (mkConst ``table, ``PersistentRef.bindings, p.application, mkConst ``PersistentRef.keep, #[value])
        let type := mkAppN (mkConst ``CheckedTable.File.SelectedBodies)
          #[p.first, p.opType, rt, g, p.file, table,
            mkApp (mkConst binds) program, value, app, RunCheck.trueRefl,
            layers, keep]
        let (predicate, facts) ← p.bodyProofsAt type rt
        let binders := args ++ #[rt, g, layers]
        let proof ← Prepared.publishGroups hooks ns binders predicate facts
        let name := ns ++ if full then `scheduledBodies else `bodies
        discard <| hooks.addTheorem name (← mkForallFVars binders type)
          (← mkLambdaFVars binders proof)
          "The original helper bodies and persistent reference calls pass their checks."
        return mkConst name

/-- Check the entry, helpers, tables and layout once for both proofs. -/
private def prepareReferences (full : Bool) (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recorded : Recording) (input : Expr) : TermElabM (Prepared × Expr × Expr) := do
  CountedRoute.addAliases hooks ns ctx.f input
  let (op, build) := if full then (mkConst ``Source.Model.RefOp, referenceOp?)
    else (mkConst ``Op, persistentOp?)
  let p ← prepare hooks ctx ns recorded input op build
    (fun need => { need with drops := true, tasks := true, cells := true }) false
  let plain := { p with opType := mkConst ``Empty }
  let layout ← plain.addLayout hooks ns #[] (mkConst ``PersistentRef.disjoint)
    (← mkListLit plain.opType []) (mkConst ``PersistentRef.complete) (mkConst ``PersistentRef.outside)
  return (p, layout, ← p.addDefined hooks ctx ns)

/-- Certify the recorded reader and its actual arithmetic helpers. The returned proof
quantifies over the caller runtime, code pointers and installed cell values. -/
def addPersistentReader (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recorded : Recording) (input : Expr) : TermElabM (Prepared × Expr) := do
  let (p, layout, defined) ← prepareReferences false hooks ctx ns recorded input
  let bodies ← persistentBodies p hooks ns false
  let program := mkApp (mkConst ``Closing.Input.program) input
  withLocalDeclD `gives Answers.typeE fun gives => do
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    Answers.withRuntime program externs p.targets.askedE fun rt => do
      let (_, map) ← p.headerProofFor .headers rt gives defined
      let maps ← mkLambdaFVars #[gives, rt.base, rt.proof] map
      let file := #[input, p.file, input, p.targets.askedE]
      let (_, head) ← finishChecks <| mkAppN (mkConst ``PersistentRef.Verified.mk) file
      let proof := mkAppN head #[layout, bodies, defined,
        maps, ← p.firstMem, ← p.lookup]
      let checked := ns ++ `verified
      discard <| hooks.addTheorem checked (mkAppN (mkConst ``PersistentRef.Verified) file) proof
        "All persistent reference calls have their original ABI and every helper preserves stored slots."
      let runs ← mkAppM ``PersistentRef.Verified.runs #[mkConst checked]
      let name := ns ++ `runs
      discard <| hooks.addTheorem name (← inferType runs) runs
        "Every typed returning reader call has a matching C run at the warm slots and actual code pointers."
      return (p, mkConst name)

/-- Certify every call in the complete table union. When the direct
proof already passed, use its declarations and layout without rechecking
the translation unit or emitting any new program definitions. -/
def addScheduledReader (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recorded : Recording) (input : Expr) (previous : Option Prepared) :
    TermElabM (Prepared × Expr) := do
  let (p, layout, defined) ← match previous with
    | some p => do
      pure (← referencesFor p ctx, mkConst (ns ++ `layout), mkConst (ns ++ `tables_defined))
    | none => prepareReferences true hooks ctx ns recorded input
  let bodies ← persistentBodies p hooks ns true
  let program := mkApp (mkConst ``Closing.Input.program) input
  withLocalDeclD `gives Answers.typeE fun gives => do
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    Answers.withRuntime program externs p.targets.askedE fun rt => do
      let (tables, map) ← p.headerProofFor .headers rt gives defined
      let maps ← mkLambdaFVars #[gives, rt.base, rt.proof] (← mkAppM ``And.intro #[tables, map])
      let file := #[input, p.file, p.targets.askedE]
      let (_, head) ← finishChecks <| mkAppN (mkConst ``PersistentRef.Scheduled.Valid.mk) file
      let proof := mkAppN head #[layout, bodies, defined, maps, ← p.firstMem, ← p.lookup]
      let checked := ns ++ `scheduled
      discard <| hooks.addTheorem checked (mkAppN (mkConst ``PersistentRef.Scheduled.Valid) file) proof
        "The complete runtime and additional scheduled reference actions pass every declaration, \
         body and layout check at this file."
      return (p, mkConst checked)

end CertiLean.Tactic.Certify.TableRoute
