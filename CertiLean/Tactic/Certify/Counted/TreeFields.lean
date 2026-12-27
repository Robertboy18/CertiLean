/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.HeaderCountedShapedNonTail
public import CertiLean.EndToEnd.Body.Search
public import CertiLean.Tactic.Certify.Route.TreeFields

/-! # Replaying recursive comparison checks with arbitrary layouts -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap

/-- Reconstruct the conjunctions of a module check with a free layout
list. Each blocked leaf is checked by the kernel against its original
expression. No reduced code or run-time context goes into the proof. -/
private partial def treeCheck (ls leaf t : Expr) : MetaM Expr := do
  let r ← Body.kernelWhnf t
  if r.isConstOf ``Bool.true then return ← mkEqRefl (mkConst ``Bool.true)
  let a := r.getAppArgs
  if r.isAppOfArity ``Bool.rec 4 && a[1]!.isConstOf ``Bool.false then
    return ← mkAppM ``EntrySwitch.both #[← treeCheck ls leaf a[3]!, ← treeCheck ls leaf a[2]!]
  if r.isAppOfArity ``Option.rec 5 && a[4]!.isAppOfArity ``fieldShape 2 then
    let v ← Body.kernelWhnf a[4]!.appFn!.appArg!
    unless v.isAppOf ``Option.some do throwError "untracked field"
    let (``ObjectShape.treeAt, #[es, tag]) := (← Body.kernelWhnf v.appArg!).getAppFnArgs
      | throwError "expected a recursive field"
    let (``EntrySwitch.moreRows, #[rows, _]) := es.getAppFnArgs
      | throwError "expected the extended layouts"
    return mkApp5 (mkConst ``EntrySwitch.field) rows ls tag a[4]!.appArg!
      (← mkEqRefl (mkConst ``Bool.true))
  return leaf

/-- Recheck a module at arbitrary field counts, preserving its recursive
projections and the complete original body and call table. -/
def treeProof (ns : Name) (original proof shapes body : Expr) : MetaM Expr := do
  let a := proof.getAppArgs
  let layout := mkConst ``ConstructorLayout
  let uniform ← withLocalDeclD `ls (mkApp (mkConst ``List [0]) layout) fun ls => do
    let flex := mkApp2 (mkConst ``EntrySwitch.flexible) (mkConst (ns ++ `shapes)) ls
    let sig := a[9]!.replace fun e => if e.isConstOf (ns ++ `shapes) then some flex else none
    let fields := a.set! 9 sig
    let headProof := mkAppN proof.getAppFn (fields.extract 0 10)
    let .forallE _ eq _ _ ← inferType headProof | throwError "expected the module check"
    let leaf ← if let some row := shapes.find? (·.isAppOfArity ``ObjectShape.treeAt 2) then do
        let more := mkApp2 (mkConst ``EntrySwitch.moreRows) row.appFn!.appArg! ls
        mkAppM ``EntrySwitch.rowsRefl #[more]
      else do
        let some row := shapes.find? (·.isAppOfArity ``ObjectShape.tree 2)
          | throwError "no tree"
        let extended ← mkAppM ``List.append #[ls, row.appFn!.appArg!]
        mkAppM ``EntrySwitch.layoutRefl #[extended]
    let check ← treeCheck ls leaf eq.appFn!.appArg!
    mkLambdaFVars #[ls] (mkAppN proof.getAppFn ((fields.set! 10 check).set! 16 body))
  let t := original.getAppArgs
  let runs := mkAppN (mkConst ``EntrySwitch.treeFields)
    #[t[0]!, mkConst (ns ++ `shapes), t[5]!, t[6]!, t[7]!, uniform]
  let pre := (← inferType runs).getAppArgs[8]!
  mkExpectedTypeHint runs (mkAppN original.getAppFn (t.set! 8 pre))

end CertiLean.Tactic.Certify
