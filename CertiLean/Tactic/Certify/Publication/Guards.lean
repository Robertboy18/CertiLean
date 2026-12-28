/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.Supplier
public meta import Lean.Meta.Basic

/-! # Arithmetic decisions in a symbolic replay

Each accepted decision produces a proof. The kernel checks the resulting
chain of congruences against the execution of the recorded code.
-/

namespace CertiLean.Tactic.Certify.Publication

open Lean Lean.Meta CertiLean.EndToEnd

/-- Follow the positive branch of a reflected decision at a proved proposition. -/
public theorem reflected (α : Type) (p : Prop) (neg : ¬p → α) (pos : p → α)
    (b : Bool) (ok : b.Reflects p) (h : p) :
    Bool.rec (motive := fun x => x.Reflects p → α) neg pos b ok = pos h := by
  cases b
  · exact False.elim (ok h)
  · rfl

public meta section

/-- Reduce only far enough to see the next constructor or blocked recursor. -/
private def red (x : Expr) : MetaM Expr := do
  let .ok y := Kernel.whnf (← getEnv) (← getLCtx) x | throwError "kernel whnf"
  return y

/-- Only use a local upper bound when the kernel recognizes the
arithmetic expression that the source primitive tested. -/
private def checkFacts (arg : Expr) : MetaM (Expr × Expr) := do
  unless arg.isAppOfArity ``Decidable.decide 2 do throwError "not a decision"
  let prop := arg.getArg! 0
  for d in (← getLCtx) do
    let ty ← instantiateMVars d.type
    if !ty.consumeMData.isAppOfArity ``LT.lt 4 then continue
    if Kernel.isDefEqGuarded (← getEnv) (← getLCtx) prop ty then
      return (prop, d.toExpr)
  throwError "no matching upper bound"

/-- Find the next blocked decision under the projections and recursors
of the replay. Transport the one rewrite back by congruence. -/
private partial def nextGuard (x : Expr) : MetaM (Expr × Expr) := withIncRecDepth do
  let y ← red x
  if let .proj name i obj := y.getAppFn then
    let (z, h) ← nextGuard obj
    let α ← inferType obj
    let β ← inferType x
    let fn := mkLambda `v .default α (mkAppN (.proj name i (.bvar 0)) y.getAppArgs)
    let tail := mkAppN (.proj name i z) y.getAppArgs
    let p := mkApp6 (mkConst ``congrArg [.succ .zero,.succ .zero]) α β obj z fn h
    return (tail,p)
  let some n := y.getAppFn.constName? | throwError "missing head"
  let .recInfo recInfo ← getConstInfo n | throwError "unexpected constant {n} at the arithmetic guard"
  let idx := recInfo.getMajorIdx
  let args := y.getAppArgs
  let some a := args[idx]? | throwError "partial recursor at the arithmetic guard"
  if n == ``Bool.rec then
    unless args.size == 5 do throwError "unexpected decision shape"
    let (prop, h) ← checkFacts a
    let proof := mkApp7 (mkConst ``reflected) (← inferType x) prop args[1]! args[2]! a args[4]! h
    return (mkApp args[2]! h, proof)
  let (a', proof) ← nextGuard a
  -- An accepted primitive may still have a guard inside the result pair.
  let finishPair := fun (a' proof : Expr) => do
    if a.isAppOf ``CertiLean.Source.Model.prim? then
      let done ← red a'
      if done.isAppOf ``Option.some then
        let pair := done.appArg!
        let pairBody ← red pair
        if !pairBody.isAppOf ``Prod.mk then
          let (z, p) ← nextGuard pair
          let fn := done.appFn!
          let n := mkApp fn z
          let aTy ← inferType a
          let eq := mkApp6 (mkConst ``congrArg [.succ .zero,.succ .zero]) (← inferType pair) aTy pair z fn p
          return (n, mkApp6 (mkConst ``Eq.trans [.succ .zero]) aTy a a' n proof eq)
    pure (a', proof)
  let (a', proof) ← finishPair a' proof
  let α ← inferType a
  let β ← inferType x
  let fn := mkLambda `v .default α (mkAppN y.getAppFn (args.set! idx (.bvar 0)))
  let next := mkAppN y.getAppFn (args.set! idx a')
  let lifted := mkApp6 (mkConst ``congrArg [.succ .zero,.succ .zero]) α β a a' fn proof
  -- The source assignment can use the general settle theorem before
  -- arithmetic on the next instruction is definitionally reducible.
  if n == ``Option.rec && a.isAppOf ``CellReplay.assignAt then
    let done ← red a'
    if done.isAppOf ``Option.some then
      let pair ← red done.appArg!
      let branch := mkApp args[3]! pair
      let plain ← withCanUnfoldPred (fun _ ci => pure (ci.name != ``CellReplay.settle)) (whnf branch)
      if plain.isAppOfArity ``CellReplay.settle 3 then
        let eq := mkAppN (mkConst ``CellReplay.settle_eq) plain.getAppArgs
        let tail := mkApp plain.appArg! (plain.getArg! 1)
        let h := mkApp6 (mkConst ``Eq.trans [.succ .zero]) β x next tail lifted eq
        return (tail, h)
  return (next, lifted)


/-- Check the replay all the way to the expected return and heap
observations. Nothing is published if a decision is unsupported. -/
def successProof (file : Expr) : MetaM Expr := do
  let type := mkApp (mkConst ``IOPublication.Supplier.SuccessCheck) file
  forallTelescopeReducing type fun xs body => do
    let some (ty, lhs, rhs) := body.eq? | throwError "expected a replay equation"
    let mut x := lhs
    let mut pf ← mkEqRefl lhs
    for _ in [:64] do
      Core.checkSystem "byte supplier replay"
      let y ← red x
      if y.isAppOf ``Option.some then
        unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) y rhs do
          throwError "unexpected supplier result"
        return ← mkLambdaFVars xs pf
      let (z, proof) ← nextGuard x
      pf := mkApp6 (mkConst ``Eq.trans [.succ .zero]) ty lhs x z pf proof
      x := z
    throwError "more than 64 steps in a supplier replay"

end

end CertiLean.Tactic.Certify.Publication
