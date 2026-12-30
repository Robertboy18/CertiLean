/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import Init.Data.String.Lemmas.Iterate
public meta import Lean.Meta.AppBuilder
public meta import Lean.Util.ReplaceExpr

/-! # Replaying an initializer that reads an opaque Boolean

A platform query may stay stuck even when the replay and the source use
exactly the same test. Expose one query, prove the equation for both
answers and eliminate the split. Repeated reads use the same equality.
No value from the machine running the checker enters the proof.
-/

namespace CertiLean.Tactic.Certify.Observation

/-- Replace the character iterator by ordinary list indexing at every
position. This avoids reducing a termination test by classical choice. -/
public theorem charsRead : (fun (n : Nat) (s : String) => s.chars.atIdxSlow? n) =
    fun n s => s.toList[n]? := by
  funext n s
  rw [← Std.Iter.getElem?_toList_eq_atIdxSlow?, String.toList_chars]

public meta section

open Lean Meta

private abbrev Bodies := Std.HashMap Name (Option (List Name × Expr))

/-- Substitute only constants that actually reach the observation. -/
private def expand (bodies : Bodies) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => do
      let some (params, val) ← bodies[n]? | none
      if params.isEmpty then return val
      return val.instantiateLevelParams params us
    | _ => none

/-- Remember negative results as well. A shared dependency is visited once. -/
private partial def specialize (env : Environment) (n : Name) : StateM Bodies Unit := do
  if (← get).contains n then return
  modify (·.insert n none)
  let some (.defnInfo d) := env.find? n | return
  let used := d.value.getUsedConstants
  for k in used do specialize env k
  let m ← get
  if used.any (fun k => m[k]?.join.isSome) then
    modify (·.insert n (some (d.levelParams, expand m d.value)))


/-- Open the definitions that reach the query, including occurrences
inside a dependent motive or a proof passed to the recursor. -/
private def abstractQuery (env : Environment) (test flag e : Expr) : Expr :=
  let value := if test.isConst then flag else mkLambda `_ .default (mkConst ``Unit) flag
  let cache := ({} : Bodies).insert test.getAppFn.constName! (some ([], value))
  let (_, m) := (e.getUsedConstants.forM (specialize env)).run cache
  expand m e

/-- Follow the scrutinee that prevents reduction. Abstracting just that
path keeps large replay tables and their dependent proofs intact. -/
private def openChoice (env : Environment) (ctx : LocalContext)
    (flag e : Expr) (fuel : Nat) : Option (Expr × Expr) := do
  let depth + 1 := fuel | none
  let .ok w := Kernel.whnf env ctx e | none
  match w.getAppFn with
  | .proj n i a =>
    let (b, x) ← openChoice env ctx flag a depth
    return (b, mkAppN (.proj n i x) w.getAppArgs)
  | .const n _ =>
    let ci ← env.find? n
    if let .recInfo r := ci then
      let args := w.getAppArgs
      let (b, x) ← openChoice env ctx flag (← args[r.getMajorIdx]?) depth
      if n == ``Bool.rec && args.size > r.getMajorIdx + 1 then
        return (b, abstractQuery env b flag w)
      return (b, mkAppN w.getAppFn (args.set! r.getMajorIdx x))
    guard ((w.isConst && ci.type.isConstOf ``Bool) ||
      (w.isAppOfArity n 1 && w.appArg!.isConstOf ``Unit.unit &&
        ci.type.isForall && ci.type.bindingDomain!.isConstOf ``Unit &&
        ci.type.bindingBody!.isConstOf ``Bool))
    return (w, flag)
  | _ => none

/-- The occurrence may be under an instance or a lambda. Prove the
replacement by congruence over the whole expression. -/
private def asText (e : Expr) : MetaM (Expr × Expr) := do
  if !e.getUsedConstants.contains ``Std.Iter.atIdxSlow? then return (e, ← mkEqRefl e)
  let h := mkConst ``charsRead
  let some (_, _, norm) := (← inferType h).eq? | throwError "expected a character lookup equation"
  withLocalDeclD `read (← inferType norm) fun read => do
    let body := e.replace fun x => do
      guard (x.isAppOfArity ``Std.Iter.atIdxSlow? 5 && x.appArg!.isAppOfArity ``String.chars 1)
      return mkApp2 read x.appFn!.appArg! x.appArg!.appArg!
    if !body.containsFVar read.fvarId! then return (e, ← mkEqRefl e)
    let proof ← mkCongrArg (← mkLambdaFVars #[read] body) h
    return (body.replaceFVar read norm, proof)

/-- Build a proof for one opaque Boolean observation. The left hand side
can inspect it repeatedly. The final check verifies the endpoints of
each congruence, including the equality after both branches reduce. -/
def equation? (goal : Expr) : MetaM (Option Expr) := do
  let some (ty, lhs, rhs) := goal.eq? | return none
  let env ← getEnv
  let u := goal.getAppFn.constLevels!.head!
  let bool := mkConst ``Bool
  withLocalDeclD `flag bool fun flag => do
    let ctx ← getLCtx
    let some (test, first) := openChoice env ctx flag lhs 64 | return none
    let other := abstractQuery env test flag rhs
    let trans := fun x y z h k => mkApp6 (mkConst ``Eq.trans [u]) ty x y z h k
    let prove := fun (b : Bool) => do
      let choice := toExpr b
      withLocalDeclD `observation (← mkEq test choice) fun h => do
        let cong := fun fn => mkApp6 (mkConst ``congrArg [1, u]) bool ty test choice fn h
        let raw := other.replaceFVar flag choice
        let (r, norm) ← asText raw
        let bridge := trans rhs raw r (cong (← mkLambdaFVars #[flag] other)) norm
        let sym := mkApp4 (mkConst ``Eq.symm [u]) ty rhs r bridge
        let mut current := first.replaceFVar flag choice
        let mut chain := cong (← mkLambdaFVars #[flag] first)
        -- A bound limits proof search only. The kernel checks the whole
        -- equation even when this loop stops at the bound.
        for _ in [:32] do
          let some (obs, rest) := openChoice env ctx flag current 64 | break
          if obs != test then break
          let next := rest.replaceFVar flag choice
          if next == current then break
          chain := trans lhs current next chain (cong (← mkLambdaFVars #[flag] rest))
          current := next
        mkLambdaFVars #[h] (trans lhs current rhs chain sym)
    let motive ← mkLambdaFVars #[flag] (← mkArrow (← mkEq test flag) goal)
    return some (mkApp5 (mkConst ``Bool.rec [.zero]) motive (← prove false) (← prove true)
      test (← mkEqRefl test))

end
end CertiLean.Tactic.Certify.Observation
