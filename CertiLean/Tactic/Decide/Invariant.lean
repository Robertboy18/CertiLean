/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public meta import Lean.Meta

public import Lean.Meta.Tactic.Unfold
public import Lean.Meta.AppBuilder

/-! # Reduce an iteration to its initial value by proving a loop invariant. -/

public meta section

namespace CertiLean.Tactic.Decide

open Lean Meta

/-- Once a step preserves the initial value, any number of steps has that value.
The result may itself be a function of the remaining arguments. -/
theorem invariant {α : Sort u} (f : Nat → α)
    (step : ∀ i, f i = f 0 → f (Nat.succ i) = f 0) (n : Nat) : f n = f 0 := by
  induction n with
  | zero => rfl
  | succ i ih => exact step i ih

/-- Find an application of a structural recursion to a positive numeral.
Inspect its definition without evaluating the application. The induction
proof below checks the step independently of the size of the numeral. -/
def iteration? (env : Environment) (p : Expr) (skip : ExprSet := {}) : Option Expr :=
  p.find? fun e => Id.run do
    let .app f k := e | return false
    let arg := k.consumeMData
    let n := if arg.isAppOfArity ``OfNat.ofNat 3 &&
        arg.appFn!.appFn!.appArg!.isConstOf ``Nat then arg.appFn!.appArg! else arg
    let some m := n.rawNatLit? | return false
    if m == 0 || e.hasLooseBVars || skip.contains e then return false
    let .const name _ := f.getAppFn | return false
    let some (.defnInfo info) := env.find? name | return false
    return (info.value.find? fun e => e.isConstOf ``Nat.brecOn || e.isConstOf ``Nat.rec).isSome

/-- Replace a closed subterm or one containing local constants. Neither term
has loose bound variables, so this also works under binders. -/
private def substitute (body old new : Expr) : Expr :=
  body.replace fun e => if e == old then some new else none

/-- Change all occurrences of the left side of `h` in `body` using congruence.
The caller checks the transported proof even for a definitionally trivial step. -/
private def replaceBy (body old h : Expr) : MetaM Expr := do
  let ctx ← withLocalDeclD `x (← inferType old) fun x =>
    mkLambdaFVars #[x] (substitute body old x)
  mkCongrArg ctx h

/-- For the identity step the hypothesis itself is a proof. More generally,
unfold one successor equation and substitute the induction hypothesis. The
remaining update must preserve the initial value by definitional equality. -/
private def step? (f : Expr) : MetaM (Option Expr) := do
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let now := mkApp f i
    let start := mkApp f (mkNatLit 0)
    let next := mkApp f (mkApp (mkConst ``Nat.succ) i)
    withLocalDeclD `ih (← mkEq now start) fun ih => do
      if ← isDefEq next now then return some (← mkLambdaFVars #[i, ih] ih)
      let r ← unfold next f.getAppFn.constName!
      unless (r.expr.find? (· == now)).isSome do return none
      let reduced := substitute r.expr now start
      unless ← isDefEq reduced start do return none
      let proof ← replaceBy r.expr now ih
      let proof ← match r.proof? with
        | some eq => mkEqTrans eq proof
        | none => pure proof
      return some (← mkLambdaFVars #[i, ih] proof)

/-- Give the reduced proposition and the equality transporting its proof back.
Require a nondependent result type, so the initial value can replace any iterate. -/
private def reduceOne? (p e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .app f n := e | return none
  let .forallE _ dom body _ ← whnf (← inferType f) | return none
  if body.hasLooseBVars || !(← isDefEq dom (mkConst ``Nat)) then return none
  let some step ← step? f | return none
  let eq ← mkAppM ``invariant #[f, step, n]
  let q := substitute p e (mkApp f (mkNatLit 0))
  return some (q, ← replaceBy p e eq)

/-- Combine the equalities for all eligible subterms. If one function
changes its result, leave that application alone and consider the others.
Successful rewrites remove a positive literal argument without introducing
another one. Repeated occurrences share a single proof of the step. -/
def invariantEq? (p first : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut q := p
  let mut next := some first
  let mut skip : ExprSet := {}
  let mut proof? : Option Expr := none
  while let some e := next do
    if let some (r, eq) ← reduceOne? q e then
      proof? ← match proof? with
        | none => pure (some eq)
        | some h => some <$> mkEqTrans h eq
      q := r
    else
      skip := skip.insert e
    next := iteration? (← getEnv) q skip
  return proof?.map (q, ·)

end CertiLean.Tactic.Decide
