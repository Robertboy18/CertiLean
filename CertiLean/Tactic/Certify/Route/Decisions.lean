/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.Total

/-!
# Equations between source values, by evaluation and cases on decisions

`decisionLeaf` proves an equation that holds by evaluation in every branch of the comparisons that the
two sides make: the kernel evaluates a side until it is stuck on a `Bool`, such as `decide (x < y)`, the
proof goes by cases on this value, and in each case the evaluation goes on.

* `stuck?`: the `Bool` that the evaluation of a term is stuck on, and the term with another value there;
* `fillMajor`: that term at an application of a recursor. A match on `Decidable p` also takes the proof
  that the `Bool` reflects `p`, and this proof moves along with the value;
* `moved?`: the branch of a match on a literal, such as `c matches ' ' | '\t'`. Lean moves its value
  along the proof of `c = ' '`, which evaluation cannot remove for a variable `c`. It is the same value.
-/

public section

namespace CertiLean.Tactic.Certify

open Lean Meta

/-- What the evaluation of a term is stuck on: `value` of the type `type`, and the term with another value
`c` in its place, `fill c h` for a proof `h : value = c`. The term is `fill value rfl` by evaluation. The
`value` is a `Bool`, or it equals the first part of `known?` by the proof in its second part. -/
structure Stuck where
  type : Expr := mkConst ``Bool
  value : Expr
  fill : Expr → Expr → MetaM Expr
  known? : Option (Expr × Expr) := none

/-- The equation `value = c` between two terms of the type `type`. -/
private def equationOf (type value c : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) type value c

/-- The application `e` of a recursor whose motive is the argument `motiveAt`, with the major premise
`inner.fill c h` at the position `i`. An argument after it whose type depends on the major premise must
be a proof; it is moved along `h : inner.value = c`. -/
def fillMajor (e : Expr) (i motiveAt : Nat) (inner : Stuck) (c h : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  -- the application at `c` and `h` up to `count` arguments after the major premise, and its type
  let build (c h : Expr) (count : Nat) (move : Nat → Expr → Expr → MetaM Expr) :
      MetaM (Expr × Expr) := do
    let major ← inner.fill c h
    let mut result := mkAppN e.getAppFn ((args.extract 0 i).push major)
    let mut type := args[motiveAt]!.beta #[major]
    for j in [0:count] do
      let .forallE _ domain body _ ← whnfCore type | throwError "a recursor with too many arguments"
      let argument ← move j domain args[i + 1 + j]!
      result := mkApp result argument
      type := body.instantiate1 argument
    return (result, type)
  let move (j : Nat) (domain argument : Expr) : MetaM Expr := do
    if ← withNewMCtxDepth <| isDefEq (← inferType argument) domain then return argument
    unless ← isProp domain do throwError "a value depends on a decision"
    -- `Eq.rec (motive := fun c h => domain at c and h) argument h`
    let motive ← withLocalDeclD `c inner.type fun c =>
      withLocalDeclD `h (equationOf inner.type inner.value c) fun h => do
        let .forallE _ domain _ _ ← whnfCore (← build c h j fun _ _ argument => return argument).2
          | throwError "a recursor with too many arguments"
        mkLambdaFVars #[c, h] domain
    return mkApp6 (mkConst ``Eq.rec [0, 1]) inner.type inner.value motive argument c h
  return (← build c h (args.size - i - 1) move).1

/-- The application `e` of `Eq.rec` to a value whose type is the same at both ends of the equation: it is
that value, by induction on the equation. -/
def moved? (e : Expr) : MetaM (Option Stuck) := do
  let args := e.getAppArgs
  let #[domain, start, motive, value, stop, equation] := args.extract 0 6 | return none
  let .const _ [_, level] := e.getAppFn | return none
  let type ← inferType value
  let moved (stop equation : Expr) := mkAppN e.getAppFn #[domain, start, motive, value, stop, equation]
  unless ← isDefEq (← inferType type) (mkSort 1) do return none
  unless ← withNewMCtxDepth <| isDefEq (← inferType (moved stop equation)) type do return none
  let same ← withLocalDeclD `b domain fun b => do
    withLocalDeclD `h (← mkEq start b) fun h =>
      mkLambdaFVars #[b, h] (equationOf type (moved b h) value)
  let proof := mkAppN (mkConst ``Eq.rec [0, level])
    #[domain, start, same, mkApp2 (mkConst ``Eq.refl [1]) type value, stop, equation]
  return some { type, value := moved stop equation, known? := some (value, proof)
                fill := fun c _ => return mkAppN c (args.extract 6 args.size) }

/-- The innermost `Bool` that the evaluation of `e` is stuck on, or a value that `Eq.rec` moves
(`moved?`), through the major premises of recursors, the structures of projections and, when `nested`,
the arguments of the constructors of source values. -/
partial def stuck? (e : Expr) (nested : Bool := true) : MetaM (Option Stuck) := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  let args := e.getAppArgs
  if let .proj type field struct := e.getAppFn then
    let some inner ← stuck? struct false | return none
    return some { inner with fill := fun c h =>
      return mkAppN (.proj type field (← inner.fill c h)) args }
  let .const name _ := e.getAppFn | return none
  match (← getEnv).find? name with
  | some (.recInfo info) =>
    if name == ``Eq.rec then return ← moved? e
    let i := info.getMajorIdx
    let some major := args[i]? | return none
    if let some inner ← stuck? major false then
      return some { inner with fill := fillMajor e i info.numParams inner }
    unless (← whnfD (← inferType major)).isConstOf ``Bool do return none
    let inner : Stuck := { value := major, fill := fun c _ => return c }
    return some { inner with fill := fillMajor e i info.numParams inner }
  | some (.ctorInfo info) =>
    unless nested && [``Option, ``Runtime.Value, ``Runtime.Scalar].contains info.induct do
      return none
    for i in [info.numParams:args.size] do
      if let some inner ← stuck? args[i]! then
        return some { inner with fill := fun c h =>
          return mkAppN e.getAppFn (args.set! i (← inner.fill c h)) }
    return none
  | _ => return none

/-- A proof of the equation `goal` by evaluation, by the equations of moved values (`moved?`) and by cases
on each `Bool` that the evaluation of a side is stuck on (`stuck?`), at most `fuel` steps on one path. `known` has the values of the current branch, each
as `(b, value, proof of b = value)`, so a decision that both sides make is taken once. -/
partial def decisionLeaf (goal : Expr) (known : List (Expr × Expr × Expr) := [])
    (fuel : Nat := 64) : MetaM Expr := do
  let some (type, left, right) := goal.eq? | throwError "not an equation: {goal}"
  let .const _ [level] := goal.getAppFn | throwError "not an equation: {goal}"
  if fuel == 0 then throwError "more than 64 steps on one path"
  let env ← getEnv
  let lctx ← getLCtx
  let equal (a b : Expr) : MetaM Bool := ofExceptKernelException (Kernel.isDefEq env lctx a b)
  let equation := mkApp3 (mkConst ``Eq [level]) type
  let bool := mkConst ``Bool
  -- The decision of each side that has no value in this branch yet, with the goal at another value of it.
  let mut pending : Array (Expr × (Expr → Expr → MetaM Expr)) := #[]
  for (term, close) in [(left, (equation · right)), (right, equation left)] do
    let some stuck ← stuck? term | continue
    let side (c h : Expr) : MetaM Expr := return close (← stuck.fill c h)
    let value? ← match stuck.known? with
      | some known => pure (some known)
      | none => pure ((← known.findM? fun (b, _) => equal b stuck.value).map (·.2))
    if let some (value, proof) := value? then
      let rest ← decisionLeaf (← side value proof) known (fuel - 1)
      -- From `side value proof` back to `side stuck.value rfl`, which is `goal`.
      let motive ← withLocalDeclD `c stuck.type fun c =>
        withLocalDeclD `h (equationOf stuck.type stuck.value c) fun h => do
          mkLambdaFVars #[c, h] (← mkArrow (← side c h) goal)
      return mkApp (mkApp6 (mkConst ``Eq.rec [0, 1]) stuck.type stuck.value motive
        (.lam `e goal (.bvar 0) .default) value proof) rest
    pending := pending.push (stuck.value, side)
  -- Sides that stop at different decisions, or only one of which stops, are not equal by evaluation. The
  -- kernel is not asked: a sum such as `x + 4294967264` can take it through as many steps.
  let comparable ← match pending with
    | #[] => pure true
    | #[(b, _), (b', _)] => equal b b'
    | _ => pure false
  if comparable then
    if ← equal left right then return mkApp2 (mkConst ``Eq.refl [level]) type right
  let some (decision, side) := pending[0]? | do
    let [left, right] ← [left, right].mapM fun side =>
      return m!"{indentExpr (← ofExceptKernelException (Kernel.whnf env lctx side))}" | unreachable!
    throwError "the evaluation of the two sides ends in different values{left}\nand{right}"
  let branch (value : Expr) : MetaM Expr :=
    withLocalDeclD `h (equationOf bool decision value) fun h => do
      mkLambdaFVars #[h]
        (← decisionLeaf (← side value h) ((decision, value, h) :: known) (fuel - 1))
  let motive ← withLocalDeclD `c bool fun c => withLocalDeclD `h (equationOf bool decision c) fun h => do
    mkLambdaFVars #[c] (← mkForallFVars #[h] (← side c h))
  return mkApp5 (mkConst ``Bool.rec [0]) motive (← branch (mkConst ``Bool.false))
    (← branch (mkConst ``Bool.true)) decision (mkApp2 (mkConst ``Eq.refl [1]) bool decision)

end CertiLean.Tactic.Certify
