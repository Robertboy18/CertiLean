/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Closure.Steps

/-!
# The releases after the last closure application of a body

`closureApplications` (`Tactic/Certify/Closure/Steps.lean`) ends the head of a body at its last
closure application; the body after it is certified by one kernel evaluation of
`BodyModule.validateAt`, whose `rc` nodes take no nonpersistent `dec`
(`BodyModule.checkAt_rc_dec_nonpersistent`). A body that releases after its last application, as
`let y := f x; let z := y.0; inc z; dec y; return z`, is certified when those steps join the owned
head (`ownedPrefix`): `ClosureOwnedBodyReady` reads them from the owned locals, among them the
result of each application (`ClosureOwnedBodyReady.apply`), and `ownedReady` builds their proof.

* `leadingRun code`: the field projections, nonpersistent increments and releases at the head of
  `code`, as steps, up to the last release among them, and the body after it;
* `releasesAfterApply header (steps, tail)`: at the inline-closure header (`header`), the steps
  `steps` of `closureApplications` with `leadingRun tail` appended when they apply a closure and
  end neither with a `cases` block nor with a call, and the body after its last release; at a final
  `cases` block, the same in each arm.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta
open Lean.Compiler.LCNF

/-- The run at the head of `code` of field projections `let y := x.i` with an object-represented
destination (`Direct.isObjectType`), nonpersistent increments `inc x n c false` by at most
`LEAN_RC_INC_MAX` and releases `dec x 1 c false` (`releaseStep?`), as steps, up to the last release
among them, with the body after that release; `(#[], code)` when the run releases nothing. The
steps read so far are `run`, and `last` is the result at the last release read. -/
partial def leadingRun (code : Expr) (run : Array ClosureStep := #[])
    (last : Array ClosureStep × Expr := (#[], code)) : MetaM (Array ClosureStep × Expr) := do
  let head ← Body.kernelWhnf code
  if let some (step, next) ← releaseStep? head then
    return ← leadingRun next (run.push step) (run.push step, next)
  match head.getAppFnArgs with
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    let .lit (.natVal value) ← Body.kernelWhnf count | return last
    unless value ≤ 0x10000 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      return last
    leadingRun next (run.push (.increment objectId count check next)) last
  | (``Code.let, #[_, declaration, next]) =>
    let value ← Body.kernelWhnf
      (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
    unless value.isAppOf ``LetValue.oproj && (← Body.kernelTrue
        (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) do
      return last
    leadingRun next (run.push (.projection declaration next)) last
  | _ => return last

/-- At `header`, the steps `steps` of `closureApplications` with the run `leadingRun tail` of the
body `tail` after them appended when they apply a closure and end neither with a `cases` block nor
with a call, and the body after the run's last release; when they end with a `cases` block
(`ClosureStep.branch`), the same in each arm, on the arm's steps and body. Off the header, and
when the run releases nothing, the steps and the body are unchanged. -/
partial def releasesAfterApply (header : Bool) :
    Array ClosureStep × Expr → MetaM (Array ClosureStep × Expr)
  | (steps, tail) => do
    unless header do return (steps, tail)
    match steps.back? with
    | some (.branch typeName resultType discriminant alternatives arms) =>
      let arms ← arms.mapM fun (alternative, armCode, armSteps, armTail) => do
        let (armSteps, armTail) ← releasesAfterApply header (armSteps, armTail)
        return (alternative, armCode, armSteps, armTail)
      return (steps.pop.push (.branch typeName resultType discriminant alternatives arms), tail)
    | some (.call ..) | none => return (steps, tail)
    | some _ =>
      unless steps.any (· matches .apply ..) do return (steps, tail)
      let (run, rest) ← leadingRun tail
      return (steps ++ run, rest)

end CertiLean.Tactic.Certify.Counted
