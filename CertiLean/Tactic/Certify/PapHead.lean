/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Closure.Steps

/-!
# The owned head of a body that partially applies and applies no closure

A body of the line route after partial applications whose head releases owned locals and then only
partially applies functions, such as the body of a monad transformer instance that reads `pure`
out of its `Monad` argument and returns a closure over it:

```
let x_4 := proj[0] x_3; inc x_4; dec x_3;
let x_5 := proj[1] x_4; inc x_5; dec x_4;
let x_6 := pap f._lam_0 x_5;
ret x_6
```

applies no closure, so `closureApplications` reads no step of it. `papHead?` reads that head as
the steps of the closure route of the counted route: the field projections, increments and
releases up to the last release, which `ClosureOwnedBodyReady` certifies on the owned parameters
that the head releases, then the partial applications, which `ClosureBodyReadyOn.pap` certifies,
and the body after them. `Tactic/Certify/Decision.lean` selects such bodies for that route
(`releasesBeforePap`). `papCases?` reads a body that is one `cases` block with such heads in its
arms (`releasesBeforePapCases`), such as

```
case x_1 of
List.nil → dec x_3; dec x_2; ret ◾
List.cons → let x_4 := proj[1] x_1; inc x_4; dec x_1; let x_5 := pap f._lam_0 x_2 x_3 x_4; ret x_5
```

as one step of the closure route, the block (`ClosureStep.branch`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF

/-- The head of the body `code` that `releasesBeforePap` accepts, as the kernel's head normal
forms show: the field projections with an object-represented destination
(`ClosureStep.projection`), the nonpersistent increments by at most `LEAN_RC_INC_MAX`
(`ClosureStep.increment`) and the nonpersistent single releases `dec x 1 c false o` with no object
count `o` or one below `2 ^ 32` (`ClosureStep.decrement`), one release at least (`released`), then
the partial applications `let x := pap g ys` (`ClosureStep.pap`, `paps` after the first), one at
least, as steps, and the body after them; `none` when the body does not start so. -/
partial def papHead? (code : Expr) (steps : Array ClosureStep := #[])
    (released paps : Bool := false) : MetaM (Option (Array ClosureStep × Expr)) := do
  let head ← Body.kernelWhnf code
  let after : Option (Array ClosureStep × Expr) := if paps then some (steps, code) else none
  match head.getAppFnArgs with
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    if paps then return after
    let .lit (.natVal value) ← Body.kernelWhnf count | return none
    unless value ≤ 0x10000 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      return none
    papHead? next (steps.push (.increment objectId count check next)) released paps
  | (``Code.dec, #[_, objectId, count, check, persistent, objects, next, _]) =>
    if paps then return after
    let .lit (.natVal value) ← Body.kernelWhnf count | return none
    unless value == 1 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do return none
    if let (``Option.some, #[_, known]) := (← Body.kernelWhnf objects).getAppFnArgs then
      let .lit (.natVal knownValue) ← Body.kernelWhnf known | return none
      unless knownValue < 2 ^ 32 do return none
    else unless (← Body.kernelWhnf objects).isAppOf ``Option.none do return none
    papHead? next (steps.push (.decrement objectId check objects next)) true paps
  | (``Code.let, #[_, declaration, next]) =>
    let value ← Body.kernelWhnf
      (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
    match value.getAppFnArgs with
    | (``LetValue.oproj, _) =>
      if paps then return after
      unless ← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration)) do
        return none
      papHead? next (steps.push (.projection declaration next)) released paps
    | (``LetValue.pap, #[_, function, _, _]) =>
      unless released do return none
      let some name ← Body.decodeName function | return none
      papHead? next (steps.push (.pap declaration next value name)) released true
    | _ => return after
  | _ => return after

/-- The body `code` when it is one `cases` block, as the kernel's head normal forms show, an arm at
least of which starts with a head that `papHead?` reads, on the C `if` route
(`caseAlternativesUseSwitch` false) or, when such a head releases, on the C `switch` route: the
block as one step (`ClosureStep.branch`), each arm with the steps of its head and the body after
them, or with no step and the arm itself, and the block as the body after the step; `none`
otherwise. -/
def papCases? (code : Expr) : MetaM (Option (Array ClosureStep × Expr)) := do
  let head ← Body.kernelWhnf code
  let (``Code.cases, #[_, cases]) := head.getAppFnArgs | return none
  let cases ← Body.kernelWhnf cases
  let #[_, typeName, resultType, discriminant, alternativesArray] := cases.getAppArgs
    | return none
  let alternatives ← mkAppM ``Array.toList #[alternativesArray]
  let switch ← Body.kernelTrue
    (mkApp (mkConst ``EmitC.SemanticBridge.caseAlternativesUseSwitch) alternatives)
  let mut arms := #[]
  for alternative in ← Body.listElements alternatives do
    let armCode ← mkAppM ``Alt.getCode #[alternative]
    let (armSteps, armTail) := (← papHead? armCode).getD (#[], armCode)
    arms := arms.push (alternative, armCode, armSteps, armTail)
  if arms.all (·.2.2.1.isEmpty) then return none
  if switch && !arms.any (·.2.2.1.any fun | .decrement .. => true | _ => false) then
    return none
  return some (#[.branch typeName resultType discriminant alternatives arms], head)

end CertiLean.Tactic.Certify.Counted
