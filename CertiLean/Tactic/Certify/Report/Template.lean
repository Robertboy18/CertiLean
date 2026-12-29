/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import Lean

/-!
# Statements compared with a template

A template is a definition `T x₁ … xₙ : Prop` of the certify library. `Template.instance?` decides whether a
statement is `T a₁ … aₙ` written out, and gives the arguments. The whole statement is compared, up to the names
of bound variables, so a statement with another quantifier, another variable or another argument is no
instance. A claim is read in the environment of its module, which has no definition of certify, so
`template%` puts the expression of the template itself into the program.

This is code of the report: it states no theorem.
-/

public meta section

namespace CertiLeanCertify

open Lean Elab Meta

/-- The arguments of the pattern `pattern` at which it is `e`, added to those of `found`. Both are below `depth`
binders of their own, and the variables of `pattern` outside these are its `count` holes, the first hole the
outermost. A hole stands for one expression, which has no variable of the binders around it. -/
partial def matchHoles (count depth : Nat) (pattern e : Expr) (found : Array (Option Expr)) :
    Option (Array (Option Expr)) :=
  match pattern.consumeMData, e.consumeMData with
  | .bvar index, e =>
      if index < depth then if e == .bvar index then some found else none
      else do
        guard ((List.range depth).all (!e.hasLooseBVar ·))
        let argument := e.lowerLooseBVars depth depth
        let hole := count - 1 - (index - depth)
        match ← found[hole]? with
        | some other => if other == argument then some found else none
        | none => some (found.set! hole argument)
  | .app function argument, .app function' argument' => do
      matchHoles count depth argument argument' (← matchHoles count depth function function' found)
  | .lam _ domain body _, .lam _ domain' body' _
  | .forallE _ domain body _, .forallE _ domain' body' _ => do
      matchHoles count (depth + 1) body body' (← matchHoles count depth domain domain' found)
  | .letE _ type value body _, .letE _ type' value' body' _ => do
      let found ← matchHoles count depth type type' found
      matchHoles count (depth + 1) body body' (← matchHoles count depth value value' found)
  | .proj name index e, .proj name' index' e' =>
      if name == name' && index == index' then matchHoles count depth e e' found else none
  | pattern, e => if pattern == e then some found else none

/-- A pattern: an expression whose loose variables are its `holes` arguments. -/
structure Template where
  /-- The number of its arguments. -/
  holes : Nat
  /-- The pattern below them. -/
  pattern : Expr
  deriving Inhabited

/-- The arguments at which `template` is `e`, none when it is `e` at no arguments. An argument that the
pattern does not name is `none`. -/
def Template.arguments? (template : Template) (e : Expr) : Option (Array (Option Expr)) :=
  matchHoles template.holes 0 template.pattern e (.replicate template.holes none)

/-- The arguments of a template that names each of them (`Template.arguments?`). -/
def Template.instance? (template : Template) (e : Expr) : Option (Array Expr) := do
  (← template.arguments? e).mapM id

/-- The definition with the value `value` as a template. -/
def Template.ofValue (value : Expr) : Template := Id.run do
  let mut holes := 0
  let mut pattern := value.consumeMData
  while true do
    let .lam _ _ body _ := pattern | break
    holes := holes + 1
    pattern := body.consumeMData
  return { holes, pattern }

/-- A closed level as a term that builds it. -/
def quotedLevel : Level → MetaM Expr
  | .zero => return mkConst ``Level.zero
  | .succ level => return mkApp (mkConst ``Level.succ) (← quotedLevel level)
  | level => throwError "the level {level} of a template is not a number"

/-- A closed expression, or a pattern, as a term that builds it, without its metadata. -/
partial def quotedExpr : Expr → MetaM Expr
  | .bvar index => return mkApp (mkConst ``Expr.bvar) (toExpr index)
  | .sort level => return mkApp (mkConst ``Expr.sort) (← quotedLevel level)
  | .const name levels => do
      let levels ← mkListLit (mkConst ``Level) (← levels.mapM quotedLevel)
      return mkApp2 (mkConst ``Expr.const) (toExpr name) levels
  | .app function argument => return mkApp2 (mkConst ``Expr.app) (← quotedExpr function) (← quotedExpr argument)
  | .lam name domain body _ => binder ``Expr.lam name domain body
  | .forallE name domain body _ => binder ``Expr.forallE name domain body
  | .lit (.natVal n) => return mkApp (mkConst ``Expr.lit) (mkApp (mkConst ``Literal.natVal) (mkRawNatLit n))
  | .mdata _ e => quotedExpr e
  | e => throwError "a template has no use for{indentExpr e}"
where
  /-- A binder of the kind `constructor`; the comparison reads no binder information. -/
  binder (constructor name : Name) (domain body : Expr) : MetaM Expr := do
    return mkApp4 (mkConst constructor) (toExpr name) (← quotedExpr domain) (← quotedExpr body)
      (mkConst ``BinderInfo.default)

/-- `template% T` is the definition `T` as a `Template`. -/
elab "template% " name:ident : term => do
  let .defnInfo info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo name)
    | throwErrorAt name "a template is a definition"
  let template := Template.ofValue info.value
  return mkApp2 (mkConst ``Template.mk) (toExpr template.holes) (← quotedExpr template.pattern)

end CertiLeanCertify
