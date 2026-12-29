/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Object `cases` on types with computed fields, through the shaped route

Lean compiles a type `T` with computed fields (`@[computed_field]`, such as `Lean.Name`) through
the type `T._impl` that it adds beside `T`: the constructors of `T._impl` are those of `T` with the
suffix `_impl`, in the same order, and the `cases` of the compiled code name them. `T._impl` has
no tag function `ctorIdx`, but `T` has one, and a value has the same tag in both. The shaped route
(`Tactic.Certify.Shaped`) takes the tags of the constructors of `T._impl` from `T.ctorIdx`
(`Shaped.tagType?`), and proves the coverage of its shape context by `cases` on the values of
`T`. So every function whose compiled code makes object `cases` on a type with computed fields
is a candidate of the shaped route, as a function on an ordinary inductive type is; the
functions below are examples.

`getRootName` is a copy of `Lean.Name.getRoot`: a `cases` with a default alternative whose
field read is the discriminant of a second `cases`, and a self call in tail position.
`stripNumbers` drops the numeric components at the end of a name. `prefixOf` is
`Lean.Name.getPrefix`. `Expr.left` and `Expr.isApp` make a `cases` on a type with a computed
field of type `Nat`. Each is certified by compiler IR → C refinement: `isApp` with `ShapedCallRefines`, the
others, which return a field, with `CountedShapedCallRefines`.
-/

namespace CertiLeanTest.Certify.ComputedFields

/-- The first component of a name, a copy of `Lean.Name.getRoot`. -/
def getRootName : Lean.Name → Lean.Name
  | .anonymous => .anonymous
  | n@(.str .anonymous _) => n
  | n@(.num .anonymous _) => n
  | .str n _ => getRootName n
  | .num n _ => getRootName n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getRootName

example := (getRootName.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- A name without the numeric components at its end. -/
def stripNumbers : Lean.Name → Lean.Name
  | .num p _ => stripNumbers p
  | n => n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stripNumbers

example := (stripNumbers.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- The prefix of a name, the shape of `Lean.Name.getPrefix`. -/
def prefixOf : Lean.Name → Lean.Name
  | .anonymous => .anonymous
  | .str p _ => p
  | .num p _ => p

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean prefixOf
#assert_axioms prefixOf.certified.refines prefixOf.certified.total

example := (prefixOf.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- Expressions with a computed field: the number of variables. -/
inductive Expr where
  | var (index : Nat)
  | app (function argument : Expr)
with
  /-- The number of variables of an expression. -/
  @[computed_field] size : Expr → Nat
    | .var _ => 1
    | .app function argument => function.size + argument.size

/-- The function of an application, or the expression itself. -/
def Expr.left : Expr → Expr
  | .app function _ => function
  | e => e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Expr.left

example := (Expr.left.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- Whether an expression is an application. -/
def Expr.isApp : Expr → Bool
  | .app .. => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Expr.isApp

example := (Expr.isApp.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines _ _ _ _ _ _ _ _)

/-- Whether a name has a numeric component, a copy of `Lean.Name.hasNum`: a `cases` with two
explicit alternatives of the type with computed fields, and a self call in tail position. -/
def hasNumber : Lean.Name → Bool
  | .anonymous => false
  | .num .. => true
  | .str p _ => hasNumber p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hasNumber

#check hasNumber.certified.refines

end CertiLeanTest.Certify.ComputedFields
