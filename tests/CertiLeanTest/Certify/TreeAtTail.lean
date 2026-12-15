/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Self tail calls on a type whose recursive positions depend on the constructor

The module imports only `Init`. `SExp` has the constructors `lit (text : String)` and
`app (function argument : SExp)`: at the object-field position `0`, `lit` has a string and `app` an
`SExp` value, so no list of positions is recursive for every constructor, and the tree shape
(`ObjectShape.tree`) has only the position `1` (`Shaped.recursiveFields`). `SExp.headStr` calls
itself in tail position on the field `0` of `app`: under the tree shape the field has no shape and
the shape checker rejects the body. The candidate with self tail calls (`Shaped.tailCandidate?`)
then claims the shape `ObjectShape.treeAt` with the positions of each constructor
(`Shaped.recursiveFieldsAt`: none for `lit`, `0` and `1` for `app`) for the parameter and the
locals of `Module.treeAtLocals`. In the `app` arm the tag of the parameter is known
(`narrowAt`), so the read of field `0` is a value of the shape again (`fieldShape`), and the
function is certified by the counted shaped route (`CountedShapedCallRefines`).

`Op.first` is the same with three constructors: `leaf (n : Nat)`, `un (name : String) (a : Op)`
with the recursive position `1`, and `bin (a b : Op)` with the positions `0` and `1`; it calls
itself on the field `0` of `bin` and on the field `1` of `un`.

The functions are examples: the shape checker, its soundness and the counted shaped route hold for
every body of this form, at every inductive type.
-/

namespace CertiLeanTest.Certify.TreeAtTail

open CertiLean.CompCert.V318.Concrete.Runtime

/-- An S-expression: a literal, or an application of an S-expression to another. -/
inductive SExp where
  | lit (text : String)
  | app (function argument : SExp)

/-- The head of an S-expression, by a self call in tail position on the function. -/
def SExp.headStr : SExp → Nat
  | .lit _ => 0
  | .app function _ => headStr function

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean SExp.headStr

example := (SExp.headStr.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- An operation tree: a leaf, a named unary operation or a binary operation. -/
inductive Op where
  | leaf (n : Nat)
  | un (name : String) (a : Op)
  | bin (a b : Op)

/-- The first leaf of an operation tree, by self calls in tail position. -/
def Op.first : Op → Nat
  | .leaf _ => 0
  | .un _ a => first a
  | .bin a _ => first a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Op.first

example := (Op.first.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)

end CertiLeanTest.Certify.TreeAtTail
