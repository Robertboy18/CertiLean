/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The table-typed claim of the shaped route

A function whose object `cases` walks down a list by a tail call of itself gives its parameter the
tree shape. The typed claim over a type context covers only the layouts of the constructors of a
parameter's type, not the tree shape, so it is not stated for such a function, and its claim
`f.certified.refines` keeps the premise `ParametersShaped entry`. Certify then states the typed
claim over a type table (`TableTypedModuleCallRefines`, `ShapedModuleCallRefines.tableTyped`):
the table covers the tree shape by the layouts of every constructor of the type, each field of a
field type at its own table entry. This file pins that certify takes:
* `andAt` (on `List Bool`, on the counted route), with `andAt.certified.typed` a
  `CountedTableTypedCallRefines`;
* `andAll` (a wrapper passing its parameter to `andAt`, certified on the shaped route of the
  module), with `andAll.certified.typed` a `TableTypedModuleCallRefines`: it has no object `cases` of
  its own, so its table types its parameter at its own type.

The premises of these claims are pinned by the claim report tests
(`CertiLeanTest.Certify.ClaimReport`).
-/

namespace CertiLean.Tactic.ShapedTableTests

/-- Whether every flag of a list holds: an object `cases` on the parameter, the test of the head,
and a tail call of itself on the tail. -/
def andAt : List Bool → Bool
  | [] => true
  | b :: bs => b && andAt bs

/-- Whether every flag of a list holds: passes the parameter to `andAt`. -/
def andAll (xs : List Bool) : Bool := andAt xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean andAt

example := (andAt.certified.typed :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedCallRefines _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean andAll

example := (andAll.certified.typed :
  CertiLean.CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines _ _ _ _ _ _ _ _ _ _)

end CertiLean.Tactic.ShapedTableTests
