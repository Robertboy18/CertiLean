/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Object `cases` lowered to a `switch`, through the shaped route

The module imports only `Init`. Lean 4.37 lowers the four explicit matches below to switches on
`lean_obj_tag`. `shapeTag` has a constructor alternative for each `Shape`; `isRound` and
`isGroupOrNest` have a default alternative. The checker reports their typed refinements with
`ParametersRepresent` at entry. `squareSide` also reads and increments a field in one arm. Its
typed refinement uses `CountsReady` on other memories; its reached theorem uses `ClosureEntryReached`.

In Lean 4.35 the generated `Shape.ctorIdx` had a switch like `shapeTag`. In 4.37 its physical
implementation `Shape.ctorIdx._impl` reads the tag with `lean_obj_tag_nat`. The checker reports
`Shape.ctorIdx.certified.refines` for that implementation, not a typed switch theorem.
-/

namespace CertiLeanTest.Certify.ObjectSwitch

/-- A type with three constructors, each with fields, whose values are heap objects. -/
inductive Shape where
  /-- A circle with its radius. -/
  | circle (radius : Nat)
  /-- A square with its side. -/
  | square (side : Nat)
  /-- A rectangle with its width and height. -/
  | rect (width height : Nat)

/-- The tag of a shape, with one literal-returning alternative per constructor. -/
def shapeTag (s : Shape) : Nat :=
  match s with
  | .circle _ => 0
  | .square _ => 1
  | .rect _ _ => 2

/-- Whether a shape is not a square: two constructor alternatives and a default alternative for
the third constructor of `Shape`. -/
def isRound (s : Shape) : Bool :=
  match s with
  | .circle _ => true
  | .square _ => false
  | _ => true

/-- Whether a format is a group or a nest: two constructor alternatives and a default alternative
for the other six constructors of `Std.Format`. -/
def isGroupOrNest (f : Std.Format) : Bool :=
  match f with
  | .group _ _ => true
  | .nest _ _ => true
  | _ => false

/-- The side of a square, or a literal for the other shapes: an arm reads a field. -/
def squareSide (s : Shape) : Nat :=
  match s with
  | .circle _ => 0
  | .square side => side
  | .rect _ _ => 1

end CertiLeanTest.Certify.ObjectSwitch
