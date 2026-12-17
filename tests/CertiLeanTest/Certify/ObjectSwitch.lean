/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Object `cases` lowered to a `switch`, through the shaped route

The module imports only `Init`. The Lean 4.35 compiler emits each function below as one `cases` on
an object parameter with three or more alternatives, which the C code lowers to a `switch` on
`lean_obj_tag` of the inline-closure header (`caseAlternativesUseSwitch` is true). The shaped route
(`Tactic.Certify.Shaped`) evaluates them under `Config.lp64InlineClosure`, the kernel checks
`BodyModule.validateShaped` on the body, from which `BodyModule.validateShaped_sound` gives
`ShapedBodyReadyWith.objectTagSwitch` for the `cases`, and `f.certified.refines` is
`ShapedCallRefines` (claim level 1, with the premise `ParametersShaped` at the entry). It takes
`Shape.ctorIdx` and `shapeTag`, with a constructor alternative for each constructor, and `isRound`
and `isGroupOrNest`, with a default alternative: for them `f.certified.shapes_constructors` proves
that the shape context claims the layouts of all the constructors of `Shape` and of `Std.Format`.
The layouts of `Shape`, a type of this module, are those of certify's compilation of the module,
which certify copies with `Shape` (`CertiLeanCertify.addDependencies`). `squareSide` reads a field in an arm and gives it a
nonpersistent `inc`: the kernel checks `BodyModule.validateCountedShaped` on the body, and
`f.certified.refines` is `CountedShapedCallRefines` (claim level 1, with the premises
`ParametersShaped` and `CountsReady` at the entry).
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

/-- The tag of a shape, one constructor alternative per constructor, each returning a literal: the
shape of `Shape.ctorIdx`. -/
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
