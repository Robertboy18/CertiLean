/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Object `cases` on a parameter, through the shaped route

The module imports only `Init`. The Lean 4.35 compiler emits each function below as a `cases` on
an object, which the C code reads with `lean_obj_tag` of the inline-closure header. `isEmptyWords`
has the shape of `List.isEmpty` and `isNoneNat` the shape of `Option.isNone`: one object `cases` on
a parameter whose two constructor alternatives return a literal. `isNilPairs` has the shape of
`Nat.Internal.Linear.Poly.isZero` and `isNilFormat` the shape of `Std.Format.isNil`: one object
`cases` on a parameter with a constructor alternative and a default alternative that return a
literal, where the default alternative stands for the other constructor of `List` and for the
other seven constructors of `Std.Format`. The shaped route (`Tactic.Certify.Shaped`) evaluates
these four under `Config.lp64InlineClosure` and certifies them by compiler IR → C refinement
(`ShapedCallRefines`) with the premise `ParametersShaped` at the entry; for
the last two it proves, by `cases` on the value, that the tag of every value of the type is the
tag of one of the layouts that the shape context claims (`f.certified.shapes_constructors`). It also
gives each of the four the typed claim `f.certified.typed` (`TypedModuleCallRefines`), whose premise
in place of the shape is that the argument is a value of a constructor of the parameter type
(`ParametersRepresent` at the layouts of all the constructors of `List`, `Option` and
`Std.Format`), which every argument of that type meets.
`tailWords` and `headOrNat` (the shapes of `List.tail` and `List.headD`) read a field in an
arm, and `groupBody` reads a field in the constructor alternative of a `cases` with a default
alternative; each gives the field it returns a nonpersistent `inc`, and the shaped route certifies
the three with the counted validator `BodyModule.validateCountedShaped` by compiler IR → C refinement
(`CountedShapedCallRefines`, with the premises `ParametersShaped` and
`CountsReady` at the entry). `bothEmpty` has
two object `cases`, the second in an arm: it is no candidate of the shaped route; the run check
with `cases` certifies it under the inline-closure header, with the premises `ArgumentsReady`,
`ConstructorsTagged`, `ObjectTagDiscriminant` and `CountsReady`. `firstEmpty` has a `cases` on a projection of its
parameter: the shaped route takes it with a claim context that claims the shape of the
discriminant for the parameter at the path `[0]`, and certifies it by compiler IR → C refinement
(`FieldShapedCallRefines`, with the premises `ParametersShaped` and `ParametersClaimed`
at the entry).
-/

namespace CertiLeanTest.Certify.ObjectCases

/-- Whether a list of `UInt32` is empty, the shape of `List.isEmpty`. -/
def isEmptyWords (xs : List UInt32) : Bool :=
  match xs with
  | [] => true
  | _ :: _ => false

/-- Whether an optional `Nat` is `none`, the shape of `Option.isNone`. -/
def isNoneNat (o : Option Nat) : Bool :=
  match o with
  | none => true
  | some _ => false

/-- Whether a list of pairs of `Nat` is empty, the shape of `Nat.Internal.Linear.Poly.isZero`: a
constructor alternative and a default alternative. -/
def isNilPairs (p : List (Nat × Nat)) : Bool :=
  match p with
  | [] => true
  | _ => false

/-- Whether a format is `Std.Format.nil`, the shape of `Std.Format.isNil`: a constructor
alternative and a default alternative for the other seven constructors. -/
def isNilFormat (f : Std.Format) : Bool :=
  match f with
  | .nil => true
  | _ => false

/-- The body of a group of a format, or `Std.Format.nil`: a constructor alternative that reads a
field and a default alternative. -/
def groupBody (f : Std.Format) : Std.Format :=
  match f with
  | .group f _ => f
  | _ => .nil

/-- The tail of a list of `UInt32`, the shape of `List.tail`. -/
def tailWords (xs : List UInt32) : List UInt32 :=
  match xs with
  | [] => []
  | _ :: rest => rest

/-- The head of a list of `Nat`, or `0`, the shape of `List.headD`. -/
def headOrNat (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: _ => x

/-- Whether two lists of `UInt32` are both empty: two object `cases`. -/
def bothEmpty (xs ys : List UInt32) : Bool :=
  match xs, ys with
  | [], [] => true
  | _, _ => false

/-- Whether the first component of a pair is the empty list: a `cases` on a projection. -/
def firstEmpty (p : List UInt32 × UInt32) : Bool :=
  match p.1 with
  | [] => true
  | _ => false

end CertiLeanTest.Certify.ObjectCases
