/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Object `cases` on a parameter whose arms increment a field, through the shaped route

The Lean 4.35 compiler emits each function below as one object `cases` on a parameter whose
arms read fields of the object and give a read field a reference count of its own: the arm
holds `inc x` for a field `x` that the result keeps, which is not a persistent object.
`tailWords`, `headOrNat`, `tailOr` and `optionNats` have the shapes of `List.tail`,
`List.headD`, `List.tailD` and `Option.toList`; `groupBody` reads a field in the constructor
alternative of a `cases` with a default alternative; `squareSide` has an object `cases` with
three constructor alternatives on a type of this module. The shaped route
(`Tactic.Certify.Shaped`) searches the arms with the counted body route, checks the body with
`BodyModule.validateCountedShaped`, and certifies each at claim level 1
(`CountedShapedCallRefines`: a `CountedClightCallRun` at headroom `0`, with the premises
`ParametersShaped` and `CountsReady` at the entry), and gives each the typed claim
`f.certified.typed` (`CountedTypedCallRefines`), whose premise `ParametersRepresent` at the layouts
of all the constructors of the parameter's type is the typing of the arguments, so that
`CountsReady` at the entry is its one premise. `consOr` returns an owned
parameter in one arm and releases it in the other with a `dec` that is not persistent, which no
arm of the counted body route takes; its other arm allocates `[y]`, and the covered route
certifies it (`CoveredCasesEntryRefines`). `tailAny`, the shape of `List.tail` with a type
parameter, is certified by the shaped route. The compiler emits `tailOpt`, the shape of
`List.tail?`, as a call of `tailOpt._redArg`, an object `cases` that takes the counted body route:
the wrapper route (`Tactic.Certify.Wrapper`) certifies it over the counted claim of its callee
(`CountedShapedModuleCallRefines`, by `CountedShapedCallRefines.wrapper_of_readyCallee`, claim
level 1, with the premises `ParametersShaped` and `CountsReady` at the entry).
`consOpt` is the same wrapper over a callee whose arm releases an owned parameter with a `dec`
that is not persistent, which the shaped route does not take: it stays not certified.
`squareSides` and `sidesWith` call `sideList`, another definition of this module, in an arm.
The covered route takes `squareSides` (`CoveredCasesEntryRefines`, over the module of both
declarations). Each arm of `sidesWith` boxes the `UInt32` parameter, which the covered route does
not take: the shaped route checks the bodies of both declarations with
`BodyModule.validateCountedShaped` and certifies it at claim level 1 over the module of
`sideList` (`CountedShapedModuleCallRefines`, by
`Closing.Input.countedShapedModuleCallRefines_of_members_linked`, with the premises
`ParametersShaped` and `CountsReady` at the entry), with the typed claim
`CountedTypedModuleCallRefines`.
-/

namespace CertiLeanTest.Certify.ObjectCasesCounted

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The tail of a list of `UInt32`, the shape of `List.tail`. -/
def tailWords (xs : List UInt32) : List UInt32 :=
  match xs with
  | [] => []
  | _ :: rest => rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tailWords

example := (tailWords.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (tailWords.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- The head of a list of `Nat`, or `0`, the shape of `List.headD`. -/
def headOrNat (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: _ => x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headOrNat

example := (headOrNat.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (headOrNat.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- The tail of a list of `Nat`, or `ys`, the shape of `List.tailD`. -/
def tailOr (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => ys
  | _ :: rest => rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tailOr

example := (tailOr.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (tailOr.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- The list of the value of an option, the shape of `Option.toList`. -/
def optionNats (o : Option Nat) : List Nat :=
  match o with
  | none => []
  | some n => [n]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optionNats

example := (optionNats.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (optionNats.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- The body of a group of a format, or `Std.Format.nil`: a constructor alternative that reads a
field and a default alternative. -/
def groupBody (f : Std.Format) : Std.Format :=
  match f with
  | .group f _ => f
  | _ => .nil

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean groupBody

example := (groupBody.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (groupBody.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- Three shapes, each with object fields. -/
inductive Shape where
  | circle (radius : Nat)
  | square (side : Nat)
  | rect (width height : Nat)

/-- The side of a square, or a literal for the other shapes: an arm reads a field. -/
def squareSide (s : Shape) : Nat :=
  match s with
  | .circle _ => 0
  | .square side => side
  | .rect _ _ => 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean squareSide

example := (squareSide.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (squareSide.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- The tail of a list, or the list of `y`: the arm that returns the tail releases `y`, the other
allocates `y :: []`; the covered route certifies it. -/
def consOr (xs : List Nat) (y : Nat) : List Nat :=
  match xs with
  | [] => [y]
  | _ :: rest => rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean consOr

example := (consOr.certified.refines : CoveredCasesEntryRefines _ _ _ _ _ _ _ _)

/-- The tail of a list of any type, the shape of `List.tail` with its type parameter. -/
def tailAny {α : Type} (xs : List α) : List α :=
  match xs with
  | [] => []
  | _ :: rest => rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tailAny

example := (tailAny.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)
example := (tailAny.certified.typed : CountedTypedCallRefines _ _ _ _ _ _ _ _)

/-- The tail of a list of any type as an option, the shape of `List.tail?`. -/
def tailOpt {α : Type} (xs : List α) : Option (List α) :=
  match xs with
  | [] => none
  | _ :: rest => some rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tailOpt

example := (tailOpt.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The tail of a list of any type as an option, or the list of `y`: the arm that returns the
tail releases `y`. -/
def consOpt {α : Type} (xs : List α) (y : α) : Option (List α) :=
  match xs with
  | [] => some [y]
  | _ :: rest => some rest

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ObjectCasesCounted.consOpt (witness hole): let _x.10 := CertiLeanTest.Certify.ObjectCasesCounted.consOpt._redArg xs.8 y.9; the residual CertiLeanTest.Certify.ObjectCasesCounted.consOpt.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ consOpt.certified.holes → CalleeBodyReady consOpt.certified.input.programCertificate consOpt.certified.program (CertiLean.EndToEnd.dispatcher consOpt.certified.program) CertiLean.EndToEnd.dispatcherIds [consOpt.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [consOpt.certified.declaration])) consOpt.certified.input.functions (consOpt.certified.ready.callee consOpt.certified.program (CertiLean.EndToEnd.dispatcher consOpt.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean consOpt

/-- The list of the one side `side`. -/
@[noinline] def sideList (side : Nat) : List Nat := [side]

/-- The sides of a square or a rectangle, the first one through `sideList`. -/
def squareSides (s : @& Shape) : Option (List Nat) :=
  match s with
  | .circle _ => none
  | .square side => some (sideList side)
  | .rect width _ => some [width]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean squareSides

example := (squareSides.certified.refines : CoveredCasesEntryRefines _ _ _ _ _ _ _ _)

/-- The sides of a shape, the side of a square through `sideList`, with the scalar `w`. -/
def sidesWith (s : @& Shape) (w : UInt32) : List Nat × UInt32 :=
  match s with
  | .circle _ => ([], w)
  | .square side => (sideList side, w)
  | .rect width _ => ([width], w)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sidesWith

/-- The claim for `sidesWith` over the module of the declaration of `sideList`, the definition it
calls. -/
example := (sidesWith.certified.refines :
  CountedShapedModuleCallRefines _ _ _ _ _
    ([sidesWith.certified.callee.CertiLeanTest.Certify.ObjectCasesCounted.sideList.input].map
      CertiLean.EndToEnd.Closing.Input.declaration) _ _ _)

/-- The typed claim for `sidesWith` over the same module. -/
example := (sidesWith.certified.typed : CountedTypedModuleCallRefines _ _ _ _ _ _ _ _ _)

end CertiLeanTest.Certify.ObjectCasesCounted
