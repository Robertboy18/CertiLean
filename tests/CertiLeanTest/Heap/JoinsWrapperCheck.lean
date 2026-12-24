/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Covered.JoinsWrapper

/-!
# Tests of the check of a wrapper of a joins member

`checkJoinsWrapper` takes a body `let y := f x; return y` whose call the call check accepts on
owned or borrowed arguments, and `joinsLayoutsLinked` the arguments whose layouts are those of the
parameters:

* the wrapper body `let y := f x; return y` with `x` owned passes the check, as it does with `x`
  borrowed when the call borrows it; the argument `x` of a parameter `p` with the layouts `[]`
  passes the layouts check when `x` has them, as it passes the check of field layouts when both
  have the field layouts `[(0, [])]`;
* rejections: the check is `false` when `x` is neither owned nor borrowed, when `x` is borrowed but
  the call takes it owned, when the call check rejects the `let` and on a body that is not a
  wrapper, and the layouts check when `x` has other layouts.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.JoinsWrapperCheck

/-- `let y := f x`. -/
def callLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := ImpureType.object,
    value := .fap `f #[.fvar ⟨`x⟩] }

/-- A call check that takes `callLet` on the owned argument `x`. -/
def call (declaration : LetDecl .impure) (_ : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  if declaration.fvarId == ⟨`y⟩ then some ([false], [⟨`x⟩], 0) else none

/-- A call check that takes `callLet` on the borrowed argument `x`. -/
def callBorrowed (declaration : LetDecl .impure) (_ : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  if declaration.fvarId == ⟨`y⟩ then some ([true], [⟨`x⟩], 0) else none

/-- The parameter `p`. -/
def parameter : Param .impure :=
  { fvarId := ⟨`p⟩, binderName := `p, type := ImpureType.object, borrow := false }

/-- The layouts `[]` at `p`. -/
def layoutsOf (x : FVarId) : Option (List ConstructorLayout) :=
  if x == ⟨`p⟩ then some [] else none

/-- The layouts `[]` at the argument `x`. -/
def argumentLayouts (x : FVarId) : Option (List ConstructorLayout) :=
  if x == ⟨`x⟩ then some [] else none

example : checkJoinsWrapper call [⟨`x⟩] (fun _ => true) (.let callLet (.return ⟨`y⟩)) = true := by
  decide

example : checkJoinsWrapper callBorrowed [] (fun _ => true) (.let callLet (.return ⟨`y⟩))
    [⟨`x⟩] = true := by
  decide

example : joinsLayoutsLinked [parameter] layoutsOf argumentLayouts [⟨`x⟩] = true := by
  decide

example : joinsLayoutsLinked (α := List (Nat × List ConstructorLayout)) [parameter]
    (fun x => if x == ⟨`p⟩ then some [(0, [])] else none)
    (fun x => if x == ⟨`x⟩ then some [(0, [])] else none) [⟨`x⟩] = true := by
  decide

example : checkJoinsWrapper call [] (fun _ => true) (.let callLet (.return ⟨`y⟩)) = false := by
  decide

example :
    checkJoinsWrapper callBorrowed [] (fun _ => true) (.let callLet (.return ⟨`y⟩)) = false := by
  decide

example :
    checkJoinsWrapper call [] (fun _ => true) (.let callLet (.return ⟨`y⟩)) [⟨`x⟩] = false := by
  decide

example : checkJoinsWrapper (fun _ _ => none) [⟨`x⟩] (fun _ => true)
    (.let callLet (.return ⟨`y⟩)) = false := by
  decide

example : checkJoinsWrapper call [⟨`x⟩] (fun _ => true) (.return ⟨`x⟩) = false := by
  decide

example : joinsLayoutsLinked [parameter] layoutsOf (fun _ => none) [⟨`x⟩] = false := by
  decide

end CertiLeanTest.Heap.JoinsWrapperCheck
