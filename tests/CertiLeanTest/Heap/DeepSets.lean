/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.DeepSets

/-!
# The depth check of a module

`innerFirstZero` is the impure body of `isZeroNat (pickOwned q.inner.first m)` for a borrowed `q`
whose second field is a pair: it projects the inner pair `i` of `q`, the first field `f` of `i`,
and passes `f` to `pickOwned`, which drops its first argument. The checks are kernel evaluations
of `deepSetsModule`, the module check of `MpzGhost.Framed.deepSetsModuleBodiesRefineOn`:

* it accepts the module at the lists with `f` at depth `0`, `i` at depth `1` and `q` at depth `2`
  (`accepted`): `i` is a projected object that the body writes, which the lists of big locals and
  projected objects do not allow;
* it rejects the module without the depth `2` of `q` (`rejected_shallow`): the projection
  `let i := q.inner` asks for it;
* at the same lists it rejects the body that writes the inner pair by a call of `inner`, a
  function outside the list of names (`rejected_call`): a `let` that writes a local of depth `1`
  has to be a projection.

The compiled `deepSetsOf` finds lists at which the module of `innerFirstZero` passes, and the
module of `innerCallZero` fails at the lists that it finds for it (the `#guard`s at the end).
-/

namespace CertiLeanTest.Heap.DeepSets

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Runtime

/-- The type of every local. -/
def ty : Expr := .const `obj []

/-- The local named `s`. -/
def local_ (s : String) : FVarId := ⟨.str .anonymous s⟩

/-- `let x := v; k`. -/
def letD (x : FVarId) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := x, binderName := x.name, type := ty, value := v } k

/-- A parameter, borrowed if `borrow`. -/
def param (x : FVarId) (borrow : Bool) : Param .impure :=
  { fvarId := x, binderName := x.name, type := ty, borrow := borrow }

/-- A declaration with a body. -/
def decl (name : Name) (params : Array (Param .impure)) (code : Code .impure) : Decl .impure :=
  { name := name, levelParams := [], type := ty, params := params, value := .code code,
    inlineAttr? := none }

/-- `pickOwned a m`: drops its owned first argument and returns `m`. -/
def pickOwned : Decl .impure :=
  decl `pickOwned #[param (local_ "a") false, param (local_ "m") true]
    (.dec (local_ "a") 1 true false none (.return (local_ "m")))

/-- `isZeroNat n` (only its name and parameter matter). -/
def isZeroNat : Decl .impure :=
  decl `isZeroNat #[param (local_ "n") true] (.return (local_ "n"))

/-- The body after the projections `i` and `f`: `isZeroNat (pickOwned f m)`. -/
def tail : Code .impure :=
  letD (local_ "r") (.fap `pickOwned #[.fvar (local_ "f"), .fvar (local_ "m")]) <|
    letD (local_ "b") (.fap `isZeroNat #[.fvar (local_ "r")]) <| .return (local_ "b")

/-- `innerFirstZero q m`: `isZeroNat (pickOwned q.inner.first m)`. -/
def innerFirstZero : Decl .impure :=
  decl `innerFirstZero #[param (local_ "q") true, param (local_ "m") true]
    (letD (local_ "i") (.oproj 1 (local_ "q")) <|
      letD (local_ "f") (.oproj 0 (local_ "i")) tail)

/-- `innerCallZero q m`: the inner pair is the result of a call of `inner`. -/
def innerCallZero : Decl .impure :=
  decl `innerCallZero #[param (local_ "q") true, param (local_ "m") true]
    (letD (local_ "i") (.fap `inner #[.fvar (local_ "q")]) <|
      letD (local_ "f") (.oproj 0 (local_ "i")) tail)

/-- The lists of `pickOwned` and `isZeroNat`. -/
def members : DeepSets := [(`pickOwned, [(local_ "a", 0)]), (`isZeroNat, [])]

theorem accepted :
    deepSetsModule [innerFirstZero, pickOwned, isZeroNat]
      ((`innerFirstZero, [(local_ "f", 0), (local_ "i", 1), (local_ "q", 2)]) :: members)
      [] = true := by
  decide +kernel

theorem rejected_shallow :
    deepSetsModule [innerFirstZero, pickOwned, isZeroNat]
      ((`innerFirstZero, [(local_ "f", 0), (local_ "i", 1)]) :: members) [] = false := by
  decide +kernel

theorem rejected_call :
    deepSetsModule [innerCallZero, pickOwned, isZeroNat]
      ((`innerCallZero, [(local_ "f", 0), (local_ "i", 1), (local_ "q", 2)]) :: members)
      [] = false := by
  decide +kernel

#guard deepSetsModule [innerFirstZero, pickOwned, isZeroNat]
  (deepSetsOf [innerFirstZero, pickOwned, isZeroNat] []) []

#guard !deepSetsModule [innerCallZero, pickOwned, isZeroNat]
  (deepSetsOf [innerCallZero, pickOwned, isZeroNat] []) []

end CertiLeanTest.Heap.DeepSets
