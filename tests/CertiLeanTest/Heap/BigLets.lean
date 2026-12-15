/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigResults

/-!
# `let`s that evaluate to big numbers

Instances of `CertiLean.Runtime.bigLetValue` and `CertiLean.Runtime.BigLet.of_bigLetValue`:

* `bigLetValue` accepts the literals other than strings and the full applications of names that
  no declaration of the module has, and rejects strings, erased values and projections;
* `sumDropBody`, `let y := Nat.add x x; let z := f y; dec y 1 true false none; return z`: its
  `let` destination `y` is dropped, so it is not fresh, and its value is a `bigLetValue []`; the
  call of `f` is a call of a primitive in the empty module (no local of a call of the module,
  `countedCallIds`); `z` is fresh, and the test `countedBigLets` accepts the body
  (`sumDropBody_countedBigLets`, `sumDropBody_bigLets`: the premise `bigLets` of
  `MpzGhost.Framed.countedDropsCallsRefineOn` for this body); `stringDropBody`, which drops a
  string literal, is rejected;
* `sumDeclaration_bigLet`: the `let` of `y` is a `BigLet` under the closed calls of the empty
  module over the source primitives (`BigLet.of_bigLetValue`), and `sumDeclaration_bigLetArray`
  over the source primitives with the `Array` calls (`BigLet.of_bigLetValueArray`: `Nat.add` is
  no operation of the `Array` table, `immediateLetValue`); `immediateLetValue` rejects a call of
  `Array.push` and accepts one of `Array.size`.
* `sumDropBody_immediateBigLets`, `sumDropBody_arrayBigLets`: the test `immediateBigLets` accepts
  `sumDropBody`, so each of its `let`s is a `BigLet` over the `Array` calls
  (`BigLet.of_immediateBigLets`); `pushDropBody`, which drops the result of `Array.push`, passes
  `countedBigLets` and is rejected by `immediateBigLets`.

They are examples; the theorems they instantiate hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.BigLets

example : bigLetValue [] (.lit (.nat 5)) = true := rfl
example : bigLetValue [] (.fap ``Nat.add #[.fvar ⟨`x⟩, .fvar ⟨`x⟩]) = true := rfl
example : bigLetValue [] (.lit (.str "a")) = false := rfl
example : bigLetValue [] .erased = false := rfl
example : bigLetValue [] (.oproj 0 ⟨`x⟩) = false := rfl
example :
    immediateLetValue (.fap Source.Model.ArrayOp.push.name #[.fvar ⟨`a⟩, .fvar ⟨`x⟩]) = false := by
  decide +kernel
example : immediateLetValue (.fap Source.Model.ArrayOp.size.name #[.fvar ⟨`a⟩]) = true := by
  decide +kernel

/-- `let y := Nat.add x x`. -/
def sumDeclaration : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
    value := .fap ``Nat.add #[.fvar ⟨`x⟩, .fvar ⟨`x⟩] }

/-- `let z := f y`. -/
def callDeclaration : LetDecl .impure :=
  { fvarId := ⟨`z⟩, binderName := `z, type := .const ``Nat [],
    value := .fap `f #[.fvar ⟨`y⟩] }

/-- `let y := Nat.add x x; let z := f y; dec y 1 true false none; return z`. -/
def sumDropBody : Code .impure :=
  .let sumDeclaration (.let callDeclaration (.dec ⟨`y⟩ 1 true false none (.return ⟨`z⟩)))

/-- The local `y` of `sumDropBody` is its one dropped local; it is passed to `f`, which no
declaration of the empty module names, so it is no local of a call of that module. -/
theorem sumDropBody_ids :
    countedDecIds sumDropBody = [⟨`y⟩] ∧ countedCallIds [] sumDropBody = [] :=
  ⟨rfl, rfl⟩

/-- The test `countedBigLets` accepts `sumDropBody` in the empty module, so its soundness gives the
premise `bigLets` of `MpzGhost.Framed.countedDropsCallsRefineOn` for this body. -/
theorem sumDropBody_countedBigLets :
    countedBigLets [] [] (countedDecIds sumDropBody ++ countedCallIds [] sumDropBody) sumDropBody =
      true :=
  rfl

/-- `let s := "a"; let z := f s; dec s 1 true false none; return z`: a dropped string literal is
not a big number, so `countedBigLets` rejects the body. -/
def stringDropBody : Code .impure :=
  .let { fvarId := ⟨`s⟩, binderName := `s, type := .const ``String [], value := .lit (.str "a") }
    (.let
      { fvarId := ⟨`z⟩, binderName := `z, type := .const ``Nat [],
        value := .fap `f #[.fvar ⟨`s⟩] }
      (.dec ⟨`s⟩ 1 true false none (.return ⟨`z⟩)))

example :
    countedBigLets [] [] (countedDecIds stringDropBody ++ countedCallIds [] stringDropBody)
      stringDropBody = false :=
  rfl

/-- Each `let` of `sumDropBody` has a fresh destination or a value of `bigLetValue []`: the
premise `bigLets` of `MpzGhost.Framed.countedDropsCallsRefineOn` holds for this body in the empty
module, although the premise that every destination is fresh does not. -/
theorem sumDropBody_bigLets :
    ∀ declaration ∈ ContractLine.countedLets sumDropBody,
      (∀ objectId ∈ countedDecIds sumDropBody ++ countedCallIds [] sumDropBody,
        objectId.name ≠ declaration.fvarId.name) ∨
        bigLetValue [] declaration.value = true ∨
        ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ ([] : List Name) :=
  countedBigLets_sound sumDropBody_countedBigLets

/-- The destination `y` of `sumDropBody` is not fresh. -/
theorem sumDropBody_not_fresh :
    ¬ ∀ declaration ∈ ContractLine.countedLets sumDropBody,
      ∀ objectId ∈ countedDecIds sumDropBody ++ countedCallIds [] sumDropBody,
        objectId.name ≠ declaration.fvarId.name := by
  decide

/-- The `let` of `y` evaluates to big numbers at the dropped `y` under the closed calls of the
empty module over the source primitives with partial application (`BigLet.of_bigLetValue`). -/
theorem sumDeclaration_bigLet :
    BigLet
      { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []) with
        call := Source.closedCall
          (rt := model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []))) []
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [])).call
          Source.Model.enter Source.Model.leave }
      [⟨`y⟩] sumDeclaration :=
  BigLet.of_bigLetValue rfl rfl (fun _ _ _ _ _ called => called) rfl

/-- The `let` of `y` evaluates to big numbers at the dropped `y` under the closed calls of the
empty module over the source primitives with partial application and the `Array` calls
(`BigLet.of_bigLetValueArray`): `Nat.add` is the name of no operation of the table, which the
kernel evaluates (`immediateLetValue_sound`). -/
theorem sumDeclaration_bigLetArray :
    BigLet
      { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []) with
        call := Source.closedCall
          (rt := model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []))) []
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [])).withArrayCalls.call
          Source.Model.enter Source.Model.leave }
      [⟨`y⟩] sumDeclaration :=
  BigLet.of_bigLetValueArray rfl rfl (immediateLetValue_sound (by decide +kernel))
    (fun _ _ _ _ _ called => called) rfl

/-- The test `immediateBigLets` accepts `sumDropBody` in the empty module: its dropped `let` of `y`
is a `bigLetValue []` that `immediateLetValue` accepts. -/
theorem sumDropBody_immediateBigLets :
    immediateBigLets [] (countedDecIds sumDropBody ++ countedCallIds [] sumDropBody) sumDropBody =
      true := by
  decide +kernel

/-- Each `let` of `sumDropBody` evaluates to big numbers at its dropped locals under the closed
calls of the empty module over the source primitives with partial application and the `Array`
calls (`BigLet.of_immediateBigLets`), although the destination `y` is not fresh
(`sumDropBody_not_fresh`). -/
theorem sumDropBody_arrayBigLets :
    ∀ declaration ∈ ContractLine.countedLets sumDropBody,
      BigLet
        { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []) with
          call := Source.closedCall
            (rt := model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls []))) []
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [])).withArrayCalls.call
            Source.Model.enter Source.Model.leave }
        (countedDecIds sumDropBody ++ countedCallIds [] sumDropBody) declaration :=
  fun _ found => BigLet.of_immediateBigLets rfl rfl sumDropBody_immediateBigLets
    (fun _ _ _ _ _ called => called) found

/-- `let a := Array.push b x; dec a 1 true false none; return x`: the dropped `a` is a
`bigLetValue []` (no declaration of the empty module is `Array.push`), so `countedBigLets` accepts
the body, but `Array.push` returns a heap object, so `immediateBigLets` rejects it. -/
def pushDropBody : Code .impure :=
  .let
    { fvarId := ⟨`a⟩, binderName := `a, type := .const ``Array [],
      value := .fap Source.Model.ArrayOp.push.name #[.fvar ⟨`b⟩, .fvar ⟨`x⟩] }
    (.dec ⟨`a⟩ 1 true false none (.return ⟨`x⟩))

example :
    countedBigLets [] [] (countedDecIds pushDropBody ++ countedCallIds [] pushDropBody)
      pushDropBody = true := by
  decide +kernel
example :
    immediateBigLets [] (countedDecIds pushDropBody ++ countedCallIds [] pushDropBody)
      pushDropBody = false := by
  decide +kernel

end CertiLeanTest.Heap.BigLets

#print axioms CertiLeanTest.Heap.BigLets.sumDropBody_ids
#print axioms CertiLeanTest.Heap.BigLets.sumDropBody_bigLets
#print axioms CertiLeanTest.Heap.BigLets.sumDropBody_countedBigLets
#print axioms CertiLeanTest.Heap.BigLets.sumDropBody_not_fresh
#print axioms CertiLeanTest.Heap.BigLets.sumDeclaration_bigLet
#print axioms CertiLeanTest.Heap.BigLets.sumDeclaration_bigLetArray
#print axioms CertiLeanTest.Heap.BigLets.sumDropBody_immediateBigLets
#print axioms CertiLeanTest.Heap.BigLets.sumDropBody_arrayBigLets
