/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Big.Results

section

/-!
# Calls whose results are big numbers

Instances of `bigResultBody`, `countedBigLets` and `bigResult_closedCall`:

* `doubleDeclaration`, `double x := let r := Nat.add x x; return r`: its body passes
  `bigResultBody` in the module `doubleModule = [doubleDeclaration]` at the names `[double]`
  (`doubleBody_bigResultBody`), so every closed call of `double` over the source primitives from
  a state below its heap frontier on big arguments returns a big number (`double_resultsBig`);
* `quadBody`, `let y := double x; let z := double y; dec y 1 true false none; return z`: its
  dropped `y` is bound by a call of a declaration of the module, which `bigLetValue` rejects;
  `countedBigLets` accepts it at the names `[double]` (`quadBody_countedBigLets`) and rejects it
  at no names, so `quadBody_bigLets` is the premise `bigLets` of
  `MpzGhost.Framed.countedDropsCallsRefineOn` for this body at the names `[double]`;
* `mixedModule`, with `double`, `quad`, `str := let s := "a"; return s` and
  `viaStr := let t := str; return t`: `bigResultNames` keeps `double` and `quad`
  (`mixedModule_bigResultNames`), and `bigResultMembers` holds at them by the general
  `bigResultNames_members` (`mixedModule_bodies`); `countedBigLetsModule` holds at them by `rfl`
  (`mixedModule_bigLets`).

They are examples; the theorems they instantiate hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.BigResults

/-- The parameter `x : Nat` of `double`. -/
def doubleParameter : Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := .const ``Nat []
  borrow := false

/-- `let r := Nat.add x x; return r`. -/
def doubleBody : Code .impure :=
  .let
    { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Nat [],
      value := .fap ``Nat.add #[.fvar ⟨`x⟩, .fvar ⟨`x⟩] }
    (.return ⟨`r⟩)

/-- `double x := let r := Nat.add x x; return r`. -/
def doubleDeclaration : Decl .impure where
  name := `double
  levelParams := []
  type := .const ``Nat []
  params := #[doubleParameter]
  value := .code doubleBody
  inlineAttr? := none

/-- The module of `double`. -/
def doubleModule : List (Decl .impure) := [doubleDeclaration]

/-- The body of `double` returns a `bigLetValue`, so it passes `bigResultBody` at `[double]`. -/
theorem doubleBody_bigResultBody : bigResultBody doubleModule [`double] doubleBody = true := rfl

/-- Every declaration of `doubleModule` named `double` passes `bigResultBody` at `[double]`
(`bigResultMembers_sound`). -/
theorem doubleModule_bodies :
    ∀ d ∈ doubleModule, d.name ∈ [`double] → ∀ code, d.value = .code code →
      bigResultBody doubleModule [`double] code = true :=
  bigResultMembers_sound rfl

/-- The body of `double` has no `del`. -/
theorem doubleModule_free :
    ∀ d ∈ doubleModule, ∀ body, d.value = .code body → CertiLean.DelFree body := by
  intro d member body value_eq
  simp only [doubleModule, List.mem_singleton] at member
  subst member
  cases value_eq
  exact .let .return

/-- **The closed calls of `double` return big numbers** from a state below its heap frontier on
big arguments (`bigResult_closedCall` at `doubleModule_bodies`). -/
theorem double_resultsBig {arguments : List Value} {state finalState : State} {result : Value}
    (called :
      Source.closedCall (rt := model Source.Model.prims) doubleModule Source.Model.prims.call
        Source.Model.enter Source.Model.leave `double arguments state finalState result)
    (bounded : state.HeapBelowNext) (big : state.BigValues arguments) {address : Address}
    (heap : result = .heap address) : finalState.BigAt address :=
  bigResult_closedCall rfl rfl Source.Model.prims_keepsBig doubleModule_free doubleModule_bodies
    called (List.mem_singleton_self _) bounded big heap

/-- `let y := double x; let z := double y; dec y 1 true false none; return z`. -/
def quadBody : Code .impure :=
  .let
    { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
      value := .fap `double #[.fvar ⟨`x⟩] }
    (.let
      { fvarId := ⟨`z⟩, binderName := `z, type := .const ``Nat [],
        value := .fap `double #[.fvar ⟨`y⟩] }
      (.dec ⟨`y⟩ 1 true false none (.return ⟨`z⟩)))

/-- The two calls of `quadBody` are calls of the declaration `double` of `doubleModule`, so their
locals `x` and `y` are the locals of the calls of the module (`countedCallIds`); in the empty
module they are calls of primitives, which refine from all arguments, and the list is empty. -/
theorem quadBody_callIds :
    countedCallIds doubleModule quadBody = [⟨`x⟩, ⟨`y⟩] ∧ countedCallIds [] quadBody = [] :=
  ⟨rfl, rfl⟩

/-- `countedBigLets` accepts `quadBody` at the names `[double]`. -/
theorem quadBody_countedBigLets :
    countedBigLets doubleModule [`double]
      (countedDecIds quadBody ++ countedCallIds doubleModule quadBody) quadBody = true :=
  rfl

/-- Without the names `[double]`, the dropped `y` bound by a call of `double` is rejected. -/
example :
    countedBigLets doubleModule []
      (countedDecIds quadBody ++ countedCallIds doubleModule quadBody) quadBody = false :=
  rfl

/-- The premise `bigLets` of `MpzGhost.Framed.countedDropsCallsRefineOn` for `quadBody` in
`doubleModule` at the names `[double]` (`countedBigLets_sound`). -/
theorem quadBody_bigLets :
    ∀ declaration ∈ ContractLine.countedLets quadBody,
      (∀ objectId ∈ countedDecIds quadBody ++ countedCallIds doubleModule quadBody,
        objectId.name ≠ declaration.fvarId.name) ∨
        bigLetValue doubleModule declaration.value = true ∨
        ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ [`double] :=
  countedBigLets_sound quadBody_countedBigLets

/-- `quad x := let y := double x; let z := double y; dec y 1 true false none; return z`. -/
def quadDeclaration : Decl .impure where
  name := `quad
  levelParams := []
  type := .const ``Nat []
  params := #[doubleParameter]
  value := .code quadBody
  inlineAttr? := none

/-- `str := let s := "a"; return s`: it returns a string literal, not a big number. -/
def strDeclaration : Decl .impure where
  name := `str
  levelParams := []
  type := .const ``String []
  params := #[]
  value := .code
    (.let { fvarId := ⟨`s⟩, binderName := `s, type := .const ``String [], value := .lit (.str "a") }
      (.return ⟨`s⟩))
  inlineAttr? := none

/-- `viaStr := let t := str; return t`: it returns the result of `str`. -/
def viaStrDeclaration : Decl .impure where
  name := `viaStr
  levelParams := []
  type := .const ``String []
  params := #[]
  value := .code
    (.let { fvarId := ⟨`t⟩, binderName := `t, type := .const ``String [], value := .fap `str #[] }
      (.return ⟨`t⟩))
  inlineAttr? := none

/-- The module of `double`, `quad`, `str` and `viaStr`. -/
def mixedModule : List (Decl .impure) :=
  [doubleDeclaration, quadDeclaration, strDeclaration, viaStrDeclaration]

/-- `bigResultNames` keeps `double` and `quad`, removes `str` in its first round and `viaStr`,
which calls `str`, in its second. -/
theorem mixedModule_bigResultNames : bigResultNames mixedModule = [`double, `quad] := rfl

/-- The module passes `bigResultMembers` at the names that `bigResultNames` keeps
(`bigResultNames_members`), so the closed calls of `double` and `quad` return big numbers
(`bigResult_closedCall`). -/
theorem mixedModule_bodies :
    ∀ d ∈ mixedModule, d.name ∈ bigResultNames mixedModule → ∀ code, d.value = .code code →
      bigResultBody mixedModule (bigResultNames mixedModule) code = true :=
  bigResultMembers_sound (bigResultNames_members mixedModule)

/-- Every body of the module passes `countedBigLets` at the names that `bigResultNames` keeps, so
the module satisfies the premise `bigLets` of `MpzGhost.Framed.countedDropsCallsRefineOn` at
them (`countedBigLetsModule_sound`). -/
theorem mixedModule_bigLets :
    ∀ d ∈ mixedModule, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        (∀ objectId ∈ countedDecIds code ++ countedCallIds mixedModule code,
          objectId.name ≠ declaration.fvarId.name) ∨
          bigLetValue mixedModule declaration.value = true ∨
          ∃ callee arguments, declaration.value = .fap callee arguments ∧
            callee ∈ bigResultNames mixedModule :=
  countedBigLetsModule_sound (names := bigResultNames mixedModule) rfl

end CertiLeanTest.Heap.BigResults

#print axioms CertiLeanTest.Heap.BigResults.doubleBody_bigResultBody
#print axioms CertiLeanTest.Heap.BigResults.doubleModule_bodies
#print axioms CertiLeanTest.Heap.BigResults.doubleModule_free
#print axioms CertiLeanTest.Heap.BigResults.double_resultsBig
#print axioms CertiLeanTest.Heap.BigResults.quadBody_countedBigLets
#print axioms CertiLeanTest.Heap.BigResults.quadBody_bigLets
#print axioms CertiLeanTest.Heap.BigResults.mixedModule_bigResultNames
#print axioms CertiLeanTest.Heap.BigResults.mixedModule_bodies
#print axioms CertiLeanTest.Heap.BigResults.mixedModule_bigLets

end

section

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

end
