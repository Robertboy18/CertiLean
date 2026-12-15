/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigResults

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
