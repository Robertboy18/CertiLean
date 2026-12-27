/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarSet
public import CertiLean.Simulation.Contract.RouteLine

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the contract route with count steps: the test and its `let`s

* `ContractLine.checkCountedWith drops`: whether a body is made of `let`s whose values pass
  `ContractLine.checkValue`, increments, scalar setters, `cases` whose arms pass the test,
  `return`s and `unreachable`s, and, at `drops = true`, generic decrements of one reference;
  `ContractLine.checkCounted` is the test at `drops = false`;
* `ContractLine.countedLets`: the `let` declarations of such a body, in order;
* the arms of a `cases` pass the test and their `let`s are `let`s of the body
  (`ContractLine.checkCountedWith_of_alternativeList`,
  `ContractLine.countedLets_of_mem_alternatives`), and the test is unchanged by the front chain
  of scalar setters on a local (`ContractLine.checkCountedWith_strip`).

The simulation of these bodies is in Simulation/Contract/Counted.lean. Every result holds for every
body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

mutual

/-- Whether a body is made of `let`s whose values pass `ContractLine.checkValue excluded P`,
increments (persistent or not, of any count), scalar setters (`sset`, `uset`), `cases`
whose arms pass the test, `return`s and
`unreachable`s, and, when `drops` is `true`, generic decrements `dec x 1 check false none`.
The body certificate selects the implementation. Its external rule handles both
`lean_dec` and `lean_dec_ref`, while the internal helper requires a checked decrement. -/
def ContractLine.checkCountedWith (drops : Bool) (excluded : List Name) (P : List (Decl .impure)) :
    Code .impure → Bool
  | .return _ | .unreach _ => true
  | .let declaration next =>
      ContractLine.checkValue excluded P declaration.value &&
        ContractLine.checkCountedWith drops excluded P next
  | .inc _ _ _ _ next _ => ContractLine.checkCountedWith drops excluded P next
  | .sset _ _ _ _ _ next _ => ContractLine.checkCountedWith drops excluded P next
  | .uset _ _ _ next _ => ContractLine.checkCountedWith drops excluded P next
  | .dec _ count _ persistent objects next _ =>
      (drops && (count == 1 && !persistent && objects.isNone)) &&
        ContractLine.checkCountedWith drops excluded P next
  | .cases (.mk _ _ _ ⟨alternatives⟩) =>
      ContractLine.checkCountedWithAlternativeList drops excluded P alternatives
  | _ => false

/-- Whether the arm of every alternative of a list passes `ContractLine.checkCountedWith drops`. -/
def ContractLine.checkCountedWithAlternativeList (drops : Bool) (excluded : List Name)
    (P : List (Decl .impure)) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      ContractLine.checkCountedWithAlternative drops excluded P alternative &&
        ContractLine.checkCountedWithAlternativeList drops excluded P alternatives

/-- Whether the arm of an alternative passes `ContractLine.checkCountedWith drops`. -/
def ContractLine.checkCountedWithAlternative (drops : Bool) (excluded : List Name)
    (P : List (Decl .impure)) :
    Alt .impure → Bool
  | .alt _ _ code _ => ContractLine.checkCountedWith drops excluded P code
  | .ctorAlt _ code _ => ContractLine.checkCountedWith drops excluded P code
  | .default code => ContractLine.checkCountedWith drops excluded P code

end

/-- Whether a body passes `ContractLine.checkCountedWith false`: the test of the bodies of the
route without decrements. -/
def ContractLine.checkCounted (excluded : List Name) (P : List (Decl .impure))
    (code : Code .impure) : Bool :=
  ContractLine.checkCountedWith false excluded P code

/-- The arm of every alternative of a list that passes
`ContractLine.checkCountedWithAlternativeList drops` passes
`ContractLine.checkCountedWith drops`. -/
theorem ContractLine.checkCountedWith_of_alternativeList {drops : Bool} {excluded : List Name}
    {P : List (Decl .impure)} :
    ∀ {alternatives : List (Alt .impure)},
      ContractLine.checkCountedWithAlternativeList drops excluded P alternatives = true →
        ∀ alternative ∈ alternatives,
          ContractLine.checkCountedWith drops excluded P alternative.getCode = true
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [ContractLine.checkCountedWithAlternativeList, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · cases alternative <;> exact checked.1
      · exact ContractLine.checkCountedWith_of_alternativeList checked.2 alternative member

/-- The code after the front chain of scalar setters on `target` of a body that passes
`ContractLine.checkCountedWith drops` passes it too (`ScalarSetChain.strip`). -/
theorem ContractLine.checkCountedWith_strip {drops : Bool} {excluded : List Name}
    {P : List (Decl .impure)}
    (target : FVarId) :
    ∀ {code : Code .impure}, ContractLine.checkCountedWith drops excluded P code = true →
      ContractLine.checkCountedWith drops excluded P (ScalarSetChain.strip target code) = true
  | .sset _ _ _ _ _ next _, checked => by
      simp only [ScalarSetChain.strip]
      split
      · exact ContractLine.checkCountedWith_strip target (code := next) checked
      · exact checked
  | .uset _ _ _ next _, checked => by
      simp only [ScalarSetChain.strip]
      split
      · exact ContractLine.checkCountedWith_strip target (code := next) checked
      · exact checked
  | .let .., checked | .fun .., checked | .jp .., checked | .jmp .., checked
  | .cases .., checked | .return .., checked | .unreach .., checked | .oset .., checked
  | .setTag .., checked | .inc .., checked | .dec .., checked | .del .., checked => checked

mutual

/-- The `let` declarations of a body of the contract route with count steps, in order: those of
its straight line of `let`s, increments and scalar setters, and those of the arms of its `cases`
blocks. -/
def ContractLine.countedLets : Code .impure → List (LetDecl .impure)
  | .let declaration next => declaration :: ContractLine.countedLets next
  | .inc _ _ _ _ next _ => ContractLine.countedLets next
  | .sset _ _ _ _ _ next _ => ContractLine.countedLets next
  | .uset _ _ _ next _ => ContractLine.countedLets next
  | .dec _ _ _ _ _ next _ => ContractLine.countedLets next
  | .cases (.mk _ _ _ ⟨alternatives⟩) => ContractLine.countedLetsAlternativeList alternatives
  | _ => []

/-- The `let` declarations of the arms of a list of alternatives (`ContractLine.countedLets`). -/
def ContractLine.countedLetsAlternativeList : List (Alt .impure) → List (LetDecl .impure)
  | [] => []
  | alternative :: alternatives =>
      ContractLine.countedLetsAlternative alternative ++
        ContractLine.countedLetsAlternativeList alternatives

/-- The `let` declarations of the arm of an alternative (`ContractLine.countedLets`). -/
def ContractLine.countedLetsAlternative : Alt .impure → List (LetDecl .impure)
  | .alt _ _ code _ => ContractLine.countedLets code
  | .ctorAlt _ code _ => ContractLine.countedLets code
  | .default code => ContractLine.countedLets code

end

/-- A property of every `let` declaration of a body `let declaration; next` holds at
`declaration` and at every `let` declaration of `next`. -/
theorem ContractLine.countedLets_let {property : LetDecl .impure → Prop}
    {declaration : LetDecl .impure} {next : Code .impure}
    (lets : ∀ letDeclaration ∈ ContractLine.countedLets (.let declaration next),
      property letDeclaration) :
    property declaration ∧
      ∀ letDeclaration ∈ ContractLine.countedLets next, property letDeclaration :=
  ⟨lets declaration (by simp [ContractLine.countedLets]),
    fun letDeclaration member => lets letDeclaration (by simp [ContractLine.countedLets, member])⟩

/-- Every `let` declaration of the arm of an alternative of a list is one of the list
(`ContractLine.countedLetsAlternativeList`). -/
theorem ContractLine.countedLets_of_mem_alternatives :
    ∀ {alternatives : List (Alt .impure)} {alternative : Alt .impure}
      {letDeclaration : LetDecl .impure},
      alternative ∈ alternatives →
        letDeclaration ∈ ContractLine.countedLets alternative.getCode →
          letDeclaration ∈ ContractLine.countedLetsAlternativeList alternatives
  | [], _, _, member, _ => nomatch member
  | head :: tail, alternative, _, member, found => by
      simp only [ContractLine.countedLetsAlternativeList, List.mem_append]
      rcases List.mem_cons.1 member with rfl | member
      · left
        cases alternative <;> exact found
      · exact Or.inr (ContractLine.countedLets_of_mem_alternatives member found)

end CertiLean.CompCert.V318.Concrete.Runtime
