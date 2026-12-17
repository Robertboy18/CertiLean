/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigResults
import CertiLean.Runtime.Contract.TaggedBoxDrops

/-!
# Counted drops of tagged scalar boxes

`countedBigLetsModuleWithBoxes` extends the local admissibility test with boxes of UInt8,
UInt16 and UInt32. Its syntactic soundness theorem exposes that extra case without changing
`bigLetValue`, `countedBigLetsModule` or the big-result name solver. The semantic theorem
`bigLets_of_resultsWithBoxes` requires the actual `BoxingRefinement` and uses
`BigLet.of_taggedBox` under the call relation of the body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- A box whose source type has a tagged representation under concrete boxing. -/
def taggedBoxLetValue : LetValue .impure → Bool
  | .box sourceType _ => taggedBoxType? sourceType
  | _ => false

/-- The accepted type is the source type carried by `.box`, not the let result type. -/
theorem taggedBoxLetValue_sound {value : LetValue .impure}
    (tagged : taggedBoxLetValue value = true) :
    ∃ sourceType sourceId, value = .box sourceType sourceId ∧
      taggedBoxType? sourceType = true := by
  cases value with
  | box sourceType sourceId => exact ⟨sourceType, sourceId, rfl, tagged⟩
  | _ => simp [taggedBoxLetValue] at tagged

/-- Every counted let is fresh for `drops`, passes the generic big-value test, calls a selected
name, or boxes one of the concrete tagged scalar types. -/
def countedBigLetsWithBoxes (P : List (Decl .impure)) (names : List Name)
    (drops : List FVarId) (code : Code .impure) : Bool :=
  (ContractLine.countedLets code).all fun declaration =>
    (drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
      CertiLean.Runtime.bigLetValue P declaration.value ||
      (match declaration.value with
      | .fap name _ => names.contains name
      | _ => false)) ||
      taggedBoxLetValue declaration.value

/-- The box-aware test exposes its four alternatives without making a runtime assumption. -/
theorem countedBigLetsWithBoxes_sound {P : List (Decl .impure)} {names : List Name}
    {drops : List FVarId} {code : Code .impure}
    (checked : countedBigLetsWithBoxes P names drops code = true) :
    ∀ declaration ∈ ContractLine.countedLets code,
      (∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) ∨
        CertiLean.Runtime.bigLetValue P declaration.value = true ∨
        (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
        ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
          taggedBoxType? sourceType = true := by
  intro declaration member
  have test := List.all_eq_true.mp checked declaration member
  simp only [Bool.or_eq_true] at test
  rcases test with ((fresh | big) | call) | boxed
  · exact .inl fun objectId found => of_decide_eq_true (List.all_eq_true.mp fresh objectId found)
  · exact .inr (.inl big)
  · refine .inr (.inr (.inl ?_))
    split at call
    · next callee arguments value_eq =>
        exact ⟨callee, arguments, value_eq, List.contains_iff_mem.mp call⟩
    · cases call
  · exact .inr (.inr (.inr (taggedBoxLetValue_sound boxed)))

/-- Check every body at the locals it drops or passes to a declaration of `P`. -/
def countedBigLetsModuleWithBoxes (P : List (Decl .impure)) (names : List Name) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code =>
        countedBigLetsWithBoxes P names (countedDecIds code ++ countedCallIds P code) code
    | _ => true

/-- Each actual counted let of an accepted module satisfies one of the four local conditions. -/
theorem countedBigLetsModuleWithBoxes_sound {P : List (Decl .impure)} {names : List Name}
    (checked : countedBigLetsModuleWithBoxes P names = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        (∀ objectId ∈ countedDecIds code ++ countedCallIds P code,
          objectId.name ≠ declaration.fvarId.name) ∨
          CertiLean.Runtime.bigLetValue P declaration.value = true ∨
          (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
          ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
            taggedBoxType? sourceType = true := by
  intro d member code value_eq
  have test := List.all_eq_true.mp checked d member
  rw [value_eq] at test
  exact countedBigLetsWithBoxes_sound test

/-- The local big-result argument also admits tagged boxes when the actual primitive boxing
fields refine the concrete runtime. The existing `bigResultBody` premise is unchanged. -/
theorem bigLets_of_resultsWithBoxes {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (callsBig :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        prim name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address)
    (primKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        prim name arguments state state' result →
          CertiLean.Runtime.State.KeepsBigBelow state state')
    (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
            ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
              taggedBoxType? sourceType = true)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (R : Source.CallRel (CertiLean.Runtime.model primitives))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds code ++ ids code) declaration := by
  intro d member code value declaration found
  rcases bigLets d member code value declaration found with
    fresh | big | ⟨callee, _, value_eq, named⟩ | ⟨sourceType, sourceId, value_eq, tagged⟩
  · exact CertiLean.Runtime.BigLet.of_fresh fresh
  · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed big
      fun name _ _ => @callsBig name
  · cases inModule : P.any fun d => d.name == callee
    · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed
        (by rw [value_eq]; simp only [CertiLean.Runtime.bigLetValue, inModule]; rfl)
        fun name _ _ => @callsBig name
    · exact CertiLean.Runtime.BigLet.of_resultsBig
        (fun _ _ _ _ _ called =>
          bigResult_closedCallWith literal_eq callsBig primKeep primitivesKeep free bodies
            (closed _ _ _ _ _ called))
        value_eq named fun fvarId argument =>
          List.mem_append_right _
            (results d member code value declaration found callee _ value_eq named inModule
              fvarId argument)
  · exact CertiLean.Runtime.BigLet.of_taggedBox
      (primitives := { primitives with call := R })
      ⟨boxing.box, boxing.unbox⟩ value_eq tagged

end CertiLean.CompCert.V318.Concrete.Runtime
