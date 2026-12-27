/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.FieldShaped
public import CertiLean.Simulation.Concrete.Heap.ShapedCalls

import all Lean.Compiler.LCNF.Basic

/-!
# Calls on projected fields of claimed parameters

`codeShapeOk` gives no shape to a local bound by an object projection, so a body that passes a
field of a parameter to a function of the module fails it whenever the callee needs a shape of
that argument. The claims of a parameter (`ClaimContext`, `FieldInvariant`) say which shapes its
fields have. This module checks bodies under claims and proves that their calls are on shaped
arguments:

* `codeClaimShapeOk P signature shapes claims result`: a prefix of object projections whose
  shapes and claims follow from the claims of the projected local (`projectionClaimed`), scalar
  and `USize` projections without shape or claim, and `cases`, ending in bodies accepted by
  `codeShapeOk`;
* `FieldInvariant.exec_shapedCalls`: every run of a body accepted by `codeClaimShapeOk` from a
  state with `FieldInvariant shapes claims`, with the concrete literal and boxing relations and
  shaped calls, is a run under `shapedCalls P signature` of its call relation, with the same
  result;
* `codeClaimShapeOk_of_codeShapeOk`: at the claim context without claims, every body accepted by
  `codeShapeOk` is accepted.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

mutual
/-- The checker of a body under the witness `shapes` and the claims `claims` with result shape
`result`: a `let y := proj[i] x` whose shape and claims follow from those of `x`
(`projectionClaimed`), a scalar or `USize` projection whose destination has no shape and no
claim, or a `cases`, each followed by a checked body; any other body is checked by
`codeShapeOk`. The code of a constructor alternative `ctorAlt info` of a `cases` on `discriminant`
is checked under `narrowAt shapes discriminant info.cidx`, with the same claims. -/
def codeClaimShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (claims : ClaimContext) (result : Option ObjectShape) :
    Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .oproj index object =>
          projectionClaimed shapes claims declaration.fvarId index object &&
            codeClaimShapeOk P signature shapes claims result next
      | .sproj .. | .uproj .. =>
          (shapes declaration.fvarId).isNone && (claims declaration.fvarId).isEmpty &&
            codeClaimShapeOk P signature shapes claims result next
      | _ => codeShapeOk P signature shapes result (.let declaration next)
  | .cases ⟨_, _, discriminant, alternatives⟩ =>
      altsClaimShapeOk P signature shapes claims discriminant result alternatives
  | code => codeShapeOk P signature shapes result code
  termination_by structural code => code

/-- Every alternative of a `cases` on `discriminant` is checked under claims. -/
def altsClaimShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (claims : ClaimContext) (discriminant : FVarId)
    (result : Option ObjectShape) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ =>
      altListClaimShapeOk P signature shapes claims discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- Every alternative of the list of a `cases` on `discriminant` is checked under claims. -/
def altListClaimShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (claims : ClaimContext) (discriminant : FVarId)
    (result : Option ObjectShape) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      altClaimShapeOk P signature shapes claims discriminant result alternative &&
        altListClaimShapeOk P signature shapes claims discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- The code of an alternative of a `cases` on `discriminant` is checked under claims, a
constructor alternative `ctorAlt info` under `narrowAt shapes discriminant info.cidx`. -/
def altClaimShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (claims : ClaimContext) (discriminant : FVarId)
    (result : Option ObjectShape) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ =>
      codeClaimShapeOk P signature (narrowAt shapes discriminant info.cidx) claims result code
  | .default code => codeClaimShapeOk P signature shapes claims result code
  termination_by structural alternative => alternative
end

/-- If `altListClaimShapeOk` accepts a list of alternatives of a `cases` on `discriminant`,
`codeClaimShapeOk` accepts the code of each of them under its witness (`altShapes`) and the same
claims. -/
theorem altListClaimShapeOk_mem {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {claims : ClaimContext} {discriminant : FVarId}
    {result : Option ObjectShape} :
    ∀ {alternatives : List (Alt .impure)},
      altListClaimShapeOk P signature shapes claims discriminant result alternatives = true →
        ∀ alternative ∈ alternatives,
          codeClaimShapeOk P signature (altShapes shapes discriminant alternative) claims result
            alternative.getCode = true
  | [], _, _, member => nomatch member
  | head :: tail, checked, alternative, member => by
      simp only [altListClaimShapeOk, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · cases alternative with
        | alt _ _ _ impure => cases impure
        | ctorAlt _ code _ =>
            simpa only [altClaimShapeOk, altShapes, Alt.getCode] using checked.1
        | default code => simpa only [altClaimShapeOk, altShapes, Alt.getCode] using checked.1
      · exact altListClaimShapeOk_mem checked.2 alternative member

/-- If `codeClaimShapeOk` accepts a `cases`, it accepts the code of each of its alternatives under
its witness (`altShapes` of the discriminant) and the same claims. -/
theorem codeClaimShapeOk_cases {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {claims : ClaimContext} {result : Option ObjectShape}
    {casesValue : Cases .impure}
    (checked : codeClaimShapeOk P signature shapes claims result (.cases casesValue) = true) :
    ∀ alternative ∈ casesValue.alts.toList,
      codeClaimShapeOk P signature (altShapes shapes casesValue.discr alternative) claims result
        alternative.getCode = true := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := casesValue
  simp only [codeClaimShapeOk, altsClaimShapeOk] at checked
  exact altListClaimShapeOk_mem checked

/-- One `let` of a body accepted by `codeClaimShapeOk`, from a state with `FieldInvariant`: if the
rest of the run is a run under `shapedCalls` whenever the rest of the body is checked from a state
with the invariant (`next`), so is the whole run. -/
theorem FieldInvariant.letStep_shapedCalls {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : CertiLean.Runtime.Primitives}
    {shapes : ShapeContext} {claims : ClaimContext} {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {joins : JoinEnv} {state state' : (CertiLean.Runtime.model primitives).State}
    {declaration : LetDecl .impure} {value : (CertiLean.Runtime.model primitives).Value}
    {rest : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state declaration.type
      declaration.value state' value)
    (run : Exec (CertiLean.Runtime.model primitives) joins
      ((CertiLean.Runtime.model primitives).write state' declaration.fvarId value) rest outcome)
    (next : codeClaimShapeOk P signature shapes claims result rest = true →
      FieldInvariant shapes claims
        ((CertiLean.Runtime.model primitives).write state' declaration.fvarId value) →
      Exec
        (Source.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call))
        joins ((CertiLean.Runtime.model primitives).write state' declaration.fvarId value) rest
        (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call) outcome))
    (ready : codeClaimShapeOk P signature shapes claims result (.let declaration rest) = true)
    (invariant : FieldInvariant shapes claims state) :
    Exec
      (Source.withCall (CertiLean.Runtime.model primitives)
        (shapedCalls P signature primitives.call))
      joins state (.let declaration rest)
      (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
        (shapedCalls P signature primitives.call) outcome) := by
  simp only [codeClaimShapeOk] at ready
  split at ready
  · rename_i index object valueShape
    simp only [Bool.and_eq_true] at ready
    have lifted :
        EvalLet
          (Source.withCall (CertiLean.Runtime.model primitives)
            (shapedCalls P signature primitives.call))
          state declaration.type declaration.value state' value := by
      rw [valueShape] at evaluation ⊢
      obtain ⟨object, read, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      exact .objectProjection read projection
    exact .letStep lifted
      (next ready.2
        (fieldInvariant_letPreserves_projection valueShape ready.1 _ _ _ invariant evaluation))
  · rename_i valueShape
    simp only [Bool.and_eq_true] at ready
    have letOk : letShapeOk P signature shapes declaration.fvarId declaration.value = true := by
      rw [valueShape]
      exact ready.1.1
    have keeps : state' = state := by
      rw [valueShape] at evaluation
      obtain ⟨_, _, projection⟩ := (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp evaluation
      exact CertiLean.Runtime.ScalarProjection.preservesState projection
    obtain ⟨step, shaped⟩ :=
      letStep_shaped literal boxing calls letOk invariant.heapInvariant evaluation
    have noClaims : claims declaration.fvarId = [] := List.isEmpty_iff.mp ready.1.2
    subst keeps
    exact .letStep (evalLet_shapedCalls letOk invariant.heapInvariant evaluation)
      (next ready.2
        ⟨(invariant.heapInvariant.step step).write shaped,
          invariant.localsClaimed.write (by
            rw [noClaims]
            exact fun _ _ member => nomatch member)⟩)
  · rename_i valueShape
    simp only [Bool.and_eq_true] at ready
    have letOk : letShapeOk P signature shapes declaration.fvarId declaration.value = true := by
      rw [valueShape]
      exact ready.1.1
    have keeps : state' = state := by
      rw [valueShape] at evaluation
      obtain ⟨_, _, projection⟩ := (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp evaluation
      exact CertiLean.Runtime.USizeProjection.preservesState projection
    obtain ⟨step, shaped⟩ :=
      letStep_shaped literal boxing calls letOk invariant.heapInvariant evaluation
    have noClaims : claims declaration.fvarId = [] := List.isEmpty_iff.mp ready.1.2
    subst keeps
    exact .letStep (evalLet_shapedCalls letOk invariant.heapInvariant evaluation)
      (next ready.2
        ⟨(invariant.heapInvariant.step step).write shaped,
          invariant.localsClaimed.write (by
            rw [noClaims]
            exact fun _ _ member => nomatch member)⟩)
  · exact HeapInvariant.exec_shapedCalls literal boxing calls (.letStep evaluation run) ready
      invariant.heapInvariant

/-- **A body checked under claims calls on shaped arguments.** Every run of a body accepted by
`codeClaimShapeOk` from a state with `FieldInvariant shapes claims`, with the concrete literal and
boxing relations and shaped calls (`calls`), is a run under `shapedCalls P signature
primitives.call` with the same result. -/
theorem FieldInvariant.exec_shapedCalls {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {claims : ClaimContext} {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    codeClaimShapeOk P signature shapes claims result code = true →
      FieldInvariant shapes claims state →
      Exec
        (Source.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call))
        joins state code
        (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call) outcome) := by
  induction execution generalizing shapes with
  | letStep evaluation run next =>
      intro ready invariant
      exact FieldInvariant.letStep_shapedCalls literal boxing calls evaluation run next ready
        invariant
  | joinPoint => intro ready; simp [codeClaimShapeOk, codeShapeOk] at ready
  | jump => intro ready; simp [codeClaimShapeOk, codeShapeOk] at ready
  | cases discriminant tag selection _ body =>
      intro ready invariant
      obtain ⟨alternative, member, rfl, selected⟩ :=
        invariant.heapInvariant.selected discriminant
          (CertiLean.Runtime.Value.caseTag?_of_readTag? tag) selection
      exact .cases discriminant tag selection
        (body (codeClaimShapeOk_cases ready alternative member)
          ⟨selected, invariant.localsClaimed⟩)
  | «return» read => intro _ _; exact .return read
  | unreachable => intro _ _; exact .unreachable
  | objectSet first second set run _ =>
      intro ready invariant
      exact HeapInvariant.exec_shapedCalls literal boxing calls (.objectSet first second set run)
        (by simpa only [codeClaimShapeOk] using ready) invariant.heapInvariant
  | usizeSet first second set run _ =>
      intro ready invariant
      exact HeapInvariant.exec_shapedCalls literal boxing calls (.usizeSet first second set run)
        (by simpa only [codeClaimShapeOk] using ready) invariant.heapInvariant
  | scalarSet first second set run _ =>
      intro ready invariant
      exact HeapInvariant.exec_shapedCalls literal boxing calls (.scalarSet first second set run)
        (by simpa only [codeClaimShapeOk] using ready) invariant.heapInvariant
  | setTag => intro ready; simp [codeClaimShapeOk, codeShapeOk] at ready
  | increment first increment run _ =>
      intro ready invariant
      exact HeapInvariant.exec_shapedCalls literal boxing calls (.increment first increment run)
        (by simpa only [codeClaimShapeOk] using ready) invariant.heapInvariant
  | decrement => intro ready; simp [codeClaimShapeOk, codeShapeOk] at ready
  | delete => intro ready; simp [codeClaimShapeOk, codeShapeOk] at ready

mutual
/-- At the claim context without claims, `codeClaimShapeOk` accepts every body that
`codeShapeOk` accepts: a projection destination without a shape has no claim to follow. -/
theorem codeClaimShapeOk_of_codeShapeOk {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {result : Option ObjectShape} :
    (code : Code .impure) → codeShapeOk P signature shapes result code = true →
      codeClaimShapeOk P signature shapes (fun _ => []) result code = true
  | .let declaration next, checked => by
      have checked' := checked
      simp only [codeShapeOk, Bool.and_eq_true] at checked'
      obtain ⟨letOk, nextOk⟩ := checked'
      have recursive := codeClaimShapeOk_of_codeShapeOk next nextOk
      simp only [codeClaimShapeOk]
      split
      · rename_i valueShape
        rw [valueShape] at letOk
        simp only [letShapeOk] at letOk
        cases found : shapes declaration.fvarId with
        | none => simp [projectionClaimed, found, recursive]
        | some shape =>
            rw [found] at letOk
            simp [projectionClaimed, found, letOk, recursive]
      · rename_i valueShape
        rw [valueShape] at letOk
        simp only [letShapeOk] at letOk
        simp [letOk, recursive]
      · rename_i valueShape
        rw [valueShape] at letOk
        simp only [letShapeOk] at letOk
        simp [letOk, recursive]
      · exact checked
  | .cases ⟨_, _, _, alternatives⟩, checked => by
      simp only [codeShapeOk] at checked
      simp only [codeClaimShapeOk]
      exact altsClaimShapeOk_of_altsShapeOk alternatives checked
  | .jp .., checked => by simp [codeShapeOk] at checked
  | .jmp .., checked => by simp [codeShapeOk] at checked
  | .fun .., checked => by simp [codeShapeOk] at checked
  | .setTag .., checked => by simp [codeShapeOk] at checked
  | .dec .., checked => by simp [codeShapeOk] at checked
  | .del .., checked => by simp [codeShapeOk] at checked
  | .return .., checked => by simpa only [codeClaimShapeOk] using checked
  | .unreach .., checked => by simpa only [codeClaimShapeOk] using checked
  | .oset .., checked => by simpa only [codeClaimShapeOk] using checked
  | .uset .., checked => by simpa only [codeClaimShapeOk] using checked
  | .sset .., checked => by simpa only [codeClaimShapeOk] using checked
  | .inc .., checked => by simpa only [codeClaimShapeOk] using checked
  termination_by structural code => code

/-- `altsShapeOk` gives `altsClaimShapeOk` at the claim context without claims. -/
theorem altsClaimShapeOk_of_altsShapeOk {P : List (Decl .impure)}
    {signature : ShapeSignature} {shapes : ShapeContext} {discriminant : FVarId}
    {result : Option ObjectShape} :
    (alternatives : Array (Alt .impure)) →
      altsShapeOk P signature shapes discriminant result alternatives = true →
      altsClaimShapeOk P signature shapes (fun _ => []) discriminant result alternatives = true
  | ⟨alternatives⟩, checked => by
      simp only [altsShapeOk] at checked
      simp only [altsClaimShapeOk]
      exact altListClaimShapeOk_of_altListShapeOk alternatives checked
  termination_by structural alternatives => alternatives

/-- `altListShapeOk` gives `altListClaimShapeOk` at the claim context without claims. -/
theorem altListClaimShapeOk_of_altListShapeOk {P : List (Decl .impure)}
    {signature : ShapeSignature} {shapes : ShapeContext} {discriminant : FVarId}
    {result : Option ObjectShape} :
    (alternatives : List (Alt .impure)) →
      altListShapeOk P signature shapes discriminant result alternatives = true →
      altListClaimShapeOk P signature shapes (fun _ => []) discriminant result alternatives =
        true
  | [], _ => rfl
  | alternative :: alternatives, checked => by
      simp only [altListShapeOk, Bool.and_eq_true] at checked
      simp only [altListClaimShapeOk, Bool.and_eq_true]
      exact ⟨altClaimShapeOk_of_altShapeOk alternative checked.1,
        altListClaimShapeOk_of_altListShapeOk alternatives checked.2⟩
  termination_by structural alternatives => alternatives

/-- `altShapeOk` gives `altClaimShapeOk` at the claim context without claims. -/
theorem altClaimShapeOk_of_altShapeOk {P : List (Decl .impure)}
    {signature : ShapeSignature} {shapes : ShapeContext} {discriminant : FVarId}
    {result : Option ObjectShape} :
    (alternative : Alt .impure) →
      altShapeOk P signature shapes discriminant result alternative = true →
      altClaimShapeOk P signature shapes (fun _ => []) discriminant result alternative = true
  | .alt .., checked => by simp [altShapeOk] at checked
  | .ctorAlt _ code _, checked => by
      simp only [altShapeOk] at checked
      simp only [altClaimShapeOk]
      exact codeClaimShapeOk_of_codeShapeOk code checked
  | .default code, checked => by
      simp only [altShapeOk] at checked
      simp only [altClaimShapeOk]
      exact codeClaimShapeOk_of_codeShapeOk code checked
  termination_by structural alternative => alternative
end

end CertiLean.Simulation.Concrete.Heap
