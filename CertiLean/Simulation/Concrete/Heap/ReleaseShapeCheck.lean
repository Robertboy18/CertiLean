/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.DecrementRefinement
public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Simulation.Concrete.Heap.ShapedCalls

import all Lean.Compiler.LCNF.Basic

/-!
# The shape checker through releases

A final `dec` or a `del` frees objects, so the shapes of the locals that read freed cells are lost
after it; the heap stays below its next address. The checker `releaseShapeOk` is `codeShapeOk`
that also accepts `dec` and `del`, and checks the code after them under the empty shape witness
(`ShapeContext.none`: no local has a claimed shape):

* `releaseShapeOk P signature shapes result code`: every `let` is checked by `letShapeOk`, every
  returned local has a claim that implies `result`, the field updates `uset` and `sset` and the
  increments keep the witness, a constructor alternative of a `cases` is checked under
  `narrowAt`, and the code after a `dec` or a `del` is checked under `ShapeContext.none`;
  `oset`, join points, closures and `setTag` are not covered.
* `releaseAltListOk_mem`, `releaseShapeOk_cases`: the alternatives of an accepted `cases` are
  accepted under their witnesses (`altShapes`).
* `HeapInvariant.none`: the invariant under the empty witness is `HeapBelowNext`.
* `HeapInvariant.exec_releaseShapedCalls`: every run of a body accepted by `releaseShapeOk` from
  a state with the heap-shape invariant, with the concrete literal, boxing, decrement and deletion
  relations (`DecrementRefinement`) and shaped calls, is a run under
  `shapedCalls P signature primitives.call` with the same result (each call is made on arguments
  with the parameter shapes of the callee, from a state whose objects lie below `next`).

All statements hold for every module, signature, witness, body and run.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- The empty shape witness: no local has a claimed shape. -/
def ShapeContext.none : ShapeContext := fun _ => Option.none

/-- The invariant under the empty witness holds in every state below its next address. -/
theorem HeapInvariant.none {state : CertiLean.Runtime.State} (below : state.HeapBelowNext) :
    HeapInvariant ShapeContext.none state :=
  ⟨below, fun _ value _ => Shaped.none _ value⟩

mutual
/-- `codeShapeOk` through releases: the code after a `dec` or a `del` is checked under the empty
witness `ShapeContext.none`. -/
def releaseShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (result : Option ObjectShape) : Code .impure → Bool
  | .let declaration next =>
      letShapeOk P signature shapes declaration.fvarId declaration.value &&
        releaseShapeOk P signature shapes result next
  | .cases ⟨_, _, discriminant, alternatives⟩ =>
      releaseAltsOk P signature shapes discriminant result alternatives
  | .return localId => ShapeImplies (shapes localId) result
  | .unreach .. => true
  | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .inc _ _ _ _ next _ => releaseShapeOk P signature shapes result next
  | .dec _ _ _ _ _ next | .del _ next => releaseShapeOk P signature ShapeContext.none result next
  | .oset .. | .jp .. | .jmp .. | .fun .. | .setTag .. => false
  termination_by structural code => code

/-- Every alternative of a `cases` on `discriminant` is checked by `releaseShapeOk`. -/
def releaseAltsOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (discriminant : FVarId) (result : Option ObjectShape) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => releaseAltListOk P signature shapes discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- Every alternative of the list of a `cases` on `discriminant` is checked by `releaseShapeOk`,
a constructor alternative `ctorAlt info` under `narrowAt shapes discriminant info.cidx`. -/
def releaseAltListOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (discriminant : FVarId) (result : Option ObjectShape) :
    List (Alt .impure) → Bool
  | [] => true
  | .alt .. :: _ => false
  | .ctorAlt info code _ :: alternatives =>
      releaseShapeOk P signature (narrowAt shapes discriminant info.cidx) result code &&
        releaseAltListOk P signature shapes discriminant result alternatives
  | .default code :: alternatives =>
      releaseShapeOk P signature shapes result code &&
        releaseAltListOk P signature shapes discriminant result alternatives
  termination_by structural alternatives => alternatives
end

/-- If `releaseAltListOk` accepts a list of alternatives, `releaseShapeOk` accepts the code of
each of them under its witness (`altShapes`) and the same result shape. -/
theorem releaseAltListOk_mem {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {discriminant : FVarId} {result : Option ObjectShape} :
    ∀ {alternatives : List (Alt .impure)},
      releaseAltListOk P signature shapes discriminant result alternatives = true →
        ∀ alternative ∈ alternatives,
          releaseShapeOk P signature (altShapes shapes discriminant alternative) result
            alternative.getCode = true
  | [], _, _, member => nomatch member
  | head :: tail, checked, alternative, member => by
      rcases List.mem_cons.mp member with rfl | later
      · cases alternative with
        | alt _ _ _ impure => cases impure
        | ctorAlt _ code _ =>
            simp only [releaseAltListOk, Bool.and_eq_true] at checked
            simpa only [altShapes, Alt.getCode] using checked.1
        | default code =>
            simp only [releaseAltListOk, Bool.and_eq_true] at checked
            simpa only [altShapes, Alt.getCode] using checked.1
      · cases head with
        | alt _ _ _ impure => cases impure
        | ctorAlt _ _ _ | default _ =>
            simp only [releaseAltListOk, Bool.and_eq_true] at checked
            exact releaseAltListOk_mem checked.2 alternative later

/-- If `releaseShapeOk` accepts a `cases`, it accepts the code of each of its alternatives under
its witness (`altShapes` of the discriminant) and the same result shape. -/
theorem releaseShapeOk_cases {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {result : Option ObjectShape} {casesValue : Cases .impure}
    (checked : releaseShapeOk P signature shapes result (.cases casesValue) = true) :
    ∀ alternative ∈ casesValue.alts.toList,
      releaseShapeOk P signature (altShapes shapes casesValue.discr alternative) result
        alternative.getCode = true := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := casesValue
  simp only [releaseShapeOk, releaseAltsOk] at checked
  exact releaseAltListOk_mem checked

mutual
/-- **`releaseShapeOk` accepts every body that `codeShapeOk` accepts**: the two checkers agree on
every construct but `dec` and `del`, which `codeShapeOk` rejects. -/
theorem releaseShapeOk_of_codeShapeOk {P : List (Decl .impure)} {signature : ShapeSignature} :
    ∀ {shapes : ShapeContext} {result : Option ObjectShape} (code : Code .impure),
      codeShapeOk P signature shapes result code = true →
        releaseShapeOk P signature shapes result code = true
  | _, _, .let _ next, checked => by
      simp only [codeShapeOk, releaseShapeOk, Bool.and_eq_true] at checked ⊢
      exact ⟨checked.1, releaseShapeOk_of_codeShapeOk next checked.2⟩
  | _, _, .cases ⟨_, _, _, alternatives⟩, checked => by
      simp only [codeShapeOk, releaseShapeOk] at checked ⊢
      exact releaseAltsOk_of_altsShapeOk alternatives checked
  | _, _, .return _, checked => by simpa only [codeShapeOk, releaseShapeOk] using checked
  | _, _, .unreach .., _ => by simp only [releaseShapeOk]
  | _, _, .uset _ _ _ next _, checked | _, _, .sset _ _ _ _ _ next _, checked
  | _, _, .inc _ _ _ _ next _, checked => by
      simp only [codeShapeOk, releaseShapeOk] at checked ⊢
      exact releaseShapeOk_of_codeShapeOk next checked
  | _, _, .oset .., checked | _, _, .jp .., checked | _, _, .jmp .., checked
  | _, _, .fun .., checked | _, _, .setTag .., checked | _, _, .dec .., checked
  | _, _, .del .., checked => by simp only [codeShapeOk, Bool.false_eq_true] at checked
  termination_by structural _ _ code => code

/-- `releaseAltsOk` accepts every array of alternatives that `altsShapeOk` accepts. -/
theorem releaseAltsOk_of_altsShapeOk {P : List (Decl .impure)} {signature : ShapeSignature} :
    ∀ {shapes : ShapeContext} {discriminant : FVarId} {result : Option ObjectShape}
      (alternatives : Array (Alt .impure)),
      altsShapeOk P signature shapes discriminant result alternatives = true →
        releaseAltsOk P signature shapes discriminant result alternatives = true
  | _, _, _, ⟨alternatives⟩, checked => by
      simp only [altsShapeOk, releaseAltsOk] at checked ⊢
      exact releaseAltListOk_of_altListShapeOk alternatives checked
  termination_by structural _ _ _ alternatives => alternatives

/-- `releaseAltListOk` accepts every list of alternatives that `altListShapeOk` accepts. -/
theorem releaseAltListOk_of_altListShapeOk {P : List (Decl .impure)}
    {signature : ShapeSignature} :
    ∀ {shapes : ShapeContext} {discriminant : FVarId} {result : Option ObjectShape}
      (alternatives : List (Alt .impure)),
      altListShapeOk P signature shapes discriminant result alternatives = true →
        releaseAltListOk P signature shapes discriminant result alternatives = true
  | _, _, _, [], _ => by simp only [releaseAltListOk]
  | _, _, _, .alt .. :: _, checked => by
      simp only [altListShapeOk, altShapeOk, Bool.false_and, Bool.false_eq_true] at checked
  | _, _, _, .ctorAlt _ code _ :: alternatives, checked => by
      simp only [altListShapeOk, altShapeOk, releaseAltListOk, Bool.and_eq_true] at checked ⊢
      exact ⟨releaseShapeOk_of_codeShapeOk code checked.1,
        releaseAltListOk_of_altListShapeOk alternatives checked.2⟩
  | _, _, _, .default code :: alternatives, checked => by
      simp only [altListShapeOk, altShapeOk, releaseAltListOk, Bool.and_eq_true] at checked ⊢
      exact ⟨releaseShapeOk_of_codeShapeOk code checked.1,
        releaseAltListOk_of_altListShapeOk alternatives checked.2⟩
  termination_by structural _ _ _ alternatives => alternatives
end

/-- **A body checked through releases calls on shaped arguments.** Every run of a body accepted
by `releaseShapeOk` from a state with the invariant, with the concrete literal and boxing
relations, decrements and deletions of the concrete relations (`DecrementRefinement`) and shaped
calls (`calls`), is a run under `shapedCalls P signature primitives.call` with the same result:
each of its calls is made on arguments with the parameter shapes of the callee, from a state whose
objects lie below `next`. After a `dec` or a `del` the invariant holds under the empty witness
(`HeapInvariant.none`): the step keeps the heap below its next address. -/
theorem HeapInvariant.exec_releaseShapedCalls {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : CertiLean.Runtime.Primitives}
    {shapes : ShapeContext} {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (releases : CertiLean.Runtime.DecrementRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    releaseShapeOk P signature shapes result code = true → HeapInvariant shapes state →
      Exec
        (Source.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call))
        joins state code
        (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call) outcome) := by
  induction execution generalizing shapes with
  | letStep evaluation _ next =>
      intro ready invariant
      simp only [releaseShapeOk, Bool.and_eq_true] at ready
      obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready.1 invariant evaluation
      exact .letStep (evalLet_shapedCalls ready.1 invariant evaluation)
        (next ready.2 ((invariant.step step).write shaped))
  | joinPoint => intro ready; simp [releaseShapeOk] at ready
  | jump => intro ready; simp [releaseShapeOk] at ready
  | cases discriminant tag selection _ body =>
      intro ready invariant
      obtain ⟨alternative, member, rfl, selected⟩ :=
        invariant.selected discriminant (Runtime.Value.caseTag?_of_readTag? tag) selection
      exact .cases discriminant tag selection
        (body (releaseShapeOk_cases ready alternative member) selected)
  | «return» read => intro _ _; exact .return read
  | unreachable => intro _ _; exact .unreachable
  | objectSet => intro ready; simp [releaseShapeOk] at ready
  | usizeSet first second set _ next =>
      intro ready invariant
      simp only [releaseShapeOk] at ready
      exact .usizeSet first second set (next ready (invariant.step (ShapeStep.usizeSet set)))
  | scalarSet first second set _ next =>
      intro ready invariant
      simp only [releaseShapeOk] at ready
      exact .scalarSet first second set (next ready (invariant.step (ShapeStep.scalarSet set)))
  | setTag => intro ready; simp [releaseShapeOk] at ready
  | increment first increment _ next =>
      intro ready invariant
      simp only [releaseShapeOk] at ready
      exact .increment first increment
        (next ready (invariant.step (ShapeStep.increment increment)))
  | decrement first decrement _ next =>
      intro ready invariant
      simp only [releaseShapeOk] at ready
      exact .decrement first decrement
        (next ready (HeapInvariant.none
          ((releases.decrement decrement).preserves_heapBelowNext invariant.heapBelowNext)))
  | delete first delete _ next =>
      intro ready invariant
      simp only [releaseShapeOk] at ready
      refine .delete first delete (next ready (HeapInvariant.none ?_))
      cases releases.delete delete with
      | tagged | scalar => exact invariant.heapBelowNext
      | heap =>
          exact CertiLean.Runtime.State.eraseObject_heapBelowNext _ _ invariant.heapBelowNext

end CertiLean.Simulation.Concrete.Heap
