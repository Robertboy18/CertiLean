/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# Shaped closed calls of a module with heap-keeping members

`closedCall_callsShaped` needs the shape checker to accept the body of every declaration of the
module (`checkModule`). A declaration with no result shape whose closed calls keep the heap and its
objects below `next` needs no shape check: such a call is a shape step, and every value has the
shape `none`. This lets a module have members whose bodies the shape checker does not take (join
points, for instance), as long as their calls keep the heap.

* `checkModuleKeeping keep P signature`: `checkModule`, except that a declaration named by `keep`
  with no result shape passes unchecked; `checkModuleKeeping_sound` is its soundness.
* `closedCall_callsShaped_keeping`: the closed calls of such a module are shaped (`CallsShaped`),
  when every closed call of a name of `keep` keeps the heap and its objects below `next`.

Both hold for every module, signature, primitives and run.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- The checker of a module whose declarations named by `keep` with no result shape are not
checked: the body of every other declaration is checked under the witness and the result shape of
its name, as in `checkModule`. -/
def checkModuleKeeping (keep : Name → Bool) (P : List (Decl .impure)) (signature : ShapeSignature) :
    Bool :=
  P.all fun d => (keep d.name && (signature.result d.name).isNone) || match d.value with
    | .code body => codeShapeOk P signature (signature.locals d.name) (signature.result d.name) body
    | .extern _ => true

/-- If `checkModuleKeeping keep P signature` succeeds, every declaration of `P` is named by `keep`
with no result shape, or `codeShapeOk` accepts its body. -/
theorem checkModuleKeeping_sound {keep : Name → Bool} {P : List (Decl .impure)}
    {signature : ShapeSignature} (checked : checkModuleKeeping keep P signature = true) :
    ∀ d ∈ P, (keep d.name = true ∧ signature.result d.name = none) ∨
      ∀ body, d.value = .code body →
        codeShapeOk P signature (signature.locals d.name) (signature.result d.name) body =
          true := by
  intro d member
  have passed := List.all_eq_true.mp checked d member
  rcases Bool.or_eq_true_iff.mp passed with kept | shaped
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at kept
    exact .inl kept
  · refine .inr fun body value => ?_
    simp only [value] at shaped
    exact shaped

/-- **The call knot with heap-keeping members.** If the literal and boxing primitives are the
concrete relations, the primitive calls `prim` are shaped, every closed call of a declaration of
`P` named by `keep` keeps the heap and, from a state whose objects lie below `next`, ends with its
objects below `next` (`keeps`), and `checkModuleKeeping keep P signature` holds, every closed call
of `P` over `prim` is shaped: from a state whose objects lie below `next`, on arguments with the
parameter shapes of the callee, it is a `ShapeStep` and returns a value of the callee's result
shape. `closedCall_callsShaped` is the case where every body is checked. -/
theorem closedCall_callsShaped_keeping {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives}
    {prim : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} {keep : Name → Bool}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature prim)
    (keeps : ∀ d ∈ P, keep d.name = true → ∀ arguments (state state' : CertiLean.Runtime.State)
      result,
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
          CertiLean.Source.Model.enter CertiLean.Source.Model.leave d.name arguments state
          state' result →
        state.HeapBelowNext → state'.heap = state.heap ∧ state'.HeapBelowNext)
    (checked : checkModuleKeeping keep P signature = true) :
    CallsShaped P signature
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave) := by
  intro name arguments state state' result call
  refine CertiLean.Source.closedCall_induction (rt := CertiLean.Runtime.model primitives)
    (P := P) (prim := prim) (enter := CertiLean.Source.Model.enter)
    (leave := CertiLean.Source.Model.leave)
    (T := fun (name : Name) (arguments : List CertiLean.Runtime.Value)
      (state state' : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) =>
      ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
        ShapeStep state state' ∧ Shaped state'.heap (signature.result name) result)
    (fun name arguments state state' result primitive =>
      primitiveCalls name arguments state state' result primitive) ?_ call
  intro R closed refined d member body value arguments state entryState result bodyState bound
    execution shaped below
  rcases checkModuleKeeping_sound checked d member with ⟨named, unshaped⟩ | module
  · obtain ⟨heap_eq, below'⟩ := keeps d member named arguments state _ result
      (CertiLean.Source.closedCall_body member value bound
        (CertiLean.Source.exec_mono
          (rt := CertiLean.Source.withCall (CertiLean.Runtime.model primitives) R)
          (c := CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
            CertiLean.Source.Model.enter CertiLean.Source.Model.leave)
          closed execution)) below
    refine ⟨⟨?_, fun _ => below', fun _ => rfl⟩, ?_⟩
    · rw [heap_eq]
      exact ShapesKept.refl _
    · rw [unshaped]
      exact Shaped.none _ _
  have entry : HeapInvariant (signature.locals d.name) entryState :=
    HeapInvariant.bindParams_enter (shaped d member rfl) below bound
  have entryHeap : entryState.heap = state.heap :=
    (bindParams_shaped (context := signature.locals d.name)
      (state := CertiLean.Source.Model.enter state) bound (shaped d member rfl)
      (fun _ _ read => nomatch read)).1
  have run : ReturnShaped (primitives := { primitives with call := R })
      (signature.result d.name) entryState (.returned result bodyState) :=
    HeapInvariant.exec (primitives := { primitives with call := R }) literal
      ⟨boxing.box, boxing.unbox⟩ refined execution (module body value) entry
  obtain ⟨kept, below', resultShaped⟩ := run
  rw [entryHeap] at kept
  exact ⟨⟨kept, fun _ => below', fun _ => rfl⟩, resultShaped⟩

end CertiLean.Simulation.Concrete.Heap
