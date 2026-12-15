/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.Apply
import CertiLean.Source.Ownership.TreeValues
import CertiLeanTest.Ownership.Backed
import CertiLeanTest.Ownership.Generated
import CertiLeanTest.Ownership.Invariant

/-!
# Instances of `OwningApply` and `Tracks.check_closureApplication`

* `allocApply`: primitives whose application of a closure to values allocates a new closure
  object holding the closure and the values; `allocApply_owning`: its applications meet
  `OwningApply` when no value is a scalar (`OwningCall.allocate`);
* `applyP_checked`: the checker accepts `let z := p ◾; unreachable` from `ownedP`, the
  application of the owned closure `p` to an erased argument;
* `taggedP_checked`: it accepts `let z : tagged := p ◾; unreachable` from `ownedP`, the same
  application at `tagged`, the type of a scalar kept in a tagged pointer;
* `twiceP_rejected`: it rejects `let z := p p; unreachable` from `ownedP`, which would consume the
  one token of `p` twice (`Rule.dead`);
* `oneCell_tracks_closureApplication`: `Tracks.check_closureApplication` on `oneCell_tracks` for
  `let z := p ◾; unreachable` under `allocApply`: the checker accepts the rest, and `Tracks`
  holds after both states apply `p`.
-/

namespace CertiLeanTest.Ownership.Apply

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant (oneCell ownedP oneCell_tracks oneCell_children
  oneCell_present)

/-- `primitives` whose application of a closure to values allocates the closure object of `g` at
the arity one holding the closure and the values, and returns it. -/
def allocApply (primitives : Primitives) : Primitives :=
  { primitives with applyClosure := fun closure values state state' result =>
      state' = (state.allocate (.initialClosure `g 1 (closure :: values))).1 ∧
        result = .heap state.next }

/-- The applications of `allocApply` meet `OwningApply` at a closure and values none of which is
a scalar: the new object takes the references of the closure and of every value. -/
theorem allocApply_owning (primitives : Primitives) (closure : Value) (values : List Value)
    (hscalar : ∀ value ∈ closure :: values, ∀ scalar, value ≠ .scalar scalar) :
    OwningApply (allocApply primitives) (allocApply primitives) closure values := by
  unfold OwningApply
  exact OwningCall.allocate (object := .initialClosure `g 1 (closure :: values)) rfl rfl hscalar
    (fun _ _ _ h => h) (fun _ => ⟨rfl, rfl⟩)

/-- `let z := p ◾` of type `obj`: the application of the closure `p` to an erased argument. -/
def applyP : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const `obj [],
    value := .fvar (uniqFVarId 1) #[.erased] }

/-- The checker accepts `let z := p ◾; unreachable` from `ownedP` in every context. -/
theorem applyP_checked (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP (.let applyP (.unreach (.const `obj []))) =
      .ok {} := rfl

/-- `let z := p ◾` of type `tagged`: the application of the closure `p` to an erased argument,
with a scalar kept in a tagged pointer as its result. -/
def taggedP : LetDecl .impure :=
  { applyP with type := .const `tagged [] }

/-- The checker accepts `let z : tagged := p ◾; unreachable` from `ownedP` in every context. -/
theorem taggedP_checked (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP (.let taggedP (.unreach (.const `obj []))) =
      .ok {} := rfl

/-- `let z := p p` of type `obj`. -/
def twiceP : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const `obj [],
    value := .fvar (uniqFVarId 1) #[.fvar (uniqFVarId 1)] }

/-- The checker rejects `let z := p p; unreachable` from `ownedP`: the application would consume
the one token of `p` twice. -/
theorem twiceP_rejected (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP (.let twiceP (.unreach (.const `obj []))) =
      .error .dead := rfl

/-- `let z := p ◾; unreachable` from `ownedP` in every context under `allocApply`:
`Tracks.check_closureApplication` on `oneCell_tracks` gives `Tracks` for the state after the
`let`, with no frame, after the logical state applies `p` (allocates the closure object of `g`
holding `.heap 0`, the value of `p`, and the erased argument) and both states write the result
to `z`. -/
theorem oneCell_tracks_closureApplication (byteOrder : ByteOrder) (primitives : Primitives)
    (ctx : Ownership.Ctx) :
    ∃ (state' : Ownership.State) (counted' : Runtime.State),
      Ownership.checkCodeWithFuel 1 ctx state' (.unreach (.const `obj [])) = .ok {} ∧
      Tracks byteOrder state' [] []
        ((oneCell.allocate (.initialClosure `g 1 [.heap 0, Value.erased])).1.write
          (uniqFVarId 2) (.heap oneCell.next))
        (counted'.write (uniqFVarId 2) (.heap oneCell.next)) := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hscalar : ∀ value ∈ [Value.heap 0, Value.erased], ∀ scalar, value ≠ .scalar scalar := by
    intro value hmem scalar heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> cases heq
  obtain ⟨state', counted', hnext, -, htracks, -, -⟩ :=
    oneCell_tracks.check_closureApplication (primitives := allocApply primitives)
      (primitives' := allocApply primitives) (decl := applyP) (values := [Value.erased])
      (applyP_checked ctx) rfl (by simp [ownedP, applyP, uniqFVarId]) hread
      (.cons .erased .nil) (allocApply_owning primitives _ _ hscalar) ⟨rfl, rfl⟩ (.inl rfl)
      (oneCell_present.objectsPresent.alivePresent _)
      (fun entry hmem _ _ => by
        simp only [ownedP, List.mem_singleton] at hmem
        subst hmem
        trivial)
      oneCell_children
  exact ⟨state', counted', hnext, htracks⟩

/-- `primitives` whose application of a closure to values none of which is a scalar allocates the
closure object of `g` at the arity one holding the closure and the values, and returns it; an
application to a scalar has no outcome. -/
def guardedApply (primitives : Primitives) : Primitives :=
  { primitives with applyClosure := fun closure values state state' result =>
      (∀ value ∈ closure :: values, ∀ scalar, value ≠ .scalar scalar) ∧
        state' = (state.allocate (.initialClosure `g 1 (closure :: values))).1 ∧
        result = .heap state.next }

/-- The applications of `guardedApply` meet `OwningApply` at every closure and values. -/
theorem guardedApply_owning (primitives : Primitives) (closure : Value) (values : List Value) :
    OwningApply (guardedApply primitives) (guardedApply primitives) closure values := by
  by_cases hscalar : ∀ value ∈ closure :: values, ∀ scalar, value ≠ .scalar scalar
  · unfold OwningApply
    exact OwningCall.allocate (object := .initialClosure `g 1 (closure :: values)) rfl rfl hscalar
      (fun _ _ _ h => h.2) (fun _ => ⟨hscalar, rfl, rfl⟩)
  · intro _ _ _ hcall
    exact absurd hcall.1 hscalar

/-- `let z := p ◾; unreachable` is a `FinalTree` under `guardedApply`, with borrow flags that name
a function: every application of `p` meets `OwningApply` and returns an object. -/
theorem applyP_finalTree (primitives : Primitives) :
    FinalTree (guardedApply primitives) (guardedApply primitives) (fun _ => some []) (fun _ => [])
      false [] [] (.let applyP (.unreach (.const `obj []))) :=
  .closureApplication rfl ⟨.anonymous, rfl⟩
    (fun _ closure values _ _ => guardedApply_owning primitives closure values)
    (fun _ _ _ _ _ _ _ happly => by
      obtain ⟨-, -, rfl⟩ := happly
      exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
    (by simp) (.final (.unreach [] _) (fun _ h => nomatch h))

/-- `Tracks.lift_finalTree` at `let z := p ◾; dec z; unreachable` (`FinalTree.closureApplication`)
from `ownedP` on `oneCell` under `guardedApply`, with the borrow flags of `callCtx false`: the
checker accepts the body, the application consumes the token of `p` and gives `z` the new closure
object, and the logical run lifts to a counted run that also reaches `unreachable`. -/
theorem applyP_lifted (primitives : Primitives) :
    ∃ resultC,
      Exec (model (guardedApply primitives).withConcreteReferenceEffects) JoinEnv.empty oneCell
        (.let applyP (.dec (uniqFVarId 2) 1 true false none (.unreach (.const `obj [])))) resultC ∧
      Lifted (primitives := guardedApply primitives) []
        (.unreachable ((oneCell.allocate (.initialClosure `g 1 [.heap 0, Value.erased])).1.write
          (uniqFVarId 2) (.heap oneCell.next))) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hscalar : ∀ value ∈ [Value.heap 0, Value.erased], ∀ scalar, value ≠ .scalar scalar := by
    intro value hmem scalar heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> cases heq
  have hreadZ : ((oneCell.allocate (.initialClosure `g 1 [.heap 0, Value.erased])).1.write
      (uniqFVarId 2) (.heap oneCell.next)).read (uniqFVarId 2) = some (.heap oneCell.next) := by
    simp [State.read, State.write]
  have hexec : Exec (ghostRC (model (guardedApply primitives))) JoinEnv.empty oneCell
      (.let applyP (.dec (uniqFVarId 2) 1 true false none (.unreach (.const `obj []))))
      (.unreachable ((oneCell.allocate (.initialClosure `g 1 [.heap 0, Value.erased])).1.write
        (uniqFVarId 2) (.heap oneCell.next))) :=
    .letStep (.closureApply hread (.cons .erased .nil) ⟨hscalar, rfl, rfl⟩)
      (.decrement hreadZ rfl .unreachable)
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (signs := signature (callCtx false))
    (fits := fun _ => [])
    (objects := fun _ => [])
    (jumping := false) (grows := false) (names := [(uniqFVarId 1).name]) (vars := [uniqFVarId 1])
    (.closureApplication rfl ⟨`g, by with_unfolding_all rfl⟩
      (fun _ closure values _ _ => guardedApply_owning primitives closure values)
      (fun _ _ _ _ _ _ _ happly => by
        obtain ⟨-, -, rfl⟩ := happly
        exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
      (by decide)
      (.final (.decrement (.unreach [] (.const `obj []))) fun x hx => ?_))
    (fuel := 3) (ctx := callCtx false) (jumps := fun _ _ _ => False)
    (fun h => nomatch h.1) (fun _ _ h => h) (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun h => nomatch h) hexec
    (by simp only [LetsHold, LetTyped]; simp [applyP])
    (by simp [CasesFit])
    oneCell_tracks (by with_unfolding_all rfl) (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide)) (fun x hx => ?_)
    (fun x hx => ?_) (fun h => nomatch h) (Backed.ownedP_backed [] oneCell oneCell)
    oneCell_children
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨_, hread, trivial, fun _ h => nomatch h⟩

end CertiLeanTest.Ownership.Apply
