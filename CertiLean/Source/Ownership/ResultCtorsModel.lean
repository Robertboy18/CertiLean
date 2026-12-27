/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.EraseRC
public import CertiLean.Source.Model
public import CertiLean.Source.Ownership.ResultCtors

/-!
# The constructors of call results in the concrete model

The laws that `resultTags_closedCall` and `closedCall_annotateResults` ask of a runtime model hold
in the concrete heap model with reference counting as no-ops (`ghostRC (model primitives)`), with
the frames of `Source.Model.enter` and `Source.Model.leave`: a constructor allocation gives its
value the tag of the constructor (`caseTag?_constructorAllocation`), and neither writing a local nor
returning to the caller's locals changes a tag (`caseTag?_write`, `caseTag?_leave`).

* `resultTags_closedCall_model`: every closed call of a function whose bodies return a value of a
  constructor returns a value with its tag, when its primitive calls do.
* `closedCall_annotateResults_model`: every closed call of a program is then a closed call of its
  annotation with those constructors; `closedCall_annotateResultCtors_model`: the same with the
  constructors that `resultCtors` finds in the bodies.
* `closedCall_annotateResultCtors_outside`: the same with no premise on the results of calls, when
  the primitive calls are calls of functions outside the program.
* These four are about primitives whose `cases` reads every tag (`plain`: `Primitives.smallTags` is
  `false`, the default). `closedCall_annotateResultCtors_withSmallTags` is the last one with the
  switch turned off, for any primitives.
* `resultTags_prim`: the primitive relation of the concrete model, `Source.Model.prim`, meets that
  premise at `resultCtors P` for every program whose functions with a constructor in
  `resultCtors P` are named like no modeled extern.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

namespace CertiLean.Source.Ownership

/-- A constructor allocation gives its value the tag of the constructor: a boxed scalar of the
constructor index, or a new heap cell whose header carries it. -/
theorem caseTag?_constructorAllocation {info : CtorInfo} {fields : List Value}
    {state state' : State} {result : Value}
    (h : ConstructorAllocation info fields state state' result) :
    result.caseTag? state' = some info.cidx := by
  unfold ConstructorAllocation at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨rfl, rfl⟩ : state' = (state.allocateConstructor info fields).1 ∧
        result = (state.allocateConstructor info fields).2 := by
      rw [h]; exact ⟨rfl, rfl⟩
    simp [State.allocateConstructor, State.allocate, Value.caseTag?, Heap.insert,
      HeapObject.initialConstructor]

/-- Writing a local changes no tag. -/
theorem caseTag?_write (state : State) (x : FVarId) (value other : Value) :
    other.caseTag? (state.write x value) = other.caseTag? state := by
  cases other <;> rfl

/-- Returning to the caller's locals changes no tag. -/
theorem caseTag?_leave (state final : State) (value : Value) :
    value.caseTag? (Model.leave state final) = value.caseTag? final := by
  cases value <;> rfl

/-- **The constructors of the results of closed calls, in the concrete model.** Every closed call
of `P` of a function that `results` names returns a value with the tag of its constructor, when
the primitive calls of those functions do and every body of a declaration of `P` with such a name
returns a value of the constructor. -/
theorem resultTags_closedCall_model {primitives : Primitives}
    (plain : primitives.smallTags = false) {P : List (Decl .impure)}
    {prim : CallRel (ghostRC (model primitives))} {results : List (Name × CtorInfo)}
    (hprim : ResultTags prim results)
    (hbodies : ∀ d ∈ P, ∀ info, results.lookup d.name = some info → ∀ body,
      d.value = .code body → ReturnsCtor info body) :
    ResultTags (closedCall P prim Model.enter Model.leave) results :=
  resultTags_closedCall (rt := ghostRC (model primitives))
    (fun _ _ _ _ _ h => Runtime.Value.readTag?_of_caseTag? (caseTag?_constructorAllocation h)
      fun on => nomatch plain.symm.trans on)
    (fun state x value => Model.read_write_same state x value)
    (fun state x value other => Runtime.Value.readTag?_congr (caseTag?_write state x value other) _)
    (fun state final value => Runtime.Value.readTag?_congr (caseTag?_leave state final value) _)
    hprim hbodies

/-- **The annotation keeps every closed call, in the concrete model.** Every closed call of `P` is
a closed call of its declarations annotated with `results`, when the primitive calls of the
functions that `results` names return values with the tags of their constructors and every body
of a declaration of `P` with such a name returns a value of the constructor. -/
theorem closedCall_annotateResults_model {primitives : Primitives}
    (plain : primitives.smallTags = false) {P : List (Decl .impure)}
    {prim : CallRel (ghostRC (model primitives))} {results : List (Name × CtorInfo)}
    (hprim : ResultTags prim results)
    (hbodies : ∀ d ∈ P, ∀ info, results.lookup d.name = some info → ∀ body,
      d.value = .code body → ReturnsCtor info body)
    {f : Name} {values : List Value} {state state' : State} {result : Value}
    (h : closedCall P prim Model.enter Model.leave f values state state' result) :
    closedCall (P.map (annotateResultsDecl results)) prim Model.enter Model.leave f values state
      state' result :=
  closedCall_annotateResults (rt := ghostRC (model primitives))
    (fun state x value => Model.read_write_same state x value)
    (fun state x value other => Runtime.Value.readTag?_congr (caseTag?_write state x value other) _)
    (resultTags_closedCall_model plain hprim hbodies) h

/-- **The annotation with the constructors that the bodies return keeps every closed call, in the
concrete model.** For every program whose declarations have distinct names, every closed call is a
closed call of its declarations annotated with `resultCtors P`, the constructors that the bodies
of its functions return, when the primitive calls of those functions return values of them. -/
theorem closedCall_annotateResultCtors_model {primitives : Primitives}
    (plain : primitives.smallTags = false) {P : List (Decl .impure)}
    (hnodup : (P.map (·.name)).Nodup) {prim : CallRel (ghostRC (model primitives))}
    (hprim : ResultTags prim (resultCtors P))
    {f : Name} {values : List Value} {state state' : State} {result : Value}
    (h : closedCall P prim Model.enter Model.leave f values state state' result) :
    closedCall (P.map (annotateResultsDecl (resultCtors P))) prim Model.enter Model.leave f values
      state state' result :=
  closedCall_annotateResults_model plain hprim (resultCtors_bodies hnodup) h

/-- **The annotation with the constructors that the bodies return keeps every closed call, in the
concrete model, with no premise on the results of calls.** For every program whose declarations
have distinct names and whose primitive calls are calls of functions outside it, every closed call
is a closed call of its declarations annotated with `resultCtors P`. -/
theorem closedCall_annotateResultCtors_outside {primitives : Primitives}
    (plain : primitives.smallTags = false) {P : List (Decl .impure)}
    (hnodup : (P.map (·.name)).Nodup) {prim : CallRel (ghostRC (model primitives))}
    (houtside : ∀ f values state state' result, prim f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    {f : Name} {values : List Value} {state state' : State} {result : Value}
    (h : closedCall P prim Model.enter Model.leave f values state state' result) :
    closedCall (P.map (annotateResultsDecl (resultCtors P))) prim Model.enter Model.leave f
      values state state' result :=
  closedCall_annotateResultCtors_model plain hnodup (resultTags_outside houtside) h

/-- `closedCall_annotateResultCtors_outside` for any primitives without the bound on the tags of a
`cases` (`Primitives.withSmallTags` at `false`): no premise on the switch. -/
theorem closedCall_annotateResultCtors_withSmallTags (primitives : Primitives)
    {P : List (Decl .impure)} (hnodup : (P.map (·.name)).Nodup)
    {prim : CallRel (ghostRC (model (primitives.withSmallTags false)))}
    (houtside : ∀ f values state state' result, prim f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    {f : Name} {values : List Value} {state state' : State} {result : Value}
    (h : closedCall P prim Model.enter Model.leave f values state state' result) :
    closedCall (P.map (annotateResultsDecl (resultCtors P))) prim Model.enter Model.leave f
      values state state' result :=
  closedCall_annotateResultCtors_outside (primitives.withSmallTags_smallTags false) hnodup houtside
    h

/-- **The primitive calls of the concrete model meet the constructors that the bodies return.** For
every program `P` none of whose functions with a constructor in `resultCtors P` is named like a
modeled extern, the primitive relation of the concrete model (`Source.Model.prim`, the `call` of
`Source.Model.prims`) meets `ResultTags` at `resultCtors P`: every primitive call is a call of a
name of `primNames` (`Source.Model.Prim.mem_primNames`), so none is a call of such a function. This
is the premise `hprim` of `closedCall_annotateResultCtors_model` at that relation; every program
with no declaration named like a modeled extern (`Program.WF.name_not_mem_primNames`) meets the
premise of this theorem. -/
theorem resultTags_prim {primitives : Primitives} {P : List (Decl .impure)}
    (hundeclared : ∀ entry ∈ resultCtors P, entry.1 ∉ primNames) :
    ResultTags (rt := ghostRC (model primitives)) Model.prim (resultCtors P) := by
  intro f info hinfo _ _ _ _ hcall
  obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 hinfo
  exact (hundeclared (f, info)
    (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
    (Model.Prim.mem_primNames hcall)).elim

end CertiLean.Source.Ownership
