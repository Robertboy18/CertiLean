/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped.Reached
public import CertiLean.Tactic.Certify.Route.EntrySwitch

/-! # Entry switches with a default arm -/

@[expose] public section

namespace CertiLean.EndToEnd.EntrySwitch

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- No particular constructor layout is needed for the tag callee. -/
theorem tagShape {s : CertiLean.Runtime.State} {v} (ok : ObjectTagDiscriminant s v) :
    ∃ ls, ObjectShape.Holds s.heap (.constructor ls) v := by
  cases ok with
  | tagged n fits => exact ⟨[], .constructorTagged _ _ fits⟩
  | heap a o lookup vs ws bs payload =>
    let l : ConstructorLayout := ⟨o.header.tag, vs.length, ws.length, bs.length⟩
    exact ⟨[l], .constructorHeap _ _ _ lookup l (by simp)
      ⟨rfl, _, _, _, payload, rfl, rfl, rfl⟩⟩

/-- The common entry interface of ordinary and counted switches. -/
def Calls (counted : Bool) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (d : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  ∀ args state entry last result,
    ParametersTyped d.params.toList args →
    pre args state →
    bindParams (Runtime.model (Source.Model.prims.closeCalls [d])) d.params.toList args
      (Source.Model.enter state) = some entry →
    Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty entry code
      (.returned result last) →
    if counted then
      CountedClightCallRun program runtime ids function (GeneratedValueType · d.type) 0 0 args state
        (Source.Model.leave state last) result
    else ClightCallRun program runtime ids function (GeneratedValueType · d.type) args state
      (Source.Model.leave state last) result

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {d : Decl .impure} {code : Code .impure} {x : FVarId}

variable {counted : Bool}

/-- The discriminant must be a tagged word below 2^32 or a constructor.
The other arguments and the layout of that constructor are unrestricted. -/
def TagRuns (counted : Bool) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (d : Decl .impure) (code : Code .impure) (x : FVarId) : Prop :=
  Calls counted program runtime ids function d code fun args state =>
    ∀ p v, (p, v) ∈ d.params.toList.zip args → p.fvarId = x → ObjectTagDiscriminant state v

/-- Recheck the program for an arbitrary layout and supply one from the
actual discriminant of the caller, including when the default arm runs. -/
theorem TagRuns.checked
    (runs : ∀ ls, Calls counted program runtime ids function d code fun args state =>
      ParametersShaped (shape x ls) state.heap d.params.toList args)
    (nd : (d.params.toList.map fun p => p.fvarId.name).Nodup) :
    TagRuns counted program runtime ids function d code x := by
  intro args s b last result typed tag bind run
  by_cases h : ∃ p v, (p, v) ∈ d.params.toList.zip args ∧ p.fvarId = x
  · obtain ⟨p, v, found, same⟩ := h
    obtain ⟨ls, holds⟩ := tagShape (tag p v found same)
    refine runs ls args s b last result typed (arguments ?_) bind run
    intro q w mem eq
    have left := bindParams_read_of_mem_zip nd bind found
    have right := bindParams_read_of_mem_zip nd bind mem
    rw [same] at left
    rw [eq, left] at right
    exact Option.some.inj right ▸ holds
  · exact runs [] args s b last result typed
      (arguments fun p v found same => False.elim (h ⟨p, v, found, same⟩)) bind run

/-- Every caller of the original shaped certificate meets the tag condition. -/
theorem TagRuns.shaped (runs : TagRuns counted program runtime ids function d code x)
    {shapes : ShapeContext} {ls} (found : shapes x = some (.constructor ls)) :
    Calls counted program runtime ids function d code
      (fun args state => ParametersShaped shapes state.heap d.params.toList args) := by
  intro args s b last result typed shaped
  apply runs args s b last result typed
  clear typed
  generalize d.params.toList = ps at *
  induction ps generalizing args with
  | nil => simp
  | cons p ps ih =>
    cases args with
    | nil => simp
    | cons v vs =>
      intro q w mem eq
      rcases List.mem_cons.mp mem with same | next
      · cases same
        exact (shaped.1 _ (eq ▸ found)).objectTagDiscriminant
      · exact ih vs shaped.2 _ _ next eq

/-- On reached heaps the allocation history supplies the count words. -/
theorem TagRuns.reached (runs : TagRuns true program runtime ids function d code x) :
    CountedReachedRuns program (fun _ _ => runtime) ids (Source.Model.prims.closeCalls [d])
      id function d code (fun args state =>
        ∀ p v, (p, v) ∈ d.params.toList.zip args → p.fvarId = x → ObjectTagDiscriminant state v) :=
  CountedReachedRuns.of_counted runs

end CertiLean.EndToEnd.EntrySwitch
