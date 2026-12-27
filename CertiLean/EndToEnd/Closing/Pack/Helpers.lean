/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Words

/-! # A fuel-bounded call handler

`Frame.bind` and `WordFrame.restore` keep a frame across parameter binding and the return to the
caller. `invokeWith scalars` interprets a call by name: it finds the declaration in `P`, binds its
parameters and runs its body with `valueWith? scalars`, with fuel bounding the nesting of calls; a
name without a declaration in `P` is a modeled extern on tagged words (`wordCall?`).
`invokeWith_sound` proves the general handler contract for it at every fuel when the listed roots have
their stored values: a callee starts with no scalar local whatever its caller holds. `invoke` and
`invoke_sound` are the case `scalars := false`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean.Runtime

variable {P : List (Decl .impure)} {stored : Name → Option Value}
  {base : Nat} {names : List Name} {value : Name → Value} {s t : State}

/-- Function parameters bind live arguments without changing any object. -/
theorem Frame.bind (f : Frame base names value s) {ps : List (Param .impure)} {vs : List Value}
    (live : ∀ x ∈ vs, PresentValue s x)
    (ok : bindParams (machine P stored) ps vs s = some t) :
    Frame base names value t ∧ t.heap = s.heap := by
  induction ps generalizing vs s with
  | nil =>
    cases vs with
    | nil => cases ok; exact ⟨f, rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      exact ih (s := s.write p.fvarId v) (vs := vs) (f.write p.fvarId (live v List.mem_cons_self))
        (fun x mem => PresentValue.mono (state := s) (fun _ h => h)
          (live x (List.mem_cons_of_mem _ mem))) ok

/-- The callee restores locals. The frame also includes all persistent
inputs, including roots that were never passed to this callee. -/
theorem WordFrame.restore {w : Words} (f : WordFrame base names value w s) (g : Graph base t)
    (kept : ∀ a o, s.heap a = some o → t.heap a = some o) :
    WordFrame base names value w (Source.Model.leave s t) := by
  have live : ∀ {v}, PresentValue s v → PresentValue (Source.Model.leave s t) v := by
    intro v h
    refine PresentValue.mono ?_ h
    intro a found
    obtain ⟨o, eq⟩ := Option.isSome_iff_exists.mp found
    exact Option.isSome_iff_exists.mpr ⟨o, kept a o eq⟩
  refine ⟨g.leave s, ?_, fun x v free h => live (f.locals x v free h), f.words⟩
  intro n mem
  refine ⟨?_, live (f.roots n mem).2⟩
  intro a eq
  obtain ⟨o, lookup, zero⟩ := (f.roots n mem).1 a eq
  exact ⟨o, kept _ _ lookup, zero⟩

/-- `WordFrame.restore` with no scalar local. -/
theorem Frame.restore (f : Frame base names value s) (g : Graph base t)
    (kept : ∀ a o, s.heap a = some o → t.heap a = some o) :
    Frame base names value (Source.Model.leave s t) :=
  WordFrame.restore f g kept

/-- Interpret a call by name in the same list of declarations used by
the simulation, or as the call of a modeled extern on tagged words when the list has no declaration
of the name (`wordCall?`). Fuel bounds only nested calls. -/
def invokeWith (scalars : Bool) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) : Nat → Handler
  | 0 => wordCall? stored
  | fuel + 1 => fun n vs s =>
    match P.find? (·.name == n) with
    | none => wordCall? stored n vs s
    | some d => do
      let .code body := d.value | none
      let entry ← bindParams (machine P stored) d.params.toList vs (Source.Model.enter s)
      let (out, v) ← valueWith? scalars (invokeWith scalars P stored names value fuel) P stored names
        value entry body
      return (Source.Model.leave s out, v)

/-- Interpret a call by name with no scalar local (`invokeWith`). -/
def invoke (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) : Nat → Handler :=
  invokeWith false P stored names value

/-- A successful lookup and replay supplies a real closed call, with
the computed result and preservation of the caller's objects, and so does a call of a modeled extern on
tagged words. -/
theorem invokeWith_sound {scalars : Bool} (table : ∀ n ∈ names, stored n = some (value n)) (fuel : Nat) :
    SoundWith scalars P stored names value (invokeWith scalars P stored names value fuel) := by
  induction fuel with
  | zero => exact wordCall?_sound
  | succ fuel ih =>
    intro base w s t n vs v _ f live eq
    rw [invokeWith] at eq
    dsimp only at eq
    split at eq
    · exact wordCall?_sound (fun off => ‹scalars = false → w = []› off) f live eq
    rename_i d find
    have invokeEq := eq
    have member := List.mem_of_find?_eq_some find
    have good := List.find?_some find
    have same : d.name = n := beq_iff_eq.mp good
    subst n
    cases bodyEq : d.value with
    | extern => simp [bodyEq] at invokeEq
    | code body =>
      simp only [bodyEq] at invokeEq
      obtain ⟨entry, bind, step⟩ := Option.bind_eq_some_iff.mp invokeEq
      obtain ⟨⟨out, returned⟩, ran, result⟩ := Option.bind_eq_some_iff.mp step
      cases result
      have start : Frame base names value (Source.Model.enter s) :=
        .mk (f.toGraph.leave (Source.Model.enter s)) (fun n mem =>
          ⟨(f.roots n mem).1, PresentValue.mono (fun _ h => h) (f.roots n mem).2⟩) fun _ _ h => nomatch h
      obtain ⟨ready, heap⟩ := start.bind (P := P) (stored := stored)
        (fun x mem => PresentValue.mono (fun _ h => h) (live x mem)) bind
      obtain ⟨exec, graph, present, keeps⟩ := valueWith_sound ih ready table ran
      rw [heap] at keeps
      refine ⟨?_, f.restore graph keeps, PresentValue.mono (state := out) (fun _ h => h) present, keeps⟩
      exact Source.closedCall_body
        (rt := model ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)))
        (prim := (Source.Model.prims.withWarmCells stored).call)
        (enter := Source.Model.enter) (leave := Source.Model.leave)
        (vs := vs) (s := s) (s₀ := entry) (s₁ := out) (r := returned) member bodyEq
        ((Source.bindParams_withCall (rt := model ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))) (machine P stored).call d.params.toList vs (Source.Model.enter s)).symm.trans bind) exec

/-- `invokeWith_sound` with no scalar local. -/
theorem invoke_sound (table : ∀ n ∈ names, stored n = some (value n)) (fuel : Nat) :
    Sound P stored names value (invoke P stored names value fuel) :=
  SoundWith.sound (invokeWith_sound table fuel)

end CertiLean.EndToEnd.Closing.Pack
