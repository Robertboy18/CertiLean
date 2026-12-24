/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.CellCount
import CertiLean.EndToEnd.Closing.Route.CellFields
import CertiLean.EndToEnd.Closing.Route.CellTable
import CertiLean.EndToEnd.Closing.FilledCells
import CertiLean.EndToEnd.Claim.ScalarCall

/-! # Concrete source replay for cached values

Evaluate with the exact primitive switches of each initializer. Reads of earlier
cells require persistence in the current heap. Fuel limits the search only.
-/

namespace CertiLean.EndToEnd.CellReplay

open Lean Lean.Compiler.LCNF CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit InitializersRun)
open CertiLean.Source Readback

/-- Test whether a reference count represents a persistent object. -/
def uncounted : RefCount → Bool
  | .uncounted => true
  | _ => false

/-- The test recognizes exactly persistent reference counts. -/
theorem uncounted_iff {r : RefCount} : uncounted r = true ↔ r = .uncounted := by
  cases r <;> simp [uncounted]

/-- A scalar or tagged value needs no heap lookup. -/
def persistent (s : State) : Value → Bool
  | .heap a => (s.heap a).any fun o => uncounted o.header.references
  | _ => true

/-- A successful test supplies the persistence required by a warm read. -/
theorem persistent_sound {s : State} {v : Value} (ok : persistent s v = true) :
    s.Persistent v := by
  rintro a rfl
  cases h : s.heap a with
  | none => simp [persistent, h] at ok
  | some o => exact ⟨o, rfl, uncounted_iff.mp (by simpa [persistent, h] using ok)⟩

/-- The primitive layer used by the initializer, before closing local calls. -/
abbrev layer (u : CellUnit) (stored : Name → Option Value) :=
  (Model.routePrims u.externs u.smallTags).withWarmCells stored

/-- The source machine of this initializer. -/
abbrev machine (u : CellUnit) (stored : Name → Option Value) :=
  model ((layer u stored).closeCalls u.calls)

/-- A nullary read of a persistent value or an existing modeled primitive. -/
def primitive (externs : Bool) (stored : Name → Option Value) (f : Name) (vs : List Value) (s : State) :
    Option (State × Value) :=
  match stored f with
  | some v => if vs.isEmpty && persistent s v then some (s, v) else none
  | none =>
    match Model.prim? f vs s with
    | some answer => some answer
    | none => if externs then table f vs s else none

variable {u : CellUnit} {stored : Name → Option Value}

/-- The cell table takes priority over ordinary primitives. -/
theorem primitive_sound {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : primitive u.externs stored f vs s = some (t, v)) : (machine u stored).call f vs s t v := by
  apply closedCall_prim
  unfold primitive at h
  unfold layer
  split at h
  · rename_i w found
    rw [Primitives.withWarmCells_call_stored found]
    split at h
    · rename_i ok
      cases h
      obtain ⟨empty, live⟩ := Bool.and_eq_true_iff.mp ok
      cases vs <;> first | contradiction | exact .read found (persistent_sound live)
    · contradiction
  · rename_i other
    rw [Primitives.withWarmCells_call_other other]
    split at h
    · rename_i answer found
      cases h
      exact Primitives.withTablesIf_of_call (p := Model.primsAt u.smallTags) u.externs
        (Model.prim?_iff.mp found)
    · split at h <;> try contradiction
      rename_i on
      unfold Model.routePrims
      rw [on]
      exact table_sound (p := Model.primsAt u.smallTags) h

/-- The calls allowed at a given nesting depth. -/
def Sound (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) : Prop :=
  ∀ ⦃f vs s t v⦄, call f vs s = some (t, v) → (machine u stored).call f vs s t v

/-- Model literals, constructors and calls in a single let binding. -/
def steps (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) :
    Summaries (machine u stored) where
  literal := Model.literal?
  call := call
  box := Claim.boxSmall?
  box_sound _ _ _ _ _ h := Claim.boxSmall?_sound h
  ctor info fields state := some (state.constructorAllocation info fields)
  ctor_sound _ _ _ _ _ h :=
    ConstructorAllocation.iff_constructorAllocation_eq.mpr (Option.some.inj h)

/-- Use ordinary readback for allocations and calls, extending it with field reads. -/
def assign (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler)
    (s : State) (d : LetDecl .impure) : Option (State × Value) :=
  match evalLet? (steps u stored call) s d.value with
  | some answer => some answer
  | none => (project s d.type d.value).map (s, ·)

/-- Both ways of evaluating an assignment give a step of the same source machine. -/
theorem assign_sound {call : Closing.Pack.Handler} {s t : State} {d : LetDecl .impure} {v : Value}
    (sound : Sound u stored call) (h : assign u stored call s d = some (t, v)) :
    EvalLet (machine u stored) s d.type d.value t v := by
  unfold assign at h
  split at h
  · cases h
    exact evalLet?_sound (rt := machine u stored) (c := (machine u stored).call)
      (σ := steps u stored call) (fun _ _ _ _ a => Model.literal?_iff.mp a)
      (fun _ _ _ _ _ a => sound a) (by assumption)
  · obtain ⟨_, field, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact project_sound rfl field

/-- Replay a finite path, selecting branches by the tag from the actual local. -/
def path (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) :
    Nat → State → Code .impure → Option (State × Value)
  | 0, _, _ => none
  | fuel + 1, s, .cases c => do
    let discr ← s.read c.discr
    let tag ← discr.readTag? u.smallTags s
    let k ← selectAlt? tag c.alts.toList
    path u stored call fuel s k
  | fuel + 1, s, .let d k => do
    let (t, v) ← assign u stored call s d
    path u stored call fuel (t.write d.fvarId v) k
  | fuel + 1, s, .sset x i offset y ty k => do
    let t ← store s x i offset y ty
    path u stored call fuel t k
  | fuel + 1, s, .inc x _ _ true k =>
    if (s.read x).isSome then path u stored call fuel s k else none
  | fuel + 1, s, .inc x n check false k => do
    let v ← s.read x
    let t ← retain s n check v
    path u stored call fuel t k
  | fuel + 1, s, .dec x n check keep objs k => do
    if n != 1 || keep || objs.isSome then none else
    let v ← s.read x
    let t ← dropOne s check v
    path u stored call fuel t k
  | _ + 1, s, .return x => (s.read x).map (s, ·)
  | _, _, _ => none

/-- Every selected alternative and every assignment belongs to the original execution. -/
theorem path_sound {s t : State} {v : Value} {code : Code .impure} {fuel : Nat}
    {call : Closing.Pack.Handler} (sound : Sound u stored call)
    (h : path u stored call fuel s code = some (t, v)) :
    Exec (machine u stored) .empty s code (.returned v t) := by
  induction fuel generalizing s code with
  | zero => contradiction
  | succ fuel ih =>
    cases code <;> try (simp only [path, reduceCtorEq] at h; done)
    case cases c =>
      rw [path] at h
      obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tag, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, pick, more⟩ := Option.bind_eq_some_iff.mp rest
      exact .cases read tag pick (ih more)
    case «let» d k =>
      rw [path] at h
      obtain ⟨⟨next, x⟩, step, more⟩ := Option.bind_eq_some_iff.mp h
      exact .letStep (assign_sound sound step) (ih more)
    case inc x n check keep k _ =>
      cases keep
      · rw [path] at h
        obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, step, more⟩ := Option.bind_eq_some_iff.mp rest
        exact .increment read (retain_sound step) (ih more)
      · simp only [path] at h
        split at h <;> try contradiction
        rename_i found
        obtain ⟨held, read⟩ := Option.isSome_iff_exists.mp found
        exact .increment read (Increment.persistent held n check s) (ih h)
    case sset x i offset y ty k _ =>
      simp only [path] at h
      obtain ⟨next, wrote, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, w, read, read', set⟩ := store_sound wrote
      exact .scalarSet read read' set (ih more)
    case dec x n check keep objs k _ =>
      rw [path] at h
      split at h <;> try contradiction
      rename_i guard
      simp at guard
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard
      obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, step, more⟩ := Option.bind_eq_some_iff.mp rest
      exact .decrement read (dropOne_sound step) (ih more)
    case «return» x =>
      rw [path] at h
      obtain ⟨_, read, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact .return read

/-- Replay a finite initializer path. Exhausting the step budget gives no certificate. -/
def body (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) (s : State) :
    Code .impure → Option (State × Value) :=
  path u stored call 256 s

/-- A successful body evaluation is a returning source execution. -/
theorem body_sound {s t : State} {v : Value} {code : Code .impure}
    {call : Closing.Pack.Handler} (sound : Sound u stored call)
    (h : body u stored call s code = some (t, v)) :
    Exec (machine u stored) .empty s code (.returned v t) :=
  path_sound sound h

/-- Run a local helper with its arguments bound in a fresh frame. -/
def invoke (u : CellUnit) (stored : Name → Option Value) : Nat → Closing.Pack.Handler
  | 0 => primitive u.externs stored
  | fuel + 1 => fun f vs s =>
    match u.calls.find? (·.name == f) with
    | none => primitive u.externs stored f vs s
    | some d => do
      let .code code := d.value | none
      let entry ← bindParams (machine u stored) d.params.toList vs (Model.enter s)
      let (last, v) ← body u stored (invoke u stored fuel) entry code
      return (Model.leave s last, v)

/-- A bounded call is witnessed by a primitive step or a returning body. -/
theorem invoke_sound (fuel : Nat) : Sound u stored (invoke u stored fuel) := by
  induction fuel with
  | zero => intro f vs s t v h; exact primitive_sound h
  | succ fuel ih =>
    intro f vs s t v h
    rw [invoke] at h
    dsimp only at h
    split at h
    · exact primitive_sound h
    rename_i d found
    have member := List.mem_of_find?_eq_some found
    have good := List.find?_some found
    have same : d.name = f := beq_iff_eq.mp good
    subst f
    cases eq : d.value with
    | extern => simp [eq] at h
    | code code =>
      simp only [eq] at h
      obtain ⟨entry, bind, step⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨last, result⟩, ran, returned⟩ := Option.bind_eq_some_iff.mp step
      cases returned
      let rt := model ((layer u stored).withPartialApply (GlobalInfo.ofDecls u.calls))
      exact closedCall_body (rt := rt) (prim := (layer u stored).call)
        (enter := Model.enter) (leave := Model.leave) (vs := vs) (s := s) (s₀ := entry)
        (s₁ := last) (r := result) member eq
        ((bindParams_withCall (rt := rt) (machine u stored).call d.params.toList vs
          (Model.enter s)).symm.trans bind) (body_sound ih ran)

end CertiLean.EndToEnd.CellReplay
