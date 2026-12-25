/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.CellCopy
import CertiLean.EndToEnd.Closing.Route.CellControl
import CertiLean.EndToEnd.Closing.FilledCells
import CertiLean.EndToEnd.Closing.Route.CellConversion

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

/-- The source machine at the arities recorded for partial applications. -/
abbrev machineAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) :=
  model ((layer u stored).closeCallsAt g u.calls)

/-- The source machine of this initializer. -/
abbrev machine (u : CellUnit) (stored : Name → Option Value) :=
  model ((layer u stored).closeCalls u.calls)

/-- Additional modeled calls for scalar results and arrays, after the in-place rules. -/
def externalCall (f : Name) (vs : List Value) (s : State) : Option (State × Value) :=
  match table f vs s with
  | some answer => some answer
  | none => match vs with
    | [arg] => unaryCall f arg s
    | [.heap a, .heap b] =>
      if f = ``String.append ∨ f = ``String.Internal.append then appendText s a b else none
    | [_, .heap a, v] => if f = ``Array.push then copyPush s a v else none
    | [.heap a, .scalar (.uint8 b)] => if f = ``ByteArray.push then copyByte s a b else none
    | [.heap a, .scalar (.uint32 c)] => if f = ``String.push then pushText s a c else none
    | _ => none

/-- Both lookups are steps of the same table layer. -/
theorem externalCall_sound {p : Primitives} {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : externalCall f vs s = some (t, v)) : p.withTables.call f vs s t v := by
  unfold externalCall at h
  split at h
  · cases h
    exact table_sound (by assumption)
  · split at h
    · exact unaryCall_sound h
    · split at h <;> try contradiction
      exact appendText_sound (by assumption) h
    · split at h <;> try contradiction
      subst f
      exact copyPush_sound _ h
    · split at h <;> try contradiction
      subst f
      exact copyByte_sound h
    · split at h <;> try contradiction
      subst f
      exact pushText_sound h
    · contradiction

/-- A nullary read of a persistent value or an existing modeled primitive. -/
def primitive (externs : Bool) (stored : Name → Option Value) (f : Name) (vs : List Value) (s : State) :
    Option (State × Value) :=
  match stored f with
  | some v => if vs.isEmpty && persistent s v then some (s, v) else none
  | none =>
    match Model.prim? f vs s with
    | some answer => some answer
    | none => if externs then externalCall f vs s else none

variable {u : CellUnit} {stored : Name → Option Value}

/-- The cell table takes priority over ordinary primitives. -/
theorem primitive_soundAt {g : GlobalInfo} {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : primitive u.externs stored f vs s = some (t, v)) : (machineAt u g stored).call f vs s t v := by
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
      exact externalCall_sound (p := Model.primsAt u.smallTags) h

/-- The ordinary initializer gets its arities from local declarations. -/
theorem primitive_sound {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : primitive u.externs stored f vs s = some (t, v)) : (machine u stored).call f vs s t v :=
  primitive_soundAt (g := GlobalInfo.ofDecls u.calls) h

/-- The calls allowed at a given nesting depth. -/
def Sound (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) : Prop :=
  ∀ ⦃f vs s t v⦄, call f vs s = some (t, v) → (machine u stored).call f vs s t v

/-- Model literals, constructors and calls in a single let binding. -/
def stepsAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (call : Closing.Pack.Handler) :
    Summaries (machineAt u g stored) where
  literal := Model.literal?
  call := call
  box := box
  box_sound _ _ _ _ _ h := box_sound h
  ctor info fields state := some (state.constructorAllocation info fields)
  ctor_sound _ _ _ _ _ h :=
    ConstructorAllocation.iff_constructorAllocation_eq.mpr (Option.some.inj h)

/-- Readback at the local arities. -/
def steps (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) :
    Summaries (machine u stored) :=
  stepsAt u (GlobalInfo.ofDecls u.calls) stored call

/-- A call evaluator may use the target arities recorded outside the local module. -/
def SoundAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value)
    (call : Closing.Pack.Handler) : Prop :=
  ∀ ⦃f vs s t v⦄, call f vs s = some (t, v) → (machineAt u g stored).call f vs s t v

/-- Use ordinary readback for allocations and calls, extending it with field reads. -/
def assignAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (call : Closing.Pack.Handler)
    (s : State) (d : LetDecl .impure) : Option (State × Value) :=
  match evalLet? (stepsAt u g stored call) s d.value with
  | some answer => some answer
  | none => (project s d.type d.value).map (s, ·)

/-- Both ways of evaluating an assignment give a step of the same source machine. -/
theorem assignAt_sound {g : GlobalInfo} {call : Closing.Pack.Handler}
    {s t : State} {d : LetDecl .impure} {v : Value}
    (sound : SoundAt u g stored call) (h : assignAt u g stored call s d = some (t, v)) :
    EvalLet (machineAt u g stored) s d.type d.value t v := by
  unfold assignAt at h
  split at h
  · cases h
    exact evalLet?_sound (rt := machineAt u g stored) (c := (machineAt u g stored).call)
      (σ := stepsAt u g stored call) (fun _ _ _ _ a => Model.literal?_iff.mp a)
      (fun _ _ _ _ _ a => sound a) (by assumption)
  · obtain ⟨_, field, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact project_sound rfl field

/-- Ordinary initializer assignment at local arities. -/
def assign (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler)
    (s : State) (d : LetDecl .impure) : Option (State × Value) :=
  assignAt u (GlobalInfo.ofDecls u.calls) stored call s d

/-- Ordinary readback is the local instance of the arity-aware evaluator. -/
theorem assign_sound {call : Closing.Pack.Handler} {s t : State} {d : LetDecl .impure} {v : Value}
    (sound : Sound u stored call) (h : assign u stored call s d = some (t, v)) :
    EvalLet (machine u stored) s d.type d.value t v :=
  assignAt_sound (g := GlobalInfo.ofDecls u.calls) sound h

/-- Run with the in-scope join declarations. Jumps consume fuel even for a backward edge. -/
def pathIn (smallTags : Bool) (step : State → LetDecl .impure → Option (State × Value)) :
    Nat → JoinEnv → State → Code .impure → Option (State × Value)
  | 0, _, _, _ => none
  | fuel + 1, joins, s, .jp d k =>
    pathIn smallTags step fuel (joins.insert d) s k
  | fuel + 1, joins, s, .jmp x args => do
    let (t, body) ← jump joins s x args
    pathIn smallTags step fuel joins t body
  | fuel + 1, joins, s, .oset x i a k => do
    let t ← putField s x i a
    pathIn smallTags step fuel joins t k
  | fuel + 1, joins, s, .cases c => do
    let discr ← s.read c.discr
    let tag ← discr.readTag? smallTags s
    let k ← selectAlt? tag c.alts.toList
    pathIn smallTags step fuel joins s k
  | fuel + 1, joins, s, .let d k => do
    let (t, v) ← step s d
    pathIn smallTags step fuel joins (t.write d.fvarId v) k
  | fuel + 1, joins, s, .sset x i offset y ty k => do
    let t ← store s x i offset y ty
    pathIn smallTags step fuel joins t k
  | fuel + 1, joins, s, .inc x _ _ true k =>
    if (s.read x).isSome then pathIn smallTags step fuel joins s k else none
  | fuel + 1, joins, s, .inc x n check false k => do
    let v ← s.read x
    let t ← retain s n check v
    pathIn smallTags step fuel joins t k
  | fuel + 1, joins, s, .dec x n check keep objs k => do
    let v ← s.read x
    let t ← dropRef s v n check keep objs
    pathIn smallTags step fuel joins t k
  | _ + 1, _, s, .return x => (s.read x).map (s, ·)
  | _, _, _, _ => none

/-- A sound evaluator for assignments suffices for all the control and reference-count steps. -/
theorem pathIn_sound {joins : JoinEnv} {s t : State} {v : Value} {code : Code .impure} {fuel : Nat}
    {g : GlobalInfo} {step : State → LetDecl .impure → Option (State × Value)}
    (sound : ∀ ⦃s d t v⦄, step s d = some (t, v) →
      EvalLet (machineAt u g stored) s d.type d.value t v)
    (h : pathIn u.smallTags step fuel joins s code = some (t, v)) :
    Exec (machineAt u g stored) joins s code (.returned v t) := by
  induction fuel generalizing joins s code with
  | zero => contradiction
  | succ fuel ih =>
    cases code <;> try (simp only [pathIn, reduceCtorEq] at h; done)
    case jp d k =>
      rw [pathIn] at h
      exact .joinPoint (ih h)
    case jmp x args =>
      rw [pathIn] at h
      obtain ⟨⟨_, _⟩, jumped, more⟩ := Option.bind_eq_some_iff.mp h
      exact jump_sound jumped (ih more)
    case oset x i a k _ =>
      rw [pathIn] at h
      obtain ⟨_, wrote, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, read, arg, set⟩ := putField_sound
        (p := (layer u stored).closeCallsAt g u.calls) wrote
      exact .objectSet read arg set (ih more)
    case cases c =>
      rw [pathIn] at h
      obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tag, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, pick, more⟩ := Option.bind_eq_some_iff.mp rest
      exact .cases read tag pick (ih more)
    case «let» d k =>
      rw [pathIn] at h
      obtain ⟨⟨next, x⟩, step, more⟩ := Option.bind_eq_some_iff.mp h
      exact .letStep (sound step) (ih more)
    case inc x n check keep k _ =>
      cases keep
      · rw [pathIn] at h
        obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, step, more⟩ := Option.bind_eq_some_iff.mp rest
        exact .increment read (retain_sound step) (ih more)
      · simp only [pathIn] at h
        split at h <;> try contradiction
        rename_i found
        obtain ⟨held, read⟩ := Option.isSome_iff_exists.mp found
        exact .increment read (Increment.persistent held n check s) (ih h)
    case sset x i offset y ty k _ =>
      simp only [pathIn] at h
      obtain ⟨next, wrote, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, w, read, read', set⟩ := store_sound wrote
      exact .scalarSet read read' set (ih more)
    case dec x n check keep objs k _ =>
      rw [pathIn] at h
      obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, step, more⟩ := Option.bind_eq_some_iff.mp rest
      exact .decrement read (dropRef_sound step) (ih more)
    case «return» x =>
      rw [pathIn] at h
      obtain ⟨_, read, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact .return read

/-- Start an initializer or one of its helpers with an empty jump table. -/
def pathWith (smallTags : Bool) (step : State → LetDecl .impure → Option (State × Value))
    (fuel : Nat) : State → Code .impure → Option (State × Value) :=
  pathIn smallTags step fuel .empty

/-- Every successful run gives an execution from the empty join environment. -/
theorem pathWith_sound {s t : State} {v : Value} {code : Code .impure} {fuel : Nat}
    {g : GlobalInfo} {step : State → LetDecl .impure → Option (State × Value)}
    (sound : ∀ ⦃s d t v⦄, step s d = some (t, v) →
      EvalLet (machineAt u g stored) s d.type d.value t v)
    (h : pathWith u.smallTags step fuel s code = some (t, v)) :
    Exec (machineAt u g stored) .empty s code (.returned v t) := by
  exact pathIn_sound sound h

/-- Replay a finite path, selecting branches by the tag from the actual local. -/
def path (u : CellUnit) (stored : Name → Option Value) (call : Closing.Pack.Handler) :
    Nat → State → Code .impure → Option (State × Value) :=
  pathWith u.smallTags (assign u stored call)

/-- Every selected alternative and every assignment belongs to the original execution. -/
theorem path_sound {s t : State} {v : Value} {code : Code .impure} {fuel : Nat}
    {call : Closing.Pack.Handler} (sound : Sound u stored call)
    (h : path u stored call fuel s code = some (t, v)) :
    Exec (machine u stored) .empty s code (.returned v t) :=
  pathWith_sound (u := u) (g := GlobalInfo.ofDecls u.calls) (stored := stored)
    (step := assign u stored call) (fun _ _ _ _ => assign_sound sound) h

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
def invokeAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) : Nat → Closing.Pack.Handler
  | 0 => primitive u.externs stored
  | fuel + 1 => fun f vs s =>
    match u.calls.find? (·.name == f) with
    | none => primitive u.externs stored f vs s
    | some d => do
      let .code code := d.value | none
      let entry ← bindParams (machineAt u g stored) d.params.toList vs (Model.enter s)
      let (last, v) ← pathWith u.smallTags (assignAt u g stored (invokeAt u g stored fuel)) 256 entry code
      return (Model.leave s last, v)

/-- A bounded call is witnessed by a primitive step or a returning body. -/
theorem invokeAt_sound {g : GlobalInfo} (fuel : Nat) : SoundAt u g stored (invokeAt u g stored fuel) := by
  induction fuel with
  | zero => intro f vs s t v h; exact primitive_soundAt h
  | succ fuel ih =>
    intro f vs s t v h
    rw [invokeAt] at h
    dsimp only at h
    split at h
    · exact primitive_soundAt h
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
      let rt := model ((layer u stored).withPartialApply g)
      exact closedCall_body (rt := rt) (prim := (layer u stored).call)
        (enter := Model.enter) (leave := Model.leave) (vs := vs) (s := s) (s₀ := entry)
        (s₁ := last) (r := result) member eq
        ((bindParams_withCall (rt := rt) (machineAt u g stored).call d.params.toList vs
          (Model.enter s)).symm.trans bind) (pathWith_sound (u := u) (g := g) (stored := stored)
            (step := assignAt u g stored (invokeAt u g stored fuel))
            (fun _ _ _ _ => assignAt_sound ih) ran)

/-- Local helper calls with arities derived from the initializer's declarations. -/
def invoke (u : CellUnit) (stored : Name → Option Value) : Nat → Closing.Pack.Handler :=
  invokeAt u (GlobalInfo.ofDecls u.calls) stored

/-- Every call of the ordinary replay is an execution at local arities. -/
theorem invoke_sound (fuel : Nat) : Sound u stored (invoke u stored fuel) :=
  invokeAt_sound (g := GlobalInfo.ofDecls u.calls) fuel

end CertiLean.EndToEnd.CellReplay
