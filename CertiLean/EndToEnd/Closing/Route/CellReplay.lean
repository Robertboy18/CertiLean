/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.FilledCells
public import CertiLean.EndToEnd.Closing.Route.CellArray
public import CertiLean.EndToEnd.Closing.Route.CellName
public import CertiLean.EndToEnd.Closing.Route.CellPosition
public import CertiLean.EndToEnd.Closing.Route.CellUnbox

/-! # Concrete source replay for cached values

Evaluate with the exact primitive switches of each initializer. Reads of earlier
cells require persistence in the current heap. Fuel limits the search only.

The evaluator runs on any representation of the source state (`Stored`). A primitive call changes only argument
addresses and fresh allocations (`Local`), except when an owned array operation explicitly retains
or releases its elements on the represented heap.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean Lean.Compiler.LCNF CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit InitializersRun)
open CertiLean.Source Readback
open Stored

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

/-- A primary call relation and the proof that it includes all ordinary
primitives. No change to local steps or calls through the extern tables. -/
structure Basis where
  call : Name → List Value → State → State → Value → Prop
  ordinary : ∀ ⦃f vs s t v⦄, Model.Prim f vs s t v → call f vs s t v

/-- The original primitive relation, with no target-specific rules. -/
def portable : Basis := ⟨Model.Prim, fun _ _ _ _ _ h => h⟩

/-- Install the same tag mode, external answers and prior cells in either model. -/
abbrev Basis.layer (b : Basis) (u : CellUnit) (stored : Name → Option Value) :=
  ((({ Model.prims with call := b.call } : Primitives).withSmallTags u.smallTags).withTablesIf
    u.externs).withWarmCells stored

/-- Resolve ordinary calls and local helpers at the same recorded arities. -/
abbrev Basis.machine (b : Basis) (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) :=
  model ((b.layer u stored).closeCallsAt g u.calls)

/-- Table dispatch keeps the inclusion of primary calls. -/
private theorem Basis.warm (b : Basis) (u : CellUnit) (stored : Name → Option Value)
    (f : Name) (vs : List Value) (s t : State) (v : Value) :
    (CellReplay.layer u stored).call f vs s t v → (b.layer u stored).call f vs s t v := by
  apply Primitives.withWarmCells_mono
  unfold Model.routePrims
  generalize u.externs = e
  cases e with
  | none => exact fun h => b.ordinary h
  | tables =>
    exact Primitives.withTables_mono (p := Model.primsAt u.smallTags)
      (q := ({ Model.prims with call := b.call } : Primitives).withSmallTags u.smallTags)
      (fun h => b.ordinary h)

/-- Local helper bodies and all their nested primitive steps can be replayed
after expanding the primary calls. -/
theorem Basis.wider (b : Basis) (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value)
    (f : Name) (vs : List Value) (s t : State) (v : Value) :
    (machineAt u g stored).call f vs s t v → (b.machine u g stored).call f vs s t v := by
  exact closedCall_mono (rt := model ((CellReplay.layer u stored).withPartialApply g))
    (b.layer u stored).call (b.warm u stored)

/-- Additional modeled calls for scalar results, arrays and a finished task, after the in-place rules. -/
def externalCall (f : Name) (vs : List Value) (s : State) : Option (State × Value) :=
  if f = ``Name.beq then
    match vs with
    | [x, y] => decNames s x y
    | _ => none
  else match table f vs s with
  | some answer => some answer
  | none => match vs with
    | [arg] => unaryCall f arg s
    | [.scalar a, .scalar b] => mixCall f a b s
    | [.heap a, .heap b] =>
      if f = ``String.append ∨ f = ``String.Internal.append then appendText s a b
      else if f = ``String.decEq then decText s a b else none
    | [.heap a, .tagged i, arg] => textAt f a i arg s
    | [.heap a, .heap b, .tagged i, .tagged j, .tagged n, _, _] => compareSlices f s a b i j n
    | [_, .heap a, v] => if f = ``Array.push then copyPush s a v else none
    | [.heap a, .scalar (.uint8 b)] => if f = ``ByteArray.push then copyByte s a b else none
    | [.heap a, .scalar (.uint32 c)] => if f = ``String.push then pushText s a c else none
    | [.tagged _, v] =>
      if f = ``Task.pure ∧ objectSlot v = true then some (s.allocate (Model.CellKind.finished.object v))
      else none
    | _ => none

/-- Both lookups are steps of the same table layer. -/
theorem externalCall_sound {gives : Source.Model.ForeignAnswers} {p : Primitives} {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : externalCall f vs s = some (t, v)) : (p.withTables gives).call f vs s t v := by
  unfold externalCall at h
  split at h
  · subst f
    split at h <;> try contradiction
    exact (decNames_sound (p := p) (gives := gives) h).1
  split at h
  · cases h
    exact table_sound (by assumption)
  · split at h
    · exact unaryCall_sound h
    · exact mixCall_sound h
    · split at h
      · exact appendText_sound (by assumption) h
      · split at h <;> try contradiction
        subst f
        exact (decText_sound (p := p) (gives := gives) h).1
    · exact (textAt_sound (p := p) (gives := gives) (changed := []) h).1
    · exact (compareSlices_sound (p := p) (gives := gives) _ _ h).1
    · split at h <;> try contradiction
      subst f
      exact copyPush_sound _ h
    · split at h <;> try contradiction
      subst f
      exact copyByte_sound h
    · split at h <;> try contradiction
      subst f
      exact pushText_sound h
    · split at h <;> try contradiction
      rename_i v _ finished
      obtain ⟨rfl, object⟩ := finished
      refine .inr ⟨.fixed .refs, Model.RefOp.make .finished, rfl, v, ⟨_, rfl⟩, ?_, Option.some.inj h⟩
      cases v <;> first | trivial | contradiction
    · contradiction

/-- Both lookups change no object except those among the arguments. -/
theorem externalCall_local {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : externalCall f vs s = some (t, v)) : Local (addresses vs) s t := by
  unfold externalCall at h
  split at h
  · split at h <;> try contradiction
    rw [(decNames_sound (p := Model.prims) (gives := .none) h).2]
    exact .refl ..
  split at h
  · cases h
    exact table_local (by assumption)
  · split at h
    · exact unaryCall_local h
    · unfold mixCall at h
      split at h
      · split at h <;> cases h
        exact .refl ..
      · split at h <;> cases h
        exact .refl ..
      · contradiction
    · split at h
      · exact appendText_local h
      · split at h <;> try contradiction
        rw [(decText_sound (p := Model.prims) (gives := .none) h).2]
        exact .refl ..
    · exact (textAt_sound (p := Model.prims) (gives := .none) h).2
    · rw [(compareSlices_sound (p := Model.prims) (gives := .none) (.tagged 0) (.tagged 0) h).2]
      exact .refl ..
    · split at h <;> try contradiction
      exact copyPush_local h
    · split at h <;> try contradiction
      exact copyByte_local h
    · split at h <;> try contradiction
      exact pushText_local h
    · split at h <;> try contradiction
      have made : (s.allocate _).1 = t := congrArg Prod.fst (Option.some.inj h)
      exact made ▸ (Local.refl ..).allocate _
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

/-- A read of a cell keeps the state, and every other primitive is local. -/
theorem primitive_local {externs : Bool} {stored : Name → Option Value} {f : Name} {vs : List Value}
    {s t : State} {v : Value} (h : primitive externs stored f vs s = some (t, v)) :
    Local (addresses vs) s t := by
  unfold primitive at h
  split at h
  · split at h <;> cases h
    exact .refl ..
  · split at h
    · rename_i answer found
      cases h
      exact .prim (Model.prim?_iff.mp found)
    · split at h <;> try contradiction
      exact externalCall_local h

variable {u : CellUnit} {stored : Name → Option Value} {σ : Type} [Stored σ]

/-- A call evaluated on a representation of the state. -/
abbrev Handler (σ : Type) := Name → List Value → σ → Option (σ × Value)

/-- A primitive call on the represented state. -/
def primitiveAt (externs : Bool) (stored : Name → Option Value) : Handler σ := fun f vs s =>
  match primitive externs stored f vs (view s) with
  | none => if externs && (stored f).isNone then arrayAt f vs s else none
  | some (t, v) => some (adopt s (addresses vs) t, v)

/-- Use a table operation only when the replay carries the table runtime.
None of these steps may depend on a particular foreign answer. -/
private theorem enabledCall {e : Model.Externs} {small : Bool} {f : Name}
    {vs : List Value} {s t : State} {v : Value} (active : e.on = true)
    (step : ∀ gives, ((Model.primsAt small).withTables gives).call f vs s t v) :
    (Model.routePrims e small).call f vs s t v := by
  cases e with
  | none => contradiction
  | tables => exact step _

/-- The cell table takes priority over ordinary primitives. -/
theorem primitive_soundAt {g : GlobalInfo} {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : primitive u.externs.on stored f vs s = some (t, v)) : (machineAt u g stored).call f vs s t v := by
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
      exact enabledCall on fun _ => externalCall_sound h

/-- A primitive call of the replay is a primitive call of the source. -/
theorem primitiveAt_sound {g : GlobalInfo} {f : Name} {vs : List Value} {s t : σ} {v : Value}
    (h : primitiveAt u.externs.on stored f vs s = some (t, v)) :
    (machineAt u g stored).call f vs (view s) (view t) v := by
  unfold primitiveAt at h
  split at h
  · split at h <;> try contradiction
    rename_i allowed
    obtain ⟨active, unheld⟩ := Bool.and_eq_true_iff.mp allowed
    apply closedCall_prim
    unfold layer
    rw [Primitives.withWarmCells_call_other (Option.isNone_iff_eq_none.mp unheld)]
    exact enabledCall active fun _ => arrayAt_sound h
  · rename_i found
    cases h
    rw [view_adopt (primitive_local found)]
    exact primitive_soundAt found

/-- A call evaluator may use the target arities recorded outside the local module. -/
def SoundAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (call : Handler σ) : Prop :=
  ∀ ⦃f vs s t v⦄, call f vs s = some (t, v) →
    (machineAt u g stored).call f vs (view s) (view t) v

/-- A call evaluator at the expanded primitive relation. -/
def Basis.Sound (b : Basis) (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value)
    (call : Handler σ) : Prop :=
  ∀ ⦃f vs s t v⦄, call f vs s = some (t, v) → (b.machine u g stored).call f vs (view s) (view t) v

/-- The calls allowed at a given nesting depth, at the arities of the local declarations. -/
abbrev Sound (u : CellUnit) (stored : Name → Option Value) (call : Handler σ) : Prop :=
  SoundAt u (GlobalInfo.ofDecls u.calls) stored call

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

/-- Evaluate an assignment that is not a call. It changes no old object. -/
def assignOther (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (s : σ) (ty : Expr)
    (rhs : LetValue .impure) : Option (σ × Value) :=
  match evalLet? (stepsAt u g stored fun _ _ _ => none) (view s) rhs with
  | some (t, v) => some (adopt s [] t, v)
  | none => (project (view s) ty rhs).map (s, ·)

/-- Literals, constructors and boxes allocate at most their result. -/
theorem evalLet?_local {g : GlobalInfo} {s t : State} {rhs : LetValue .impure} {v : Value}
    (h : evalLet? (stepsAt u g stored fun _ _ _ => none) s rhs = some (t, v)) : Local [] s t := by
  unfold evalLet? at h
  split at h
  · exact .literal (Model.literal?_iff.mp h)
  · split at h <;> contradiction
  · split at h <;> try contradiction
    have same : (State.constructorAllocation s _ _).1 = t := congrArg Prod.fst (Option.some.inj h)
    exact same ▸ .constructor
  · split at h <;> try contradiction
    exact .box (box_sound h)
  · cases h
    exact .refl ..
  all_goals contradiction

/-- Both ways of evaluating an assignment give a step of the same source machine. -/
theorem assignOther_sound {g : GlobalInfo} {s t : σ} {ty : Expr} {rhs : LetValue .impure} {v : Value}
    (h : assignOther u g stored s ty rhs = some (t, v)) :
    EvalLet (machineAt u g stored) (view s) ty rhs (view t) v := by
  unfold assignOther at h
  split at h
  · rename_i found
    cases h
    rw [view_adopt (evalLet?_local found)]
    exact evalLet?_sound (rt := machineAt u g stored) (c := (machineAt u g stored).call)
      (σ := stepsAt u g stored fun _ _ _ => none) (fun _ _ _ _ a => Model.literal?_iff.mp a)
      (fun _ _ _ _ _ a => by contradiction) found
  · obtain ⟨_, field, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact project_sound rfl field

/-- Allocate a partial application, after a check of its fixed arguments against the arity of its target. -/
def partialApply (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (s : σ) (f : Name)
    (args : List (Arg .impure)) : Option (σ × Value) := do
  let vs ← evalArgs? (machineAt u g stored) (view s) args
  let n ← g.functionArity f
  if vs.length < n ∧ vs.all objectSlot = true then
    some (adopt s [] ((view s).allocateClosure f n vs).1, .heap (view s).next)
  else none

/-- The recorded arity, the fixed arguments and the allocation give the step of a partial application. -/
theorem partialApply_sound {g : GlobalInfo} {s t : σ} {ty : Expr} {f : Name} {args : Array (Arg .impure)}
    {v : Value} (h : partialApply u g stored s f args.toList = some (t, v)) :
    EvalLet (machineAt u g stored) (view s) ty (.pap f args) (view t) v := by
  obtain ⟨vs, read, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, arity, step⟩ := Option.bind_eq_some_iff.mp rest
  split at step <;> try contradiction
  rename_i ok
  cases step
  have made : Local [] (view s) ((view s).allocateClosure f n vs).1 := (Local.refl ..).allocate _
  rw [view_adopt made]
  refine .partialApply (evalArgs?_sound read)
    (closurePartialApply_iff.mpr ⟨n, arity, ok.1, ?_, rfl, rfl⟩)
  intro v mem
  have slot := List.all_eq_true.mp ok.2 v mem
  cases v <;> first | trivial | contradiction

set_option backward.match.sparseCases false in
/-- Evaluate a call on the represented state, and every other assignment as a source step. -/
def assignAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (call : Handler σ)
    (s : σ) (d : LetDecl .impure) : Option (σ × Value) :=
  match d.value with
  | .fap f args _ =>
    match evalArgs? (machineAt u g stored) (view s) args.toList with
    | none => none
    | some vs => call f vs s
  | .pap f args _ => partialApply u g stored s f args.toList
  | .unbox x => do
    let v ← (view s).read x
    return (s, ← unpackAt d.type (view s) v)
  | rhs => assignOther u g stored s d.type rhs

/-- Every assignment of the replay is a step of the source machine. -/
theorem Basis.assign (b : Basis) {g : GlobalInfo} {call : Handler σ} {s t : σ} {d : LetDecl .impure} {v : Value}
    (sound : b.Sound u g stored call) (h : assignAt u g stored call s d = some (t, v)) :
    EvalLet (b.machine u g stored) (view s) d.type d.value (view t) v := by
  unfold assignAt at h
  split at h
  · rename_i value
    split at h <;> try contradiction
    rename_i read
    rw [value]
    exact .fullApply (evalArgs_withCall (rt := machineAt u g stored)
      (c := (b.machine u g stored).call) (evalArgs?_sound read)) (sound h)
  · rename_i value
    rw [value]
    exact evalLet_mono (b.wider u g stored) (partialApply_sound h)
  · rename_i value
    obtain ⟨_, read, step⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, unboxed, answer⟩ := Option.bind_eq_some_iff.mp step
    cases answer
    rw [value]
    exact .unbox read (unpackAt_sound unboxed)
  · exact evalLet_mono (b.wider u g stored) (assignOther_sound h)

/-- The ordinary assignment rule uses the portable basis. -/
theorem assignAt_sound {g : GlobalInfo} {call : Handler σ} {s t : σ} {d : LetDecl .impure} {v : Value}
    (sound : SoundAt u g stored call) (h : assignAt u g stored call s d = some (t, v)) :
    EvalLet (machineAt u g stored) (view s) d.type d.value (view t) v :=
  portable.assign sound h

/-- Bind the result of an assignment. -/
def onLet (step : σ → LetDecl .impure → Option (σ × Value)) (more : σ → Option (σ × Value)) (s : σ)
    (d : LetDecl .impure) : Option (σ × Value) :=
  match step s d with
  | none => none
  | some (t, v) => settle v fun v => force (write t d.fvarId v) more

/-- Continue in the target of a jump. -/
def onJump (more : σ → Code .impure → Option (σ × Value)) (joins : JoinEnv) (s : σ) (x : FVarId)
    (args : Array (Arg .impure)) : Option (σ × Value) :=
  match jump joins s x args with
  | none => none
  | some (t, body) => force t fun t => more t body

/-- Take over the state after a write to the object at a local. -/
def onWrite (more : σ → Option (σ × Value)) (s : σ) (x : FVarId) (wrote : Option State) :
    Option (σ × Value) :=
  match (view s).read x, wrote with
  | some v, some t => force (adopt s (addresses [v]) t) more
  | _, _ => none

/-- Select a branch by the tag from the actual local. -/
def onCases (smallTags : Bool) (more : σ → Code .impure → Option (σ × Value)) (s : σ)
    (c : Cases .impure) : Option (σ × Value) :=
  ((view s).read c.discr).bind fun discr => (discr.readTag? smallTags (view s)).bind fun tag =>
    (selectAlt? tag c.alts.toList).bind (more s)

/-- Retain the value of a local, unless it is persistent. -/
def onInc (more : σ → Option (σ × Value)) (s : σ) (x : FVarId) (n : Nat) (check keep : Bool) :
    Option (σ × Value) :=
  ((view s).read x).bind fun v =>
    match keep with
    | true => more s
    | false => (retain (view s) n check v).bind fun t => force (adopt s (addresses [v]) t) more

/-- Drop the value of a local. -/
def onDec (more : σ → Option (σ × Value)) (s : σ) (x : FVarId) (n : Nat) (check keep : Bool)
    (known : Option Nat) : Option (σ × Value) :=
  ((view s).read x).bind fun v => (dropRef s v n check keep known).bind fun t => force t more

/-- Delete a uniquely held object directly, without releasing its
children. The subsequent heap check must still find each persistent cell. -/
def onDelete (more : σ → Option (σ × Value)) (s : σ) (x : FVarId) : Option (σ × Value) := do
  let .heap a ← (view s).read x | none
  let o ← (view s).heap a
  let .singleThreaded 1 := o.header.references | none
  force (eraseAt s a) more

set_option backward.match.sparseCases false in
/-- Evaluate one node of the code and continue with `more`. Each case is a definition of its own, so that
the kernel copies only the one that it takes. -/
def node (smallTags : Bool) (step : σ → LetDecl .impure → Option (σ × Value))
    (more : JoinEnv → σ → Code .impure → Option (σ × Value)) (joins : JoinEnv) (s : σ) :
    Code .impure → Option (σ × Value)
  | .jp d k => more (joins.insert d) s k
  | .jmp x args => onJump (more joins) joins s x args
  | .oset x i a k => onWrite (fun s => more joins s k) s x (putField (view s) x i a)
  | .cases c => onCases smallTags (more joins) s c
  | .let d k => onLet step (fun s => more joins s k) s d
  | .sset x i offset y ty k => onWrite (fun s => more joins s k) s x (store (view s) x i offset y ty)
  | .inc x n check keep k => onInc (fun s => more joins s k) s x n check keep
  | .dec x n check keep known k => onDec (fun s => more joins s k) s x n check keep known
  | .del x k => onDelete (fun s => more joins s k) s x
  | .return x => ((view s).read x).map (s, ·)
  | _ => none

/-- Run with the in-scope join declarations. Jumps consume fuel even for a backward edge. -/
def pathIn (smallTags : Bool) (step : σ → LetDecl .impure → Option (σ × Value)) :
    Nat → JoinEnv → σ → Code .impure → Option (σ × Value)
  | 0 => fun _ _ _ => none
  | fuel + 1 => node smallTags step (pathIn smallTags step fuel)

/-- A sound evaluator for assignments suffices for all the control and reference-count steps. -/
theorem Basis.path (b : Basis) {joins : JoinEnv} {s t : σ} {v : Value} {code : Code .impure} {fuel : Nat}
    {g : GlobalInfo} {step : σ → LetDecl .impure → Option (σ × Value)}
    (sound : ∀ ⦃s d t v⦄, step s d = some (t, v) →
      EvalLet (b.machine u g stored) (view s) d.type d.value (view t) v)
    (h : pathIn u.smallTags step fuel joins s code = some (t, v)) :
    Exec (b.machine u g stored) joins (view s) code (.returned v (view t)) := by
  induction fuel generalizing joins s code with
  | zero => contradiction
  | succ fuel ih =>
    rw [pathIn] at h
    unfold node at h
    split at h
    · exact .joinPoint (ih h)
    · unfold onJump at h
      split at h <;> try contradiction
      rename_i jumped
      rw [force_eq] at h
      exact jump_sound jumped (ih h)
    · unfold onWrite at h
      split at h <;> try contradiction
      rename_i found wrote
      rw [force_eq] at h
      obtain ⟨_, _, read, arg, set⟩ := putField_sound
        (p := (b.layer u stored).closeCallsAt g u.calls) wrote
      obtain rfl := Option.some.inj (found.symm.trans read)
      have more := ih h
      rw [view_adopt (.objectSet set)] at more
      exact .objectSet read arg set more
    · obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tag, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, pick, more⟩ := Option.bind_eq_some_iff.mp rest
      exact .cases read tag pick (ih more)
    · unfold onLet at h
      split at h <;> try contradiction
      rename_i ran
      rw [settle_eq, force_eq] at h
      have more := ih h
      rw [view_write] at more
      exact .letStep (sound ran) more
    · unfold onWrite at h
      split at h <;> try contradiction
      rename_i found wrote
      rw [force_eq] at h
      obtain ⟨_, _, read, read', set⟩ := store_sound wrote
      obtain rfl := Option.some.inj (found.symm.trans read)
      have more := ih h
      rw [view_adopt (.scalarSet set)] at more
      exact .scalarSet read read' set more
    · rename_i x n check keep k
      obtain ⟨held, read, rest⟩ := Option.bind_eq_some_iff.mp h
      cases keep
      · obtain ⟨_, step, more⟩ := Option.bind_eq_some_iff.mp rest
        rw [force_eq] at more
        have more := ih more
        rw [view_adopt (.increment (retain_sound step))] at more
        exact .increment read (retain_sound step) more
      · exact .increment read (Increment.persistent held n check _) (ih rest)
    · obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, step, more⟩ := Option.bind_eq_some_iff.mp rest
      rw [force_eq] at more
      exact .decrement read (dropRef_sound step) (ih more)
    · obtain ⟨_, read, step⟩ := Option.bind_eq_some_iff.mp h
      split at step <;> try contradiction
      obtain ⟨_, found, rest⟩ := Option.bind_eq_some_iff.mp step
      split at rest <;> try contradiction
      rw [force_eq] at rest
      have more := ih rest
      rw [view_eraseAt] at more
      exact .delete read (DeleteObject.heap found) more
    · obtain ⟨_, read, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact .return read
    · contradiction

/-- Paths over ordinary calls use the portable basis. -/
theorem pathIn_sound {joins : JoinEnv} {s t : σ} {v : Value} {code : Code .impure} {fuel : Nat}
    {g : GlobalInfo} {step : σ → LetDecl .impure → Option (σ × Value)}
    (sound : ∀ ⦃s d t v⦄, step s d = some (t, v) →
      EvalLet (machineAt u g stored) (view s) d.type d.value (view t) v)
    (h : pathIn u.smallTags step fuel joins s code = some (t, v)) :
    Exec (machineAt u g stored) joins (view s) code (.returned v (view t)) :=
  portable.path sound h

/-- Start an initializer or one of its helpers with an empty jump table. Exhausting the
step budget gives no certificate. -/
def pathWith (smallTags : Bool) (step : σ → LetDecl .impure → Option (σ × Value)) :
    σ → Code .impure → Option (σ × Value) :=
  pathIn smallTags step 256 .empty

/-- Every successful run gives an execution from the empty join environment. -/
theorem pathWith_sound {s t : σ} {v : Value} {code : Code .impure}
    {g : GlobalInfo} {step : σ → LetDecl .impure → Option (σ × Value)}
    (sound : ∀ ⦃s d t v⦄, step s d = some (t, v) →
      EvalLet (machineAt u g stored) (view s) d.type d.value (view t) v)
    (h : pathWith u.smallTags step s code = some (t, v)) :
    Exec (machineAt u g stored) .empty (view s) code (.returned v (view t)) :=
  pathIn_sound sound h

/-- Replay the body of an initializer with the given calls, at the arities `g` of its partial applications. -/
def bodyAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (call : Handler σ) :
    σ → Code .impure → Option (σ × Value) :=
  pathWith u.smallTags (assignAt u g stored call)

/-- A successful evaluation of a body is a returning source execution at the same arities. -/
theorem bodyAt_sound {g : GlobalInfo} {s t : σ} {v : Value} {code : Code .impure} {call : Handler σ}
    (sound : SoundAt u g stored call) (h : bodyAt u g stored call s code = some (t, v)) :
    Exec (machineAt u g stored) .empty (view s) code (.returned v (view t)) :=
  pathWith_sound (fun _ _ _ _ => assignAt_sound sound) h

/-- Replay a successful body on any extension of the primary call relation. -/
theorem Basis.body (b : Basis) {g : GlobalInfo} {s t : σ} {v : Value} {code : Code .impure}
    {call : Handler σ} (sound : b.Sound u g stored call)
    (h : bodyAt u g stored call s code = some (t, v)) :
    Exec (b.machine u g stored) .empty (view s) code (.returned v (view t)) :=
  b.path (fuel := 256) (step := assignAt u g stored call) (fun _ _ _ _ => b.assign sound) h

/-- Replay the body of an initializer with the given calls, at the arities of its declarations. -/
def body (u : CellUnit) (stored : Name → Option Value) (call : Handler σ) :
    σ → Code .impure → Option (σ × Value) :=
  bodyAt u (GlobalInfo.ofDecls u.calls) stored call

/-- A successful body evaluation is a returning source execution. -/
theorem body_sound {s t : σ} {v : Value} {code : Code .impure} {call : Handler σ}
    (sound : Sound u stored call) (h : body u stored call s code = some (t, v)) :
    Exec (machine u stored) .empty (view s) code (.returned v (view t)) :=
  bodyAt_sound (g := GlobalInfo.ofDecls u.calls) sound h

/-- Run the body of a local helper with its arguments bound in a fresh frame. -/
def helper (smallTags : Bool) (step : σ → LetDecl .impure → Option (σ × Value)) (d : Decl .impure)
    (vs : List Value) (s : σ) : Option (σ × Value) := do
  let .code code := d.value | none
  let entry ← bind d.params.toList vs (enter s)
  let (last, v) ← force entry fun entry => pathWith smallTags step entry code
  return (leave s last, v)

/-- Resolve every local helper before using the supplied primitive evaluator.
The same evaluator also handles calls inside the resolved helper. -/
def invokeUsing (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value)
    (leaf : Handler σ) : Nat → Handler σ
  | 0 => leaf
  | fuel + 1 => fun f vs s =>
    match u.calls.find? (·.name == f) with
    | none => leaf f vs s
    | some d => helper u.smallTags (assignAt u g stored (invokeUsing u g stored leaf fuel)) d vs s

/-- Run a local helper, or a primitive call when no helper has the name. -/
def invokeAt (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) : Nat → Handler σ :=
  invokeUsing u g stored (primitiveAt u.externs.on stored)

/-- A bounded call is witnessed by a primitive step or a returning body. -/
theorem Basis.invoke (b : Basis) {g : GlobalInfo} {leaf : Handler σ}
    (ok : b.Sound u g stored leaf) (fuel : Nat) :
    b.Sound u g stored (invokeUsing u g stored leaf fuel) := by
  induction fuel with
  | zero => intro f vs s t v h; exact ok h
  | succ fuel ih =>
    intro f vs s t v h
    rw [invokeUsing] at h
    dsimp only at h
    split at h
    · exact ok h
    rename_i d found
    have member := List.mem_of_find?_eq_some found
    have good := List.find?_some found
    have same : d.name = f := beq_iff_eq.mp good
    subst f
    unfold helper at h
    cases eq : d.value with
    | extern => simp [eq] at h
    | code code =>
      simp only [eq] at h
      obtain ⟨entry, bound, step⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨last, result⟩, ran, returned⟩ := Option.bind_eq_some_iff.mp step
      cases returned
      rw [force_eq] at ran
      rw [view_leave]
      let rt := model ((b.layer u stored).withPartialApply g)
      have entered := bind_sound (p := (b.layer u stored).closeCallsAt g u.calls) bound
      rw [view_enter] at entered
      exact closedCall_body (rt := rt) (prim := (b.layer u stored).call)
        (enter := Model.enter) (leave := Model.leave) (vs := vs) (s := view s) (s₀ := view entry)
        (s₁ := view last) (r := result) member eq
        ((bindParams_withCall (rt := rt) (b.machine u g stored).call d.params.toList vs
          (Model.enter (view s))).symm.trans entered) (b.path (fuel := 256) (joins := .empty) (u := u) (g := g) (stored := stored)
            (step := assignAt u g stored (invokeUsing u g stored leaf fuel))
            (fun _ _ _ _ => b.assign ih) ran)

/-- Any proved primitive evaluator remains sound when local declarations
are resolved first at each nested call. -/
theorem invokeUsing_sound {g : GlobalInfo} {leaf : Handler σ} (ok : SoundAt u g stored leaf)
    (fuel : Nat) : SoundAt u g stored (invokeUsing u g stored leaf fuel) :=
  portable.invoke ok fuel

/-- A bounded call on the ordinary primitive evaluator. -/
theorem invokeAt_sound {g : GlobalInfo} (fuel : Nat) :
    SoundAt u g stored (invokeAt (σ := σ) u g stored fuel) :=
  invokeUsing_sound (fun _ _ _ _ _ => primitiveAt_sound) fuel

/-- Local helper calls with arities derived from the initializer's declarations. -/
def invoke (u : CellUnit) (stored : Name → Option Value) : Nat → Handler σ :=
  invokeAt u (GlobalInfo.ofDecls u.calls) stored

/-- Every call of the ordinary replay is an execution at local arities. -/
theorem invoke_sound (fuel : Nat) : Sound u stored (invoke (σ := σ) u stored fuel) :=
  invokeAt_sound (g := GlobalInfo.ofDecls u.calls) fuel

end CertiLean.EndToEnd.CellReplay
