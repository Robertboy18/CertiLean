/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellPublication.Fresh
public import CertiLean.EndToEnd.Closing.Route.OrderedStages

/-! # Source execution of initializers that allocate a fresh cell -/

@[expose] public section

namespace CertiLean.EndToEnd.CellPublication

open Lean CertiLean.Runtime CertiLean.Source
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit CellWalk RouteConfig)
open CellReplay CellReplay.Stored

/-- Use the independent walk exactly at layouts holding all counted
container fields. -/
def method (need : RouteConfig) (drops : need.drops = true) : CellWalk need where
  source := Mark
  memory := MemoryMark
  preserves := fun h => h.preserves
  walk := fun framed => CellPublication.walk framed drops

/-- The exact arguments of the three operations, including the erased
type arguments and the state token of a reference allocation. -/
def constructor (f : Name) (vs : List Value) : Option (Model.CellKind × Value) :=
  match vs with
  | [_, x] =>
    if f = ``Thunk.mk then some (.delayed, x)
    else if f = ``Thunk.pure then some (.forced, x) else none
  | [_, _, x, _] => if f = ``ST.Prim.mkRef then some (.ref, x) else none
  | _ => none

/-- The operation and arguments are those of the source rule. -/
theorem constructor_sound {f : Name} {vs : List Value} {k : Model.CellKind} {x : Value}
    (h : constructor f vs = some (k, x)) :
    (Model.RefOp.make k).name = f ∧ Model.RefOp.Args k vs x := by
  unfold constructor at h
  split at h
  · split at h
    · cases h
      exact ⟨by symm; assumption, _, rfl⟩
    · split at h <;> try contradiction
      cases h
      exact ⟨by symm; assumption, _, rfl⟩
  · split at h <;> try contradiction
    cases h
    exact ⟨by symm; assumption, _, _, _, rfl⟩
  · contradiction

variable {σ : Type} [Stored σ]

/-- Preserve the precedence of warm cells and the primitive switches of
the initializer. No step inspects a foreign answer. -/
def step (externs : Bool) (stored : Name → Option Value) : Handler σ := fun f vs s =>
  match externs, stored f, constructor f vs with
  | true, none, some (k, x) =>
    if objectSlot x then
      some (adopt s [] ((view s).allocate (k.object x)).1, .heap (view s).next)
    else none
  | _, _, _ => primitiveAt externs stored f vs s

/-- The new primitive branch is precisely the existing reference-table
allocation step. All other branches use the ordinary primitive replay. -/
theorem step_sound {u : CellUnit} {g : GlobalInfo} {stored : Name → Option Value} :
    SoundAt u g stored (step (σ := σ) u.externs.on stored) := by
  intro f vs s t v h
  unfold step at h
  split at h
  · rename_i k x active missing chosen
    split at h <;> try contradiction
    rename_i object
    cases h
    have alloc : Local [] (view s) ((view s).allocate (k.object x)).1 :=
      (Local.refl ..).allocate _
    rw [view_adopt alloc]
    obtain ⟨named, args⟩ := constructor_sound chosen
    apply closedCall_prim
    unfold layer
    rw [Primitives.withWarmCells_call_other missing]
    cases eq : u.externs with
    | none => rw [eq] at active; contradiction
    | tables =>
      refine .inr ⟨.fixed .refs, Model.RefOp.make k, named, x, args, ?_, rfl⟩
      cases x <;> first | trivial | contradiction
  · exact primitiveAt_sound h

/-- The initializer execution at the actual arities and stored values. -/
def replay (start fuel : Nat) (arities : CellUnit → GlobalInfo) : Evaluator σ :=
  CellBuilder.replayUsing step start fuel arities

/-- Preserve the existing execution, initial objects and width checks. -/
theorem replay_sound {need : RouteConfig} {start fuel : Nat}
    {arities : CellUnit → GlobalInfo} {u : CellUnit} {stored : Name → Option Value}
    {s t : σ} {v : Value} (all : need.MarksAll)
    (ran : replay start fuel arities u stored s = some (t, v)) :
    Exec (machineAt u (arities u) stored) .empty (view s) u.code
        (.returned v (view t)) ∧
      (∀ a, a < start → (view t).Persistent (.heap a)) ∧
      ((∀ ⦃a o⦄, (view t).heap a = some o → a < (view t).next) →
        need.MarksFrom start [v] (view t)) := by
  obtain ⟨exec, old, widths⟩ := CellBuilder.replayUsing_sound step_sound ran
  exact ⟨exec, old, fun _ => CellBuilder.marksOfWidths all widths old⟩

/-- Match only the single-reference header and one-child layout created
by an allocation. In particular the tag and the unused field are checked. -/
def decode : HeapObject → Option (Model.CellKind × Value)
  | ⟨⟨.singleThreaded 1, tag, 0⟩, .thunk none (some x)⟩ =>
    if tag = SpecialTag.thunk.encode then some (.delayed, x) else none
  | ⟨⟨.singleThreaded 1, tag, 0⟩, .thunk (some x) none⟩ =>
    if tag = SpecialTag.thunk.encode then some (.forced, x) else none
  | ⟨⟨.singleThreaded 1, tag, 0⟩, .ref (some x)⟩ =>
    if tag = SpecialTag.ref.encode then some (.ref, x) else none
  | _ => none

/-- The decoded object has the exact header and fields of its constructor. -/
theorem decode_sound {o : HeapObject} {k : Model.CellKind} {x : Value}
    (h : decode o = some (k, x)) : k ≠ .finished ∧ o = k.object x := by
  unfold decode at h
  split at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    rename_i tag
    cases h
    rw [tag]
    exact ⟨by decide, rfl⟩

/-- A fresh once result may publish its single persistent child. Require
that the object is new since this initializer was entered. -/
def fresh (frontier : Nat) (v : Value) (s : σ) : Option σ := do
  let .heap a := v | none
  let o ← (view s).heap a
  let (_, x) ← decode o
  if frontier ≤ a ∧ a + 1 = (view s).next ∧ objectSlot x = true ∧
      persistent (view s) x = true then
    some (replaceAt s a (o.withReferences .uncounted))
  else none

/-- A checked extra step is separate from an ordinary mark and cannot be
used on an old cell, an unrelated tag, or an uninitialized object. -/
theorem fresh_sound {frontier : Nat} {v : Value} {s t : σ}
    (ok : fresh frontier v s = some t) :
    ∃ (a : Address) (k : Model.CellKind) (x : Value),
      v = .heap a ∧ frontier ≤ a ∧ k ≠ Model.CellKind.finished ∧ x.IsObject ∧
      (view s).heap a = some (k.object x) ∧ a + 1 = (view s).next ∧
      (view s).Persistent x ∧ view t = freeze (view s) a k x := by
  unfold fresh at ok
  cases v with
  | tagged | scalar => contradiction
  | heap a =>
    dsimp only at ok
    obtain ⟨o, found, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨k, x⟩, decoded, more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨kind, rfl⟩ := decode_sound decoded
    dsimp only at more
    split at more <;> try contradiction
    rename_i ok
    obtain ⟨new, last, object, fixed⟩ := ok
    cases more
    rw [view_replaceAt]
    refine ⟨a, k, x, rfl, new, kind, ?_, found, last, persistent_sound fixed, rfl⟩
    cases x <;> first | trivial | contradiction

end CertiLean.EndToEnd.CellPublication
