/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellPublication.Replay

/-! # Initialization through a freshly allocated result

The table builder checks that each read is preceded by publication.
The extra work is on the result of a once cell. It is kept separate from
the initializer body, whose actual source execution is recovered below.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellPublication

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime CellReplay CellReplay.Stored
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit InitializerOrder)

variable {σ : Type} [Stored σ]

/-- Try the additional root step on a once cell. The ordinary table
builder subsequently pops an already persistent result. -/
def prepare (direct : List Name) (evaluate : Evaluator σ) : Evaluator σ := fun u stored s => do
  let (last, v) ← evaluate u stored s
  if direct.contains u.cell.1 then return (last, v)
  match fresh (view s).next v last with
  | some marked => return (marked, v)
  | none => return (last, v)

/-- Direct globals use exactly their original executions and marks. -/
theorem prepare_direct {direct : List Name} {evaluate : Evaluator σ}
    {u : CellUnit} {stored : Name → Option Value} {s t : σ} {v : Value}
    (listed : u.cell.1 ∈ direct) (ok : prepare direct evaluate u stored s = some (t, v)) :
    evaluate u stored s = some (t, v) := by
  unfold prepare at ok
  obtain ⟨⟨last, x⟩, ran, result⟩ := Option.bind_eq_some_iff.mp ok
  simp only [List.contains_iff_mem.mpr listed, ↓reduceIte, Option.pure_def,
    Option.some.injEq] at result
  exact ran.trans (congrArg some result)

/-- The ordinary worklist cannot modify a cell that is already persistent. -/
theorem already {a : Address} {s t : State} (fixed : s.Persistent (.heap a))
    (mark : MarkCell (.heap a) s t) : s = t := by
  obtain ⟨_, found, zero⟩ := fixed a rfl
  change MarkPersistentRun [.heap a] s [] t at mark
  cases mark with
  | tail step rest =>
    cases step with
    | persistent =>
      cases rest with
      | refl => rfl
      | tail next => cases next
    | mark read live =>
      cases found.symm.trans read
      exact absurd zero live

/-- Keep the allocation frontier explicit. If the ordinary source rule
does not apply, the root must be new since this call began. -/
def Origin (frontier : Nat) (v : Value) (s t : State) : Prop :=
  MarkCell v s t ∨ ∃ a, v = .heap a ∧ frontier ≤ a

/-- After returning to the caller, keep the same allocated object,
its child and the store into the new count word. -/
theorem finish {frontier : Nat} {v : Value} {s t : σ} {parent final : State}
    (ok : fresh frontier v s = some t) (mark : MarkCell v (Source.Model.leave parent (view t)) final) :
    Mark v (Source.Model.leave parent (view s)) final ∧
      Origin frontier v (Source.Model.leave parent (view s)) final := by
  obtain ⟨a, k, x, rfl, new, kind, object, found, last, fixed, frozen⟩ := fresh_sound ok
  rw [frozen] at mark
  have live : (Source.Model.leave parent (freeze (view s) a k x)).Persistent (.heap a) := by
    intro b same
    cases same
    exact ⟨_, Heap.insert_self .., rfl⟩
  rw [← already live mark]
  refine ⟨.fresh kind object found last fixed ?_, .inr ⟨a, rfl, new⟩⟩
  exact visit object (freeze_preserves _ _ _ fixed)

/-- Recover the source state immediately after the actual initializer,
then its publication action in the caller's frame. -/
theorem separate {direct : List Name} {evaluate : Evaluator σ}
    {u : CellUnit} {stored : Name → Option Value} {s t : σ} {v : Value} {parent final : State}
    (ok : prepare direct evaluate u stored s = some (t, v))
    (mark : MarkCell v (Source.Model.leave parent (view t)) final) :
    ∃ last, evaluate u stored s = some (last, v) ∧
      Mark v (Source.Model.leave parent (view last)) final ∧
      Origin (view s).next v (Source.Model.leave parent (view last)) final := by
  unfold prepare at ok
  obtain ⟨⟨last, x⟩, ran, result⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at result
  split at result
  · cases result
    exact ⟨_, ran, .ordinary mark, .inl mark⟩
  split at result
  · rename_i ok
    cases result
    exact ⟨_, ran, finish ok mark⟩
  · cases result
    exact ⟨_, ran, .ordinary mark, .inl mark⟩

/-- A source initializer runs from the incoming heap with its own
recorded arities, declarations and already published values. -/
def Body (arities : CellUnit → GlobalInfo) (value : Name → Value) (u : CellUnit)
    (s t : State) : Prop :=
  Exec (machineAt u (arities u) (Closing.tablesStored u.pointers u.cells value))
    .empty (Source.Model.enter s) u.code (.returned (value u.cell.1) t)

/-- Keep the source executions and publication steps in declaration order.
The only extra mark rule is for once cells. -/
def SourceRuns (arities : CellUnit → GlobalInfo) (value : Name → Value) :
    InitializerOrder → State → State → Prop
  | .done, s, t => s = t
  | .assign u r, s, t =>
    ∃ last marked, Body arities value u s last ∧
      MarkCell (value u.cell.1) (Source.Model.leave s last) marked ∧
      SourceRuns arities value r marked t
  | .fill u r, s, t =>
    ∃ last marked, Body arities value u s last ∧
      Mark (value u.cell.1) (Source.Model.leave s last) marked ∧
      Origin s.next (value u.cell.1) (Source.Model.leave s last) marked ∧
      SourceRuns arities value r marked t

end CertiLean.EndToEnd.CellPublication
