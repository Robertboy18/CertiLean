/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Access
public import CertiLean.EndToEnd.Closing.Route.IORequest
import all Lean.Compiler.LCNF.Basic

/-! # Reference calls in the counted module

The active thread's step on a reference requires a count. The closed
module cannot obtain another step by looking in another runtime table,
by shadowing the operation with a warm read or by scheduling a change
of reference count on an uncounted cell.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime CertiLean.Source.Model

/-- Ordinary closed calls after restoring a table of static and once-cell values. -/
abbrev scheduled (gives : ForeignAnswers) (small : Bool) (stored : Name → Option Value)
    (g : GlobalInfo) (calls : List (Decl .impure))
    (app : Value → List Value → State → State → Value → Prop) : Primitives :=
  (((routePrims (.tables gives) small).withWarmCells stored).withApplyClosure app).closeCallsAt g calls

variable {gives : ForeignAnswers} {small : Bool} {stored : Name → Option Value}
  {app : Value → List Value → State → State → Value → Prop}
  {g : GlobalInfo} {calls : List (Decl .impure)} {s t : State} {r : Value}

/-- An operation with arguments at an undeclared reference name can only
use its scheduled row. Even a shadowing warm read cannot supply its result. -/
theorem reference_step {op : RefOp} {vs : List Value}
    (outside : ∀ d ∈ calls, d.name ≠ op.name)
    (nonempty : vs ≠ [])
    (called : (scheduled gives small stored g calls app).call op.name vs s t r) :
    CallFamily.Step gives (.fixed .refs) op vs s t r := by
  let p := (routePrims (.tables gives) small).withWarmCells stored
  have ext : p.call op.name vs s t r :=
    Source.prim_of_closedCall_outside (rt := model ((p.withApplyClosure app).withPartialApply g))
      (prim := p.call) (enter := enter) (leave := leave) outside called
  unfold p at ext
  cases found : stored op.name with
  | some value =>
    rw [Primitives.withWarmCells_call_stored found] at ext
    cases ext
    exact (nonempty rfl).elim
  | none =>
    rw [Primitives.withWarmCells_call_other found] at ext
    exact FamilyOp.step_of_withTables (p := primsAt small) ⟨.fixed .refs, op⟩ rfl
      (fun _ _ _ _ h => ((CallFamily.fixed .refs).name_outside op).1 (Prim.mem_primNames h)) ext

/-- A read of a persistent value cannot serve as the receiver of a
scheduled getter. This excludes non-pointers as well as uncounted pointers. -/
theorem no_get_call {σ α v w : Value}
    (outside : ∀ d ∈ calls, d.name ≠ RefOp.get.name)
    (bounded : s.HeapBelowNext) (persistent : s.Persistent v) :
    ¬ (scheduled gives small stored g calls app).call RefOp.get.name [σ, α, v, w] s t r := by
  intro called
  have step := reference_step (app := app) (op := .get) outside (by simp) called
  obtain ⟨x, _, run, args, _⟩ := step.beside
  have own : RefOp.Step .get x.arguments x.entered x.left x.result := run.step
  rw [args] at own
  obtain ⟨_, _, _, _, _, _, eq, _⟩ := own
  cases eq
  exact no_get_beside bounded persistent step

/-- In particular, scheduling work before the exchange cannot supply
a count for a persistent receiver. -/
theorem no_swap_call {σ α v y w : Value}
    (outside : ∀ d ∈ calls, d.name ≠ RefOp.swap.name)
    (bounded : s.HeapBelowNext) (persistent : s.Persistent v) :
    ¬ (scheduled gives small stored g calls app).call RefOp.swap.name [σ, α, v, y, w] s t r := by
  intro called
  have step := reference_step (app := app) (op := .swap) outside (by simp) called
  obtain ⟨x, _, run, args, _⟩ := step.beside
  have own : RefOp.Step .swap x.arguments x.entered x.left x.result := run.step
  rw [args] at own
  obtain ⟨_, _, _, _, _, _, eq, _⟩ := own
  cases eq
  exact no_swap_beside bounded persistent step

end CertiLean.EndToEnd.LiveRoot
