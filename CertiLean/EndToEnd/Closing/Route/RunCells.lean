/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.CellReplay

/-! # Source initialization from an empty heap

Check the order of the reads and publish each value before computing the next one.
The resulting table witnesses all runs, including the reads of earlier entries.
-/

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit InitializersRun)

/-- Replay the publication worklist, failing on a missing object or exhausted fuel. -/
def walk : Nat → List Value → State → Option State
  | _, [], s => some s
  | fuel + 1, .tagged _ :: rest, s => walk fuel rest s
  | fuel + 1, .heap a :: rest, s => do
    let o ← s.heap a
    if uncounted o.header.references then walk fuel rest s
    else
      let children ← o.payload.persistentChildren?
      walk fuel (children.reverse ++ rest) (s.replaceObject a (o.withReferences .uncounted))
  | _, _, _ => none

/-- Every successful walk publishes all reachable children in runtime order. -/
theorem walk_sound {fuel : Nat} {xs : List Value} {s t : State}
    (h : walk fuel xs s = some t) : MarkPersistentRun xs s [] t := by
  induction fuel generalizing xs s with
  | zero =>
    cases xs <;> simp only [walk, reduceCtorEq, Option.some.injEq] at h
    subst t
    exact .refl ..
  | succ fuel ih =>
    cases xs with
    | nil =>
      rw [walk] at h
      cases h
      exact .refl ..
    | cons v rest =>
      cases v with
      | scalar => contradiction
      | tagged => exact .tail (.tagged ..) (ih h)
      | heap a =>
        rw [walk] at h
        obtain ⟨o, lookup, step⟩ := Option.bind_eq_some_iff.mp h
        split at step
        · rename_i known
          exact .tail (.persistent lookup (uncounted_iff.mp known)) (ih step)
        · rename_i counted
          obtain ⟨children, pushed, more⟩ := Option.bind_eq_some_iff.mp step
          exact .tail (.mark lookup (mt uncounted_iff.mpr counted) pushed) (ih more)

/-- Scalars go straight into their slots. Objects require a completed walk. -/
def publish (fuel : Nat) (v : Value) (s : State) : Option State :=
  match v with
  | .scalar _ => some s
  | _ => walk fuel [v] s

/-- Publication produces the source mark required by the initializer claim. -/
theorem publish_sound {fuel : Nat} {v : Value} {s t : State}
    (h : publish fuel v s = some t) : MarkCell v s t := by
  cases v with
  | scalar => exact (Option.some.inj h).symm
  | tagged | heap => exact walk_sound h

/-- Execute a cell in a fresh frame with the values of its dependencies. -/
abbrev Evaluator := CellUnit → (Name → Option Value) → State → Option (State × Value)

/-- Replay evidence indexed by the final value table. -/
inductive Replayed (evaluate : Evaluator) (value : Name → Value) :
    List CellUnit → State → State → Prop
  | nil {s} : Replayed evaluate value [] s s
  | cons {u : CellUnit} {rest s last marked t}
      (ran : evaluate u (Closing.tablesStored u.pointers u.cells value) (Source.Model.enter s) =
        some (last, value u.cell.1))
      (mark : MarkCell (value u.cell.1) (Source.Model.leave s last) marked)
      (later : Replayed evaluate value rest marked t) : Replayed evaluate value (u :: rest) s t

/-- Replay from the current table. Every referenced name must have been published,
and later initializers cannot replace any value already in the table. -/
def runWith (evaluate : Evaluator) (fuel : Nat) (known : List Name) (value : Name → Value) (s : State) :
    List CellUnit → Option ((Name → Value) × State)
  | [] => some (value, s)
  | u :: rest => do
    if u.cell.1 ∈ known then none else
    if u.pointers.all (fun p => known.contains p.1) && u.cells.all (fun c => known.contains c.1) then
      let stored := Closing.tablesStored u.pointers u.cells value
      let (last, v) ← evaluate u stored (Source.Model.enter s)
      let marked ← publish fuel v (Source.Model.leave s last)
      runWith evaluate fuel (u.cell.1 :: known) (fun n => if n = u.cell.1 then v else value n) marked rest
    else none

/-- The final table agrees with each prefix when used to interpret that prefix's reads. -/
theorem runWith_sound {evaluate : Evaluator} {fuel : Nat} {known : List Name} {value final : Name → Value} {s t : State}
    {units : List CellUnit} (h : runWith evaluate fuel known value s units = some (final, t)) :
    (∀ n ∈ known, final n = value n) ∧ Replayed evaluate final units s t := by
  induction units generalizing known value s with
  | nil =>
    rw [runWith] at h
    cases h
    exact ⟨fun _ _ => rfl, .nil⟩
  | cons u rest ih =>
    rw [runWith] at h
    split at h <;> try contradiction
    rename_i fresh
    split at h <;> try contradiction
    rename_i ready
    obtain ⟨pointers, cells⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨⟨last, v⟩, executed, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨marked, published, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨agrees, runs⟩ := ih later
    have old : ∀ n ∈ known, final n = value n := by
      intro n mem
      exact (agrees n (List.mem_cons_of_mem _ mem)).trans
        (ite_eq_right (fun (eq : n = u.cell.1) => fresh (eq ▸ mem)))
    have current : final u.cell.1 = v :=
      (agrees _ List.mem_cons_self).trans (ite_eq_left rfl)
    have same : Closing.tablesStored u.pointers u.cells final =
        Closing.tablesStored u.pointers u.cells value :=
      Closing.tablesStored_congr
        (fun p mem => old _ (List.contains_iff_mem.mp (List.all_eq_true.mp pointers p mem)))
        (fun c mem => old _ (List.contains_iff_mem.mp (List.all_eq_true.mp cells c mem)))
    exact ⟨old, .cons (by rw [current, same]; exact executed)
      (by rw [current]; exact publish_sound published) runs⟩

/-- A helper may call itself once per element. Give it the traversal budget
too, while retaining enough depth for every acyclic chain of helpers. -/
def run (fuel : Nat) (known : List Name) (value : Name → Value) (s : State) :
    List CellUnit → Option ((Name → Value) × State) :=
  runWith (fun u stored state => body u stored (invoke u stored (max fuel u.calls.length)) state u.code)
    fuel known value s

/-- The final table agrees with each prefix when used to interpret that prefix's reads. -/
theorem run_sound {fuel : Nat} {known : List Name} {value final : Name → Value} {s t : State}
    {units : List CellUnit} (h : run fuel known value s units = some (final, t)) :
    (∀ n ∈ known, final n = value n) ∧ InitializersRun final units s t := by
  obtain ⟨kept, proof⟩ := runWith_sound h
  refine ⟨kept, ?_⟩
  clear h kept
  induction proof with
  | nil => exact .nil
  | cons ran mark _ ih => exact .cons (body_sound (invoke_sound _) ran) mark ih

/-- Check the whole sequence, starting with no cached values. -/
def check (fuel : Nat) (units : List CellUnit) : Bool :=
  (run fuel [] (fun _ => .erased) .empty units).isSome

end CertiLean.EndToEnd.CellReplay

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- With no ground statics the initial heap is empty, so the checked execution
provides the values and final state for this particular world. -/
theorem GroundValueInitialWorld.replay {program : CheckedProgram}
    {declarations : List (Decl .impure)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations [] strings memory address allocation objects)
    {fuel : Nat} {units : List CellUnit} (checked : CellReplay.check fuel units = true) :
    ∃ value final, InitializersRun value units
      (GroundStatics.initialSourceOf allocation.sourceNext objects) final := by
  have zero : allocation.sourceNext = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨_, mem, _⟩ := world.2.2.2.2.2.2 0 pos
    contradiction
  obtain ⟨⟨value, final⟩, h⟩ := Option.isSome_iff_exists.mp checked
  rw [zero]
  exact ⟨value, final, (CellReplay.run_sound h).2⟩

/-- Without ground statics the source frontier is zero. Replay then supplies the
witness for the same initial world and discharges the entire run hypothesis. -/
theorem FilledCellRuns.replay {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {strings : List (Name × String)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}
    (claim : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers own after)
    (empty : pointers = []) (fuel : Nat) (checked : CellReplay.check fuel units = true) :
    EvaluatedCellRuns base program projectionIds declarations strings members pointers units inits
      ownMembers ownPointers own after := by
  subst pointers
  obtain ⟨within, memory, address, allocation, objects, initialized, world, runs⟩ := claim
  refine ⟨within, memory, address, allocation, objects, initialized, world, ?_, runs⟩
  obtain ⟨value, final, runs⟩ := world.replay checked
  exact ⟨value, final, nofun, runs⟩

end CertiLean.EndToEnd
