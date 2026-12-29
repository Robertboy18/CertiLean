/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellLookup
public import CertiLean.EndToEnd.Closing.Route.CellReplay

/-! # Source initialization from an empty heap

Check the order of the reads and publish each value before computing the next one.
The resulting table witnesses all runs, including the reads of earlier entries.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit InitializersRun)
open CertiLean.EmitC (NameTable)
open Stored

variable {σ : Type} [Stored σ]

/-- Replay the publication worklist, failing on a missing object or exhausted fuel. -/
def walk : Nat → List Value → σ → Option σ
  | _, [], s => some s
  | fuel + 1, .tagged _ :: rest, s => walk fuel rest s
  | fuel + 1, .heap a :: rest, s => do
    let o ← (view s).heap a
    if uncounted o.header.references then walk fuel rest s
    else
      let children ← o.payload.persistentChildren?
      force (replaceAt s a (o.withReferences .uncounted)) (walk fuel (children.reverse ++ rest))
  | _, _, _ => none

/-- Every successful walk publishes all reachable children in runtime order. -/
theorem walk_sound {fuel : Nat} {xs : List Value} {s t : σ}
    (h : walk fuel xs s = some t) : MarkPersistentRun xs (view s) [] (view t) := by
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
          rw [force_eq] at more
          have later := ih more
          rw [view_replaceAt] at later
          exact .tail (.mark lookup (mt uncounted_iff.mpr counted) pushed) later

/-- Scalars go straight into their slots. Objects require a completed walk. -/
def publish (fuel : Nat) (v : Value) (s : σ) : Option σ :=
  match v with
  | .scalar _ => some s
  | _ => walk fuel [v] s

/-- Publication produces the source mark required by the initializer claim. -/
theorem publish_sound {fuel : Nat} {v : Value} {s t : σ}
    (h : publish fuel v s = some t) : MarkCell v (view s) (view t) := by
  cases v with
  | scalar => exact congrArg view (Option.some.inj h).symm
  | tagged | heap => exact walk_sound h

/-- Execute a cell in a fresh frame with the values of its dependencies. -/
abbrev Evaluator (σ : Type := State) := CellUnit → (Name → Option Value) → σ → Option (σ × Value)

/-- Replay evidence indexed by the final value table. -/
inductive Replayed (evaluate : Evaluator σ) (value : Name → Value) : List CellUnit → σ → σ → Prop
  | nil {s} : Replayed evaluate value [] s s
  | cons {u : CellUnit} {rest s last marked t}
      (ran : evaluate u (Closing.tablesStored u.pointers u.cells value) (enter s) =
        some (last, value u.cell.1))
      (mark : MarkCell (value u.cell.1) (view (leave s last)) (view marked))
      (later : Replayed evaluate value rest marked t) : Replayed evaluate value (u :: rest) s t

/-- Replay from the values in `table`; a name without an entry there has the value `value`. Every
referenced name must have been published, and later initializers cannot replace any value already in
the table. The table is one index for the whole sequence, which each initializer extends by its own
value. -/
def runFrom (evaluate : Evaluator σ) (fuel : Nat) (value : Name → Value) :
    List CellUnit → NameTable Value → σ → Option ((Name → Value) × σ)
  | [], table, s => some (fun n => (table.find n).getD (value n), s)
  | u :: rest, table, s => do
    let has := fun n => (table.find n).isSome
    if has u.cell.1 then none else
    if u.pointers.all (fun p => has p.1) && u.cells.all (fun c => has c.1) then
      let stored := readTable u fun n => (table.find n).getD (value n)
      let (last, v) ← evaluate u stored (enter s)
      let marked ← publish fuel v (leave s last)
      force marked fun marked => runFrom evaluate fuel value rest (table.add u.cell.1 v) marked
    else none

/-- The final table keeps every value of the first one and agrees with each prefix when used to
interpret that prefix's reads. -/
theorem runFrom_sound {evaluate : Evaluator σ} {fuel : Nat} {value final : Name → Value} {s t : σ}
    {units : List CellUnit} {table : NameTable Value}
    (h : runFrom evaluate fuel value units table s = some (final, t)) :
    (∀ n v, table.find n = some v → final n = v) ∧ Replayed evaluate final units s t := by
  induction units generalizing table s with
  | nil =>
    rw [runFrom] at h
    cases h
    exact ⟨fun n _ found => congrArg (Option.getD · (value n)) found, .nil⟩
  | cons u rest ih =>
    rw [runFrom] at h
    simp only [readTable_eq] at h
    split at h <;> try contradiction
    rename_i absent
    split at h <;> try contradiction
    rename_i ready
    obtain ⟨pointers, cells⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨⟨last, v⟩, executed, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨marked, published, later⟩ := Option.bind_eq_some_iff.mp more
    rw [force_eq] at later
    obtain ⟨agrees, runs⟩ := ih later
    have old : ∀ n v, table.find n = some v → final n = v := by
      intro n v found
      refine agrees n v ((NameTable.find_add ..).trans ((ite_eq_right fun eq => absent ?_).trans found))
      rw [← eq, found]
      rfl
    have current : final u.cell.1 = v :=
      agrees _ _ ((NameTable.find_add ..).trans (ite_eq_left rfl))
    have read : ∀ n, (table.find n).isSome = true → final n = (table.find n).getD (value n) := by
      intro n found
      obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp found
      rw [old n v eq, eq]
      rfl
    have same : Closing.tablesStored u.pointers u.cells final =
        Closing.tablesStored u.pointers u.cells fun n => (table.find n).getD (value n) :=
      Closing.tablesStored_congr
        (fun p mem => read _ (List.all_eq_true.mp pointers p mem))
        (fun c mem => read _ (List.all_eq_true.mp cells c mem))
    exact ⟨old, .cons (by rw [current, same]; exact executed)
      (by rw [current]; exact publish_sound published) runs⟩

/-- Replay from the values `value` of the names `known` (`runFrom`), in an index deep enough for these
and for the names of all units. -/
def runWith (evaluate : Evaluator σ) (fuel : Nat) (known : List Name) (value : Name → Value) (s : σ)
    (units : List CellUnit) : Option ((Name → Value) × σ) :=
  runFrom evaluate fuel value units
    (.ofList (NameTable.depthFor (known.length + units.length)) (known.map fun n => (n, value n))) s

/-- The final table agrees with each prefix when used to interpret that prefix's reads. -/
theorem runWith_sound {evaluate : Evaluator σ} {fuel : Nat} {known : List Name} {value final : Name → Value} {s t : σ}
    {units : List CellUnit} (h : runWith evaluate fuel known value s units = some (final, t)) :
    (∀ n ∈ known, final n = value n) ∧ Replayed evaluate final units s t := by
  obtain ⟨kept, runs⟩ := runFrom_sound h
  refine ⟨fun n member => kept n (value n) ((NameTable.find_ofList ..).trans ?_), runs⟩
  clear h kept runs
  induction known with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.map_cons, List.lookup_cons]
    cases same : n == first with
    | true => rw [eq_of_beq same]
    | false =>
      exact ih ((List.mem_cons.mp member).resolve_left fun eq => by simp [eq] at same)

/-- A helper may call itself once per element. Give it the traversal budget
too, while retaining enough depth for every acyclic chain of helpers. -/
def run (fuel : Nat) (known : List Name) (value : Name → Value) (s : σ) :
    List CellUnit → Option ((Name → Value) × σ) :=
  runWith (fun u stored state => body u stored (invoke u stored (max fuel u.calls.length)) state u.code)
    fuel known value s

/-- The final table agrees with each prefix when used to interpret that prefix's reads. -/
theorem run_sound {fuel : Nat} {known : List Name} {value final : Name → Value} {s t : σ}
    {units : List CellUnit} (h : run fuel known value s units = some (final, t)) :
    (∀ n ∈ known, final n = value n) ∧ InitializersRun final units (view s) (view t) := by
  obtain ⟨kept, proof⟩ := runWith_sound h
  refine ⟨kept, ?_⟩
  clear h kept
  induction proof with
  | nil => exact .nil
  | cons ran mark _ ih =>
    have executed := body_sound (invoke_sound _) ran
    rw [view_enter] at executed
    rw [view_leave] at mark
    exact .cons executed mark ih

/-- Check the whole sequence, starting with no cached values. The heap of the replay is a search tree. -/
noncomputable def check (fuel : Nat) (units : List CellUnit) : Bool :=
  (run fuel [] (fun _ => .erased) (Cached.ofState .empty) units).isSome

end CertiLean.EndToEnd.CellReplay

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Every source address below the frontier must be named by a static
pointer. Without such pointers the initial source heap is empty. -/
theorem GroundValueInitialWorld.sourceNext_eq_zero {program : CheckedProgram}
    {declarations : List (Decl .impure)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations [] strings memory address allocation objects) :
    allocation.sourceNext = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨_, mem, _⟩ := world.2.2.2.2.2.2 0 pos
  contradiction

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
  obtain ⟨⟨value, final⟩, h⟩ := Option.isSome_iff_exists.mp checked
  rw [world.sourceNext_eq_zero]
  exact ⟨value, _, (CellReplay.run_sound h).2⟩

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
  obtain ⟨within, claim⟩ := claim
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, address, allocation, objects, same, initialized, world, runs⟩ := claim digits
  refine ⟨memory, address, allocation, objects, same, initialized, world, ?_, runs⟩
  obtain ⟨value, final, runs⟩ := world.replay checked
  exact ⟨value, final, nofun, runs⟩

end CertiLean.EndToEnd
