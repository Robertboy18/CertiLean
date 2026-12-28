/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Observed

/-! # Transporting a task through the actual cold-cell stores -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.FixedTask

variable {w : BlockAllocation} {a : SourceAddress} {v : SourceValue}
  {m out : Memory.State} {input : Clight.ProgramInput}

/-- Every step that writes during the publication walk clears only a
count. The task's header tag and both following words are unchanged. -/
theorem clear {b : Block}
    (task : TaskBlock w (.task (.finished v)) m (w.embedding a))
    (store : m.store .int32 b 0 (.int 0) = some out) :
    TaskBlock w (.task (.finished v)) out (w.embedding a) := by
  by_cases same : w.embedding a = b
  · subst b
    exact mark task store
  · exact blockLater (.refl _) (Memory.State.store_agreesAt_of_ne same store) task

/-- A finite walk can visit the other descendants in any permitted order. -/
theorem walk {xs ys : List Value}
    (task : TaskBlock w (.task (.finished v)) m (w.embedding a))
    (ran : MarkPersistentMemoryRun input xs m ys out) :
    TaskBlock w (.task (.finished v)) out (w.embedding a) := by
  induction ran with
  | refl => exact task
  | tail step _ ih =>
    apply ih
    cases step with
    | scalar | persistent => exact task
    | mark _ _ _ _ _ _ _ store | closure _ _ _ _ _ store _ | array _ _ _ _ _ store _
    | atom _ _ _ _ _ store | task _ _ _ _ _ store _ _ => exact clear task store

/-- A cold cell writes its slot, runs the actual marking walk, sets the
flag and unlocks the cell. Only the walk can touch this task block. -/
theorem published {need : RouteConfig} {codes : Name → Value} {strings : Prop}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {entry : BlockAllocation} {ghost : MpzGhost} {s : CertiLean.Runtime.State}
    (on : need.tasks = true) (held : At s a v)
    (publication : (inspect.method need).Published ids reserved
      (RouteTie need codes strings ghost entry) input (.heap a) w s m) :
    Physical (one a v) w s m := by
  obtain ⟨returned, middle, target, slot, cell, ⟨marked, checked⟩, tie, _, slotIn, cellIn,
    stored, counted, flagged, put, ran, flag, unlock⟩ := publication
  obtain ⟨o, found, live, data⟩ := before marked checked held
  have task : TaskBlock w (.task (.finished v)) middle (w.embedding a) := by
    rw [← data]
    exact tie.tied.tasks on _ _ found live
  have outside := tie.relation.avoidsReserved _ (tie.relation.heapAddressBelow found)
  have slotNe : w.embedding a ≠ slot := fun eq => outside (eq.symm ▸ slotIn)
  have cellNe : w.embedding a ≠ cell := fun eq => outside (eq.symm ▸ cellIn)
  have saved := blockLater (.refl _) (Memory.State.store_agreesAt_of_ne slotNe put) task
  have same := (Memory.State.store_agreesAt_of_ne cellNe flag).trans
    (Memory.State.store_agreesAt_of_ne cellNe unlock)
  have result := blockLater (.refl _) same (walk saved ran)
  intro p x selected
  unfold one at selected
  split at selected <;> try contradiction
  rename_i eq
  cases eq
  cases selected
  exact ⟨held, result⟩

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
