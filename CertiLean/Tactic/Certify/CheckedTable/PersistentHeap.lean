/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.BlockFacts
public import CertiLean.Tactic.Certify.Route.Others

/-!
# Persistent objects across changes by other threads

The logical statement is independent of the memory model and the chosen
schedule. In particular neither creating nor sharing a fresh cell makes it
persistent.
-/
@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer Change CellKind)
namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks
open Contract

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w next : BlockAllocation}
  {s t : CertiLean.Runtime.State} {m out : Memory.State} {names : SourceAddress → Block}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ghost : MpzGhost}
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {b : Block} {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {c : Change}

/-- None of these operations creates an uncounted object. Any persistent
object after the operation is the same object that was present before. -/
def OldPersistent (s t : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃a o⦄, t.heap a = some o → o.header.references = .uncounted → s.heap a = some o

/-- Local variables and an unchanged heap do not affect persistence. -/
theorem OldPersistent.same (s : CertiLean.Runtime.State) : OldPersistent s s :=
  fun _ _ h _ => h

/-- The property covers any finite sequence of such operations. -/
theorem OldPersistent.trans {u : CertiLean.Runtime.State}
    (first : OldPersistent s t) (second : OldPersistent t u) : OldPersistent s u :=
  fun _ _ h fixed => first (second h fixed) fixed

/-- Replacing one object with a counted object preserves all subsequent
persistent lookups, even when the payload changes. -/
theorem OldPersistent.insert (s : CertiLean.Runtime.State) (a : SourceAddress)
    (counted : o.header.references ≠ .uncounted) : OldPersistent s (s.replaceObject a o) := by
  intro b obj found fixed
  by_cases eq : b = a
  · subst b
    cases Option.some.inj ((CertiLean.Runtime.Heap.insert_self s.heap a o).symm.trans found)
    exact absurd fixed counted
  · exact (CertiLean.Runtime.Heap.insert_other _ _ _ _ eq).symm.trans found

/-- Allocation of a counted object cannot give a new persistent object. -/
theorem OldPersistent.alloc (s : CertiLean.Runtime.State)
    (counted : o.header.references ≠ .uncounted) : OldPersistent s (s.allocate o).1 :=
  OldPersistent.insert s s.next counted

/-- Sharing takes single-threaded counts to shared or frozen counts. -/
theorem OldPersistent.share {values : List SourceValue} (run : CertiLean.Runtime.ShareRun s values t) :
    OldPersistent s t := by
  intro a obj found fixed
  rcases run.keeps.2.2 a with eq | ⟨old, n, _, single, marked⟩
  · exact eq.symm.trans found
  · cases Option.some.inj (marked.symm.trans found)
    exact nomatch single.symm.trans (CertiLean.Runtime.RefCount.of_share_uncounted fixed)

mutual

/-- A foreign result only allocates objects with a positive or negative count. -/
theorem OldPersistent.answer (s : CertiLean.Runtime.State) (args : List SourceValue) (x : Answer) :
    OldPersistent s (x.run args s).1 := by
  cases x with
  | argument | scalar | tagged => exact .same _
  | integer | natural =>
    rw [Answer.run]
    split
    · exact .same _
    · exact .alloc _ nofun
  | text | bytes | task => rw [Answer.run]; exact .alloc _ nofun
  | external _ shared => cases shared <;> rw [Answer.run] <;> exact .alloc _ nofun
  | promise shared =>
    rw [Answer.run]
    refine (OldPersistent.alloc _ (o := Answer.taskObject false .promised) nofun).trans ?_
    cases shared <;> exact .alloc _ nofun
  | node _ parts _ | array _ parts =>
    rw [Answer.run]
    exact (OldPersistent.answers s args parts).trans (.alloc _ nofun)

/-- Sibling trees are built in field order. -/
theorem OldPersistent.answers (s : CertiLean.Runtime.State) (args : List SourceValue) (xs : List Answer) :
    OldPersistent s (Answer.runs args xs s).1 := by
  cases xs with
  | nil => exact .same _
  | cons head tail =>
    rw [Answer.runs]
    exact (OldPersistent.answer s args head).trans (OldPersistent.answers _ args tail)

end

/-- Other threads can change only objects with an atomic count, or add
fresh objects and share them. This holds for all seven kinds of change. -/
theorem OldPersistent.change (step : c.Step s t) : OldPersistent s t := by
  cases step with
  | count => exact .insert _ _ (CertiLean.Runtime.RefCount.ofShared_atomic _).ne_uncounted
  | @free s a o n =>
    intro b obj found fixed
    by_cases eq : b = a
    · subst b
      cases (CertiLean.Runtime.Heap.erase_self s.heap a).symm.trans found
    · exact (CertiLean.Runtime.Heap.erase_other _ _ _ eq).symm.trans found
  | make _ _ shares => exact (OldPersistent.answer _ _ _).trans (.share shares)
  | @cell s t k v _ shares =>
    exact (OldPersistent.alloc s (o := k.object v) nofun).trans (.share shares)
  | finish _ shared | write _ shared | force _ shared =>
    exact .insert _ _ fun fixed => nomatch shared.symm.trans fixed

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks
