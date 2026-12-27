/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushWorld

/-! # Marking the result of a copying push -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Replace the fresh array’s count by zero while keeping its elements. -/
def marked (s : CertiLean.Runtime.State) (cap : Nat) (vs : List SourceValue) (v : SourceValue) :=
  (pushed s cap vs v).replaceObject s.next ((result cap vs v).withReferences .uncounted)

variable {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {a : SourceAddress} {cap : Nat} {vs : List SourceValue} {v : SourceValue} {x : Value}

/-- Allocating and marking the fresh array keeps every earlier object. -/
theorem markedLookup (below : s.HeapBelowNext) {b : SourceAddress} {o}
    (lookup : s.heap b = some o) : (marked s cap vs v).heap b = some o := by
  have ne := Nat.ne_of_lt (below _ _ lookup)
  simp only [marked, CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert_other _ _ _ _ ne,
    pushed, CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ ne, lookup]

/-- A persistent value of the earlier heap remains persistent after marking. -/
theorem markedPersistent (below : s.HeapBelowNext) {y : SourceValue} (old : s.Persistent y) :
    (marked s cap vs v).Persistent y := by
  intro b eq
  obtain ⟨o, lookup, zero⟩ := old b eq
  exact ⟨o, markedLookup below lookup, zero⟩

/-- The old elements and the appended value all remain persistent after marking. -/
theorem markedChildren (below : s.HeapBelowNext)
    (children : ∀ y ∈ vs, s.Persistent y) (live : s.Persistent v) :
    ∀ y ∈ vs ++ [v], (marked s cap vs v).Persistent y := by
  intro y member
  apply markedPersistent below
  rcases List.mem_append.mp member with h | h
  · exact children y h
  · obtain rfl := List.mem_singleton.mp h
    exact live

/-- A sequence of persistent values leaves the marking state unchanged. -/
private theorem skip (values : List SourceValue) (objects : CertiLean.Runtime.allObjectValues values)
    (persistent : ∀ y ∈ values, s.Persistent y) :
    CertiLean.Runtime.MarkPersistentRun values s [] s := by
  induction values with
  | nil => exact .refl _ _
  | cons y ys ih =>
    have rest := ih (fun z h => objects z (List.mem_cons_of_mem _ h))
      (fun z h => persistent z (List.mem_cons_of_mem _ h))
    cases y with
    | heap a =>
      obtain ⟨o, lookup, zero⟩ := persistent _ List.mem_cons_self a rfl
      exact .tail (.persistent lookup zero) rest
    | tagged => exact .tail (.tagged _ _ _) rest
    | scalar => exact (objects _ List.mem_cons_self).elim

/-- The source walk visits the new array and skips each already persistent child. -/
theorem Image.mark (image : Image w s m a cap vs)
    (well : s.WellFormed CertiLean.RuntimeLimits.lean64)
    (object : CertiLean.Runtime.Value.IsObject v) (live : s.Persistent v) :
    CertiLean.Runtime.MarkPersistent (.heap s.next) (pushed s cap vs v) (marked s cap vs v) := by
  refine .tail (.mark (object := result cap vs v) (children := vs ++ [v])
    (CertiLean.Runtime.State.allocate_lookup _ _) (by intro h; cases h) rfl) ?_
  rw [List.append_nil]
  apply skip
  · intro y mem
    rcases List.mem_append.mp (List.mem_reverse.mp mem) with old | last
    · obtain ⟨_, _, _, _, _, objects⟩ := well.validObjects _ _ image.source
      exact objects y old
    · obtain rfl := List.mem_singleton.mp last
      exact object
  · exact fun y h => markedChildren well.heapBelowNext image.children live y (List.mem_reverse.mp h)

/-- Clearing the sole fresh count makes the entire heap persistent again. -/
theorem markedAll (all : ∀ a o, s.heap a = some o → o.header.references = .uncounted) :
    ∀ a o, (marked s cap vs v).heap a = some o → o.header.references = .uncounted := by
  intro b o lookup
  by_cases eq : b = s.next
  · subst b
    simp only [marked, CertiLean.Runtime.State.replaceObject,
      CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
    subst o
    rfl
  · simp only [marked, CertiLean.Runtime.State.replaceObject,
      CertiLean.Runtime.Heap.insert_other _ _ _ _ eq, pushed,
      CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ eq] at lookup
    exact all _ _ lookup

/-- The sole new counted block lies beyond every previously valid global. -/
theorem offGlobals {program : Clight.ProgramInput} {next : BlockAllocation}
    (all : ∀ a o, s.heap a = some o → o.header.references = .uncounted)
    (valid : ∀ id b, (Global.ofProgram program).findSymbol id = some b → m.validBlock b)
    (fresh : next.embedding s.next = m.nextBlock) :
    OffGlobals program next (pushed s cap vs v) := by
  intro b o lookup nz id
  by_cases eq : b = s.next
  · rw [eq, fresh]
    exact fun found => Nat.lt_irrefl _ (valid _ _ found)
  · rw [pushed, CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ eq] at lookup
    exact (nz (all _ _ lookup)).elim

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
