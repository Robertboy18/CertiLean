/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.RenameLaws

/-!
# A renamed pair of states

`renameLeft` binds `x` to `.heap 0`, where `selfCell` has the one field `.heap 0`. `renameRight`
is the same state moved up by one address: `x` reads `.heap 1`, and address 1 holds `selfCell`
renamed. `renamed_pair` is `State.RenamedOn` for the renaming `(· + 1)`, the kept address 0 and
the live local `x`, the premise of `Renames` and `Renames₁`; `Source.Model.prims_letRenaming`
gives the laws of every let primitive of the modeled externs for such a pair, and `Exec.rename`
turns the run `return_left` of `return x` from `renameLeft` into a run from `renameRight`.

`movedLeft` binds `r` to the last allocation, at address 1, and `x` to the cell at address 0;
`moved_pair` is `State.RenamedOn.reuseMoved` for the move of address 1 to address 0 with the live
local `r`, and `Exec.rename` turns the run of `return r` into a run from the moved state, where
`r` reads `.heap 0` and address 0 holds the moved object. `movedBefore` is `movedLeft` before the
allocation; `moved_rel` is `RelOutside.reuse_moved` for the store of the tag 1 into the cell, with
`r` dead. `moved_holds` is `Holds` at `movedLeft` with `r` owning the allocation and the token of
the reuse cell 0 in the frame, and `moved_holds_moved` is `Holds.reuse_moved` on it: in the moved
state `r` owns the cell, with no frame and no reuse cells. `moved_values` is `Values` there (the
record of `r` claims nothing about its value), and `moved_tracks_moved` is `Tracks.reuse_moved` on
both, with `Allocation.objectFields_reuseRename` for `moved_allocation` and `Values.not_cell`.
`moved_origin_not_cell` is `Values.not_cell` for `movedOrigin`, where the origin `x` of the reuse
reads the cell 0 and its record claims nothing. `moved_origin_cell_reader` is `Tracks.cell_reader`
for `movedOrigin` with the token of the cell 0 in the frame: `x`, which reads the cell, holds no
token. The last example is `Tracks.not_cell` there, with no kept variable. These are examples;
the laws are stated for every pair of renamed states.
-/

namespace CertiLeanTest.Ownership.RenameLaws

open Lean
open CertiLean CertiLean.Runtime

/-- The local `x`. -/
def renameX : FVarId := ⟨`x⟩

/-- A constructor object with count 1 whose one object field is `.heap 0`. -/
def selfCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 0] [] []

/-- `x` reads `.heap 0` and `selfCell` is at address 0. -/
def renameLeft : State where
  locals := fun y => if y.name = renameX.name then some (.heap 0) else none
  heap := fun address => if address = 0 then some selfCell else none
  next := 1

/-- `renameLeft` moved up by one address. -/
def renameRight : State where
  locals := fun y => if y.name = renameX.name then some (.heap 1) else none
  heap := fun address => if address = 1 then some (selfCell.rename (· + 1)) else none
  next := 2

/-- `renameRight` is `renameLeft` renamed by `(· + 1)` on the address 0 and the local `x`. -/
theorem renamed_pair :
    State.RenamedOn (· + 1) (· = 0) (· = renameX) renameLeft renameRight where
  read_eq y hy := by
    subst hy
    simp [State.read, renameLeft, renameRight, Value.rename]
  read_support y value hy hread := by
    subst hy
    simp [State.read, renameLeft] at hread
    subst hread
    exact Value.supportIn_heap rfl
  heap_eq address ha := by
    subst ha
    rfl
  heap_support address object ha hlookup := by
    subst ha
    simp [renameLeft] at hlookup
    subst hlookup
    intro rename₁ rename₂ hr
    simp [selfCell, HeapObject.rename, Payload.rename, Value.rename, hr 0 rfl]
  injective a b ha hb _ := ha.trans hb.symm
  kept_below address ha := by
    subst ha
    decide
  image_below address ha := by
    subst ha
    decide
  next_eq k := by
    show (1 + k + 1 : Nat) = 2 + k
    omega

/-- The let primitives of the modeled externs rename (no premise). -/
example : CertiLean.Source.Model.prims.LetRenaming :=
  CertiLean.Source.Model.prims_letRenaming

/-- With the concrete partial application and reference effects, for every readiness table. -/
example (globals : GlobalInfo) :
    ((Source.Model.prims.withPartialApply globals).withConcreteReferenceEffects).LetRenaming :=
  (Source.Model.prims_letRenaming.withPartialApply globals).withConcreteReferenceEffects

/-- Binding a new local to `.tagged 3` keeps the pair renamed. -/
example : State.RenamedOn (· + 1) (· = 0) (· = renameX)
    (renameLeft.write ⟨`z⟩ (.tagged 3)) (renameRight.write ⟨`z⟩ (.tagged 3)) :=
  renamed_pair.write ⟨`z⟩ (Value.SupportIn.tagged _ 3)

/-- `x` returns `.heap 0` from `renameLeft` in the logical model of the modeled externs. -/
theorem return_left :
    Exec (Source.Ownership.logicalModel Source.Model.prims) .empty renameLeft (.return renameX)
      (.returned (.heap 0) renameLeft) :=
  .return (by simp [Source.Ownership.logicalModel, Source.ghostRC, model, State.read, renameLeft])

/-- The two results of `return x` are renamed (`ExecResult.RenamedOn` is satisfiable). -/
example : ExecResult.RenamedOn (primitives := Source.Model.prims) (· + 1) (· = renameX)
    (.returned (.heap 0) renameLeft) (.returned (.heap 1) renameRight) :=
  .returned renamed_pair (Value.supportIn_heap rfl)

/-- `Exec.rename` at `return x`: the run from `renameLeft` gives a run from `renameRight`. -/
example : ∃ result', Exec (Source.Ownership.logicalModel Source.Model.prims) .empty renameRight
      (.return renameX) result' ∧
    ExecResult.RenamedOn (· + 1) (· = renameX) (.returned (.heap 0) renameLeft) result' :=
  Exec.rename Source.Model.prims_letRenaming (live := (· = renameX)) (jumps := fun _ => False)
    return_left
    (fun _ _ h _ => h.elim) (.return rfl) renamed_pair

/-- The local `r`. -/
def movedR : FVarId := ⟨`r⟩

/-- The local `x`. -/
def movedX : FVarId := ⟨`x⟩

/-- The object of the cell at address 0. -/
def movedOld : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- The object of the last allocation, at address 1. -/
def movedNew : HeapObject where
  header := { references := .singleThreaded 1, tag := 1, other := 0 }
  payload := .constructor [] [] []

/-- `r` reads the last allocation `.heap 1` and `x` the cell `.heap 0`. -/
def movedLeft : State where
  locals := fun y => if y.name = movedR.name then some (.heap 1)
    else if y.name = movedX.name then some (.heap 0) else none
  heap := fun address => if address = 0 then some movedOld else if address = 1 then some movedNew
    else none
  next := 2

/-- Moving address 1 to address 0 renames `movedLeft` on the kept address 1 and the live local
`r` (`x` is not live). -/
theorem moved_pair : State.RenamedOn (reuseRename 0 1) (· = 1) (· = movedR) movedLeft
    (movedLeft.reuseMoved 0 1) :=
  State.RenamedOn.reuseMoved (by decide) rfl (by decide)
    (fun y value hy hvalue => by
      subst hy
      simp [movedLeft, movedR, State.read] at hvalue
      subst hvalue
      exact Value.supportIn_heap rfl)
    (fun address object ha hlookup => by
      subst ha
      simp [movedLeft] at hlookup
      subst hlookup
      intro rename₁ rename₂ _
      rfl)
    (fun address ha => by subst ha; decide)

/-- In the moved state, `r` reads the cell. -/
example : (movedLeft.reuseMoved 0 1).read movedR = some (.heap 0) := by
  simp [State.reuseMoved, State.read, movedLeft, reuseRename, Value.rename]

/-- In the moved state, the cell holds the moved object. -/
example : (movedLeft.reuseMoved 0 1).heap 0 = some movedNew := by
  simp [State.reuseMoved, movedLeft, reuseUnrename]
  rfl

/-- `r` returns `.heap 1` from `movedLeft` in the logical model of the modeled externs. -/
theorem return_moved :
    Exec (Source.Ownership.logicalModel Source.Model.prims) .empty movedLeft (.return movedR)
      (.returned (.heap 1) movedLeft) :=
  .return (by simp [Source.Ownership.logicalModel, Source.ghostRC, model, State.read, movedLeft])

/-- `Exec.rename` with `moved_pair`: the run of `return r` from `movedLeft` gives a run from the
moved state. -/
example : ∃ result', Exec (Source.Ownership.logicalModel Source.Model.prims) .empty
      (movedLeft.reuseMoved 0 1) (.return movedR) result' ∧
    ExecResult.RenamedOn (reuseRename 0 1) (· = movedR) (.returned (.heap 1) movedLeft) result' :=
  Exec.rename Source.Model.prims_letRenaming (live := (· = movedR)) (jumps := fun _ => False)
    return_moved (fun _ _ h _ => h.elim) (.return rfl) moved_pair

/-- `movedLeft` before the allocation at address 1: `x` reads the cell `.heap 0`. -/
def movedBefore : State where
  locals := fun y => if y.name = movedX.name then some (.heap 0) else none
  heap := fun address => if address = 0 then some movedOld else none
  next := 1

/-- The allocation of `movedNew` and the binding of `r` that give `movedLeft`. -/
theorem moved_allocation : Source.Ownership.Invariant.Allocation [`r] movedBefore movedLeft
    movedNew where
  lookup := by simp [movedLeft, movedBefore]
  other address h := by
    simp only [movedLeft, movedBefore] at h ⊢
    split <;> simp_all
  next := rfl
  read y hy := by
    have hr : y.name ≠ movedR.name := by simpa [movedR] using hy
    simp [State.read, movedLeft, movedBefore, hr]

/-- The store of the tag 1 into the cell at address 0 of `movedBefore`. -/
theorem moved_stores : CellStores 0 movedBefore
    (movedBefore.replaceObject 0 (movedOld.withTag 1)) :=
  .setTag (.constructor (by simp [movedBefore]) rfl) (.nil _)

/-- Every address of `movedBefore` is below its `next`. -/
theorem moved_below : Source.Ownership.Invariant.BelowNext [`r] movedBefore where
  heap address object h := by
    simp only [movedBefore] at h
    split at h <;> simp_all [movedBefore]
  children address object h := by
    simp only [movedBefore] at h
    split at h
    · cases h
      exact ⟨[], rfl, by simp⟩
    · cases h
  locals y value _ h := by
    simp only [movedBefore, State.read] at h
    split at h
    · cases h
      intro address haddress
      cases haddress
      decide
    · cases h

/-- `RelOutside.reuse_moved` for the store of the tag 1 into the cell: the moved state of
`movedLeft` and the counted state after the store agree on every object and every local but `r`. -/
theorem moved_rel : Source.Ownership.Invariant.RelOutside [`r] (movedLeft.reuseMoved 0 1)
    (movedBefore.replaceObject 0 (movedOld.withTag 1)) :=
  Source.Ownership.Invariant.RelOutside.reuse_moved (logical := movedBefore)
    (counted := movedBefore) (reused := movedOld.withTag 1)
    ⟨fun _ object h => ⟨object.header.references, by simpa using h⟩, fun _ _ => rfl, rfl⟩
    moved_below moved_stores (Heap.insert_self movedBefore.heap 0 _) moved_allocation
    ⟨[], rfl, by simp⟩
    ⟨.singleThreaded 1, rfl⟩

/-- The checker state in which `r` has kind `owned 1`. -/
def movedOwned : Source.Ownership.State := [(movedR, { kind := .owned 1 })]

/-- No object of `movedLeft` has synchronous children: no heap edge counts. -/
theorem movedLeft_edges (cells : List Address) (target : Address) :
    movedLeft.heapOwnedCountExcept cells target = 0 := by
  simp [State.heapOwnedCountExcept, Heap.ownedCountUpToExcept, Heap.ownedContribution,
    HeapObject.synchronousOwnedCount, Payload.synchronousChildren?, movedLeft, movedOld, movedNew]

/-- `Holds` at `movedLeft`, related to itself: `r` owns the allocation at address 1 and the frame
holds the token of the reuse cell 0. -/
theorem moved_holds :
    Source.Ownership.Invariant.Holds movedOwned [.heap 0] [0] movedLeft movedLeft := by
  have htokens : Source.Ownership.Invariant.tokensOf movedLeft movedOwned = [.heap 1] := by
    simp [movedOwned, Source.Ownership.Invariant.tokensOf, Source.Ownership.Invariant.varTokens,
      movedLeft, State.read, Source.Ownership.Kind.tokens]
  refine ⟨.refl _, fun address object h => ?_, fun address object references h hcount => ?_,
    fun address hmem => ?_, by simp [movedOwned]⟩
  · simp only [movedLeft] at h ⊢
    split at h
    · next ha => subst ha; decide
    · split at h
      · next ha => subst ha; decide
      · cases h
  · rw [htokens, movedLeft_edges]
    simp only [movedLeft] at h
    split at h
    · next ha =>
        subst ha
        cases h
        cases hcount
        decide
    · split at h
      · next ha =>
          subst ha
          cases h
          cases hcount
          decide
      · cases h
  · rw [htokens] at hmem
    simp only [List.cons_append, List.nil_append, List.mem_cons, Value.heap.injEq,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> rfl

/-- Every address of the moved state of `movedLeft` is below its `next`, 1. -/
theorem moved_moved_below : (movedLeft.reuseMoved 0 1).HeapBelowNext := by
  intro address object h
  show address < 1
  cases address with
  | zero => decide
  | succ address => simp [State.reuseMoved, reuseUnrename, movedLeft] at h

/-- `Holds.reuse_moved` on `moved_holds`: in the moved state, related to itself, `r` owns the cell
0, which holds the moved allocation, with no frame and no reuse cells. -/
theorem moved_holds_moved : Source.Ownership.Invariant.Holds movedOwned [] []
    (movedLeft.reuseMoved 0 1) (movedLeft.reuseMoved 0 1) :=
  moved_holds.reuse_moved (old := movedOld) (allocated := movedNew) (reused := movedNew)
    (by decide) rfl rfl rfl rfl
    (by simp [State.reuseMoved, movedLeft, reuseUnrename]; rfl) rfl rfl
    (fun _ hne hlt => absurd (Nat.le_zero.mp (Nat.le_of_lt_succ hlt)) hne) (.refl _)
    moved_moved_below (fun _ h => by cases h)

/-- `Values` at `movedLeft` for `movedOwned`: the record of `r` claims nothing about its value. -/
theorem moved_values :
    Source.Ownership.Invariant.Values .little movedOwned movedLeft movedLeft := by
  intro entry hmem _ _
  simp only [movedOwned, List.mem_singleton] at hmem
  subst hmem
  exact ⟨fun hkind => (by rcases hkind with h | h <;> cases h), fun _ _ h => (by cases h),
    fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- `Tracks.reuse_moved` on `moved_holds` and `moved_values`: in the moved state, related to
itself, `r` owns the cell 0, with no frame and no reuse cells, and its record still holds. -/
theorem moved_tracks_moved : Source.Ownership.Invariant.Tracks .little movedOwned [] []
    (movedLeft.reuseMoved 0 1) (movedLeft.reuseMoved 0 1) :=
  Source.Ownership.Invariant.Tracks.reuse_moved (old := movedOld) (allocated := movedNew)
    (reused := movedNew) ⟨moved_holds, moved_values⟩ (by decide) rfl rfl rfl rfl
    (by simp [State.reuseMoved, movedLeft, reuseUnrename]; rfl) rfl rfl rfl
    (fun _ hne hlt => absurd (Nat.le_zero.mp (Nat.le_of_lt_succ hlt)) hne) (.refl _)
    moved_moved_below (fun _ h => by cases h)
    (fun _ _ _ _ _ _ hlookup hpayload =>
      moved_allocation.objectFields_reuseRename moved_below ⟨[], rfl, by simp⟩ hlookup hpayload)
    (moved_values.not_cell (origin := movedX) (fun entry hmem hread => by
        simp only [movedOwned, List.mem_singleton] at hmem
        subst hmem
        simp [State.read, movedLeft] at hread)
      (fun entry hmem _ => by
        simp only [movedOwned, List.mem_singleton] at hmem
        subst hmem
        rfl)
      (fun entry hmem _ h => by
        simp only [movedOwned, List.mem_singleton] at hmem
        subst hmem
        cases h)
      (fun entry hmem _ h => by
        simp only [movedOwned, List.mem_singleton] at hmem
        subst hmem
        cases h))

/-- The checker state in which `r` has kind `owned 1` and the origin `x` of the reuse kind
`owned 0`. -/
def movedOrigin : Source.Ownership.State :=
  [(movedR, { kind := .owned 1 }), (movedX, { kind := .owned 0 })]

/-- `Values` at `movedLeft` for `movedOrigin`: neither record claims anything about its value. -/
theorem moved_origin_values :
    Source.Ownership.Invariant.Values .little movedOrigin movedLeft movedLeft := by
  intro entry hmem _ _
  simp only [movedOrigin, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;>
    exact ⟨fun hkind => (by rcases hkind with h | h <;> cases h), fun _ _ h => (by cases h),
      fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- `Values.not_cell` for `movedOrigin` with the origin `x`, the one variable that reads the cell
0 in `movedLeft`: no record of `movedOrigin` points at anything in the cell. -/
theorem moved_origin_not_cell : ∀ entry ∈ movedOrigin, ∀ value,
    movedLeft.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap 0) ∧
      (∀ source index, entry.2.field? = some (source, index) →
        movedLeft.read source ≠ some (.heap 0)) ∧
      (∀ source slot, entry.2.slot? = some (source, slot) →
        movedLeft.read source ≠ some (.heap 0)) := by
  have hmem : ∀ entry ∈ movedOrigin, entry = (movedR, { kind := .owned 1 }) ∨
      entry = (movedX, { kind := .owned 0 }) := by
    intro entry h
    simpa [movedOrigin] using h
  refine moved_origin_values.not_cell (origin := movedX) (fun entry h hread => ?_)
    (fun entry h _ => ?_) (fun entry h _ hfield => ?_) (fun entry h _ hslot => ?_)
  · rcases hmem entry h with rfl | rfl
    · simp [State.read, movedLeft] at hread
    · rfl
  · rcases hmem entry h with rfl | rfl <;> rfl
  · rcases hmem entry h with rfl | rfl <;> cases hfield
  · rcases hmem entry h with rfl | rfl <;> cases hslot

/-- `Holds` at `movedLeft` for `movedOrigin`: `x` holds no token, so the tokens are those of
`moved_holds`, and the frame holds the token of the cell 0. -/
theorem moved_origin_holds :
    Source.Ownership.Invariant.Holds movedOrigin [.heap 0] [0] movedLeft movedLeft := by
  have htokens : Source.Ownership.Invariant.tokensOf movedLeft movedOrigin =
      Source.Ownership.Invariant.tokensOf movedLeft movedOwned := by
    simp [movedOrigin, movedOwned, Source.Ownership.Invariant.tokensOf,
      Source.Ownership.Invariant.varTokens, movedLeft, State.read, Source.Ownership.Kind.tokens,
      movedR, movedX]
  exact moved_holds.mono (fun _ => Nat.le_of_eq (by rw [htokens]))
    (fun _ hvalue => by rwa [htokens] at hvalue)
    (by simp [movedOrigin, movedR, movedX])

/-- `Tracks.cell_reader` at `movedLeft` for `movedOrigin`, whose frame holds the token of the cell
0 at the count 1: `x`, which reads the cell, holds no token and is neither a scalar nor a
constant. -/
theorem moved_origin_cell_reader : ∀ entry ∈ movedOrigin,
    movedLeft.read entry.1 = some (.heap 0) →
      entry.2.kind.tokens = 0 ∧ entry.2.kind ≠ .scalar ∧ entry.2.kind ≠ .persistent :=
  Source.Ownership.Invariant.Tracks.cell_reader (byteOrder := .little) (frame := [])
    (object := movedOld) ⟨moved_origin_holds, moved_origin_values⟩ (by simp [movedLeft]) rfl

/-- `Tracks.not_cell` at `movedLeft` for `movedOrigin`, with no kept variable: `x`, which reads the
cell 0 and holds no token, claims no constructor, and no record has a field or slot fact. -/
example : ∀ entry ∈ movedOrigin, ∀ value, movedLeft.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap 0) ∧
      (∀ source index, entry.2.field? = some (source, index) →
        movedLeft.read source ≠ some (.heap 0)) ∧
      (∀ source slot, entry.2.slot? = some (source, slot) →
        movedLeft.read source ≠ some (.heap 0)) := by
  have hmem : ∀ entry ∈ movedOrigin, entry = (movedR, { kind := .owned 1 }) ∨
      entry = (movedX, { kind := .owned 0 }) := by
    intro entry h
    simpa [movedOrigin] using h
  refine Source.Ownership.Invariant.Tracks.not_cell (byteOrder := .little) (frame := [])
    (object := movedOld) (kept := fun _ => False) ⟨moved_origin_holds, moved_origin_values⟩
    (by simp [movedLeft]) rfl (fun _ h => h.elim) (fun entry h _ _ _ _ _ hctor => ?_)
    (fun entry h _ _ hfield => ?_) (fun entry h _ _ hslot => ?_)
  · rcases hmem entry h with rfl | rfl <;> cases hctor
  · rcases hmem entry h with rfl | rfl <;> cases hfield
  · rcases hmem entry h with rfl | rfl <;> cases hslot

end CertiLeanTest.Ownership.RenameLaws
