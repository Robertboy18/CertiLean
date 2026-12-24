/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Reset.Nested
import CertiLeanTest.Heap.ResetJoin

/-!
# Instances of the facts of a reset block nested in an enclosing one

`CertiLean.Simulation.Concrete.Heap.Reset.Nested` takes a reset block in the body of the join
point of an enclosing reset block. Below, the enclosing block has the token `T`, the flag `F` and
the reuse cell `0` of `twoCell` (`CertiLeanTest.Heap.ResetCell`), whose one field `.heap 1` the
masked local `z` reads.

* `fastOuter_outerFast`: after `del z` and the binds of `T` and `F`, the fast arm of the enclosing
  block keeps `ResetOuterFast`: `F` reads `0`, `T` reads the cell `0`, whose field at the index `0`
  is the value of `z`. `fastOuterChecked_outerFast`: the write of the check `c` of the inner block
  keeps it (`ResetOuterFast.write`).
* `fastOuter_cellsFact` (`ResetCellsFact.cons_owned_iff`) and `fastOuter_entry`
  (`ResetOuterFast.entry`): the value of `p` moves to the frame, and the fast case of the entry fact
  of the enclosing reuse switch holds with no local left.
* `slowOuter_outerSlow`, `slowOuterBound_outerSlow` and `slowOuter_entry`: on the slow arm `F`
  reads `1` and the owned local `p` holds no unboxed scalar (`ResetOuterSlow`); the bind of the
  result `w` of an inner reuse switch keeps it (`ResetOuterSlow.bind`), and it gives the slow case
  of the entry fact (`ResetOuterSlow.entry`).
* `fastOuter_keepErasure` and `fastOuter_eraseObject`: `ResetOuterFast` survives every count
  erasure that keeps the cell `0` (the premise `keepErasure` of
  `countedCoveredResetEntryCellsRecursive`), for instance freeing the object at `5`.
* `twoCellProjected_fieldsShaped`, `twoCellReleased_fieldsShaped` and `twoCellProjected_shape`:
  the object `cell` that `z` names matches `emptyLayout` (`ResetFieldsShaped`), `dec z` keeps the
  fact (`ResetFieldsShaped.of_countErasure`), and it gives the constructor shape of `z`
  (`ResetFieldsShaped.shape`). `twoCell_fieldsShaped` and `twoCell_shape`: before the read, the
  object `outerCell` that `p` names matches `outerLayout`, and the covered fact of `[p]` gives the
  constructor shape of `p` (`ResetFieldsShaped.shape_of_covered`), and back
  (`twoCell_fieldsShaped_of_shape`, `ResetFieldsShaped.of_shapes`). `twoCell_outerFields` and
  `twoCellProjected_fieldsShaped_of_field`: `p` has the shape `fields` of the field `z`, and the
  read of `z` gives its fact (`ResetFieldsShaped.write_field`). `slowField_entry` and
  `slowField_firstRead`: on the slow arm of an enclosing block whose body owns `p`, the read
  `let z := oproj[0] p` keeps the entry fact and gives the positions of a reset block of `p` with
  the masked local `z` (`ResetReuseEntryHeldCells.write_first`). `slowField_keepBoxed` and
  `slowFieldErased_keepBoxed`: the write of `F` and freeing the object at `5` keep
  `ResetFieldsShaped` and that `p` holds no unboxed scalar (`ResetFieldsShaped.keep_boxed`), and
  `slowField_firstReadKept` reads `z` from these kept facts
  (`ResetReuseEntryHeldCells.write_first_kept`).
  `nested_shapesFresh` is the premise `guardedFresh` of `countedCoveredResetEntryCellsRecursive` at
  the guarded locals of these shapes and the block `maskedReset`.
* The block `maskedJoin` of `CertiLeanTest.Heap.ResetJoin` (origin `p`, masked `z`, reuse switch
  `maskedReuse` with the result `w` and the allocation `a`) as the inner block, with the other
  owned locals `[c, d]`, inside an enclosing block that masks `[p, c, d]`: `nested_outerFresh`,
  `nested_reuseFresh`, `nested_ownedAllocFresh` and `nested_restKept` are the name premises of
  `countedCoveredResetNestedLiteralsReuseRecursive`, and `nested_checkFresh`, `nested_tokenFresh`,
  `nested_flagFresh`, `nested_slowReorder`, `nested_allocFresh`, `nested_fastReorder` and
  `nested_zFresh` its premises that depend on `[c, d]` (the slow arm leaves `[d, c]`).
* `nested_innerMasked`, `nested_outerSlowReorder` and `nested_outerFastReorder`: the premises of
  `countedCoveredResetNestedJoinRecursive` on the inner block and on the enclosing reuse switch
  `outerReuse`, which stores or consumes the result `w` of the inner one.

Each instance is one state or one block; the theorems of `ResetNested` hold for every program,
block, frame, list of owned locals and state.
-/

namespace CertiLeanTest.Heap.ResetNestedFacts

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CoveredFact ResetCellsFact ResetOuterFast
  ResetOuterSlow ResetReuseEntryHeldCells reuseStoredLocals ResetFieldsShaped ResetPositions
  ObjectLocalsBoxed)
open CertiLean.Simulation.Concrete.Heap (ConstructorLayout ObjectShape ObjectShape.Holds)
open CertiLeanTest.Ownership.Invariant (outerCell)
open CertiLeanTest.Ownership.ReuseRun (checkId tokenParam flagParam)
open CertiLeanTest.Heap.ResetCell (twoCellProjected_heap_one twoCellProjected_release
  twoCellProjected twoCellReleased twoCellReleased_read_p
  twoCellReleased_heap_zero twoCellReleased_resetCellFact slowChecked slowChecked_coveredFact)
open CertiLeanTest.Heap.ResetJoin (maskedReset maskedReuse reuseParam twoCellProjected_read_z)

/-- The token `T` of the enclosing block. -/
def outerTokenId : FVarId := uniqFVarId 40

/-- The flag `F` of the enclosing block. -/
def outerFlagId : FVarId := uniqFVarId 41

/-- `twoCellReleased` with `T` bound to the cell `0` and `F` to `0`: the fast arm of the
enclosing block. -/
def fastOuter : State :=
  (twoCellReleased.write outerTokenId (.heap 0)).write outerFlagId (.scalar (.uint8 0))

theorem fastOuter_read_p : fastOuter.read (uniqFVarId 1) = some (.heap 0) := by
  rw [fastOuter, State.read_write_of_name_ne _ _ _ _ (by decide),
    State.read_write_of_name_ne _ _ _ _ (by decide)]
  exact twoCellReleased_read_p

/-- **`ResetOuterFast` at `fastOuter`.** `F` reads `0`, `T` reads the cell `0`, and its field at
the index `0` is the value `.heap 1` of `z`. -/
theorem fastOuter_outerFast :
    ResetOuterFast [uniqFVarId 2] [0] 1 outerTokenId outerFlagId 0 fastOuter := by
  refine ⟨?_, ?_, [.heap 1], ⟨outerCell, [], [], twoCellReleased_heap_zero, rfl⟩, ?_, ?_, rfl⟩
  · rw [fastOuter, State.read_write]
    simp
  · rw [fastOuter, State.read_write_of_name_ne _ _ _ _ (by decide), State.read_write]
    simp
  · rw [List.map_singleton, List.map_singleton, fastOuter,
      State.read_write_of_name_ne _ _ _ _ (by decide),
      State.read_write_of_name_ne _ _ _ _ (by decide)]
    exact congrArg (· :: []) twoCellProjected_read_z
  · simp

/-- **`ResetOuterFast.write` at `fastOuter`.** The write of the check `c` of the inner block keeps
`ResetOuterFast`. -/
theorem fastOuterChecked_outerFast :
    ResetOuterFast [uniqFVarId 2] [0] 1 outerTokenId outerFlagId 0
      (fastOuter.write checkId (.scalar (.uint8 0))) :=
  fastOuter_outerFast.write (localId := checkId) (by decide)

/-- **`ResetCellsFact.cons_owned_iff` at `fastOuter`.** The fast-arm fact at the cell `0` with `p`
owned is the fact with the value `.heap 0` of `p` in the frame. -/
theorem fastOuter_cellsFact : ResetCellsFact [.heap 0] [] [0] [] fastOuter :=
  (ResetCellsFact.cons_owned_iff fastOuter_read_p).mp
    ((twoCellReleased_resetCellFact.write fun other member => by
      rw [List.mem_singleton.mp member]
      decide).write fun other member => by
      rw [List.mem_singleton.mp member]
      decide)

/-- **`ResetOuterFast.entry` at `fastOuter`.** The fast case of the entry fact of the enclosing
reuse switch, with no local left and no enclosing cell, for every context. -/
theorem fastOuter_entry (context : EmitC.Direct.Context) :
    ResetReuseEntryHeldCells context [] [] [uniqFVarId 2] [0] 1 outerTokenId outerFlagId []
      fastOuter :=
  fastOuter_outerFast.entry fastOuter_cellsFact

/-- `slowChecked` with `F` bound to `1`: the slow arm of the enclosing block. -/
def slowOuter : State := slowChecked.write outerFlagId (.scalar (.uint8 1))

/-- **`ResetOuterSlow` at `slowOuter`.** `F` reads `1`, and the owned local `p` reads `.heap 0`, no
unboxed scalar, for every context. -/
theorem slowOuter_outerSlow (context : EmitC.Direct.Context) :
    ResetOuterSlow context [uniqFVarId 1] outerFlagId slowOuter := by
  refine ⟨?_, ?_⟩
  · rw [slowOuter, State.read_write]
    simp
  · intro id scalar type member read _
    rw [List.mem_singleton.mp member, slowOuter, State.read_write_of_name_ne _ _ _ _ (by decide),
      slowChecked, State.read_write_of_name_ne _ _ _ _ (by decide)] at read
    rw [show (twoCellReleased.eraseObject 0).read (uniqFVarId 1) = some (.heap 0) from
      twoCellReleased_read_p] at read
    cases read

/-- **`ResetOuterSlow.bind` at `slowOuter`.** The bind of the result `w` of a reuse switch to the
object `2` keeps `ResetOuterSlow`, with `w` owned. -/
theorem slowOuterBound_outerSlow (context : EmitC.Direct.Context) :
    ResetOuterSlow context [reuseParam.fvarId, uniqFVarId 1] outerFlagId
      (slowOuter.write reuseParam.fvarId (.heap 2)) :=
  (slowOuter_outerSlow context).bind (by decide)

/-- **`ResetOuterSlow.entry` at `slowOuter`.** The slow case of the entry fact of the enclosing
reuse switch, with no local left, from the covered fact after the write of `F`. -/
theorem slowOuter_entry (context : EmitC.Direct.Context) :
    ResetReuseEntryHeldCells context [] [] [uniqFVarId 2] [0] 1 outerTokenId outerFlagId []
      slowOuter :=
  (slowOuter_outerSlow context).entry
    (ResetCellsFact.nil_iff.mpr
      ⟨slowChecked_coveredFact.1.write fun _ member => absurd member List.not_mem_nil,
        slowChecked_coveredFact.2.1.write _ _, slowChecked_coveredFact.2.2.write _ _⟩)
    (fun _ member => absurd member List.not_mem_nil)

/-- The locals that the enclosing block masks: the origin `p` of the inner block and the fields
`c` and `d`. -/
def nestedMasked : List FVarId := [uniqFVarId 1, uniqFVarId 42, uniqFVarId 43]

/-- The enclosing token, flag and masked locals differ from the check `c` of the inner block,
from its token `t` and flag `f`, and from every local it projects. -/
theorem nested_outerFresh :
    ∀ other ∈ outerTokenId :: outerFlagId :: nestedMasked, other.name ≠ maskedReset.check.name ∧
      other.name ≠ tokenParam.fvarId.name ∧ other.name ≠ flagParam.fvarId.name ∧
      ∀ pair ∈ maskedReset.released, other.name ≠ pair.1.name := by
  decide

/-- The enclosing token, flag and masked locals differ from the allocation `a` and the result `w`
of the inner reuse switch. -/
theorem nested_reuseFresh :
    ∀ other ∈ outerTokenId :: outerFlagId :: nestedMasked,
      other.name ≠ maskedReuse.alloc.fvarId.name ∧ other.name ≠ reuseParam.fvarId.name := by
  decide

/-- The other owned locals `[c, d]` of the inner block differ from the allocation `a`. -/
theorem nested_ownedAllocFresh :
    ∀ other ∈ [uniqFVarId 42, uniqFVarId 43], other.name ≠ maskedReuse.alloc.fvarId.name := by
  decide

/-- The locals `[d, c]` that the slow arm leaves are owned by the inner block. -/
theorem nested_restKept :
    ∀ id ∈ [uniqFVarId 43, uniqFVarId 42], id ∈ [uniqFVarId 42, uniqFVarId 43] := by
  decide

/-- `z`, `c` and `d` differ from the check `c` of `isShared p`. -/
theorem nested_checkFresh :
    ∀ other ∈ maskedReset.masked ++ [uniqFVarId 42, uniqFVarId 43],
      other.name ≠ maskedReset.check.name := by
  decide

/-- `z`, `p`, `c` and `d` differ from the token `t`. -/
theorem nested_tokenFresh :
    ∀ other ∈ maskedReset.masked ++ maskedReset.origin :: [uniqFVarId 42, uniqFVarId 43],
      other.name ≠ tokenParam.fvarId.name := by
  decide

/-- `z`, `p`, `c` and `d` differ from the flag `f`. -/
theorem nested_flagFresh :
    ∀ other ∈ maskedReset.masked ++ maskedReset.origin :: [uniqFVarId 42, uniqFVarId 43],
      other.name ≠ flagParam.fvarId.name := by
  decide

/-- The slow arm consumes `z` and leaves `[d, c]`. -/
theorem nested_slowReorder :
    (maskedReset.masked ++ [uniqFVarId 42, uniqFVarId 43]).Perm
      ([uniqFVarId 2] ++ [uniqFVarId 43, uniqFVarId 42]) :=
  .cons (uniqFVarId 2) (.swap (uniqFVarId 43) (uniqFVarId 42) [])

/-- `d` and `c` differ from the allocation `a`. -/
theorem nested_allocFresh :
    ∀ other ∈ [uniqFVarId 43, uniqFVarId 42], other.name ≠ maskedReuse.alloc.fvarId.name := by
  decide

/-- The fast arm stores `z` and keeps no field, and `[d, c]` is left. -/
theorem nested_fastReorder :
    (reuseStoredLocals maskedReuse.stores ++
      (([] : List (FVarId × Nat)).map Prod.fst ++ [uniqFVarId 43, uniqFVarId 42])).Perm
        (maskedReset.masked ++ [uniqFVarId 42, uniqFVarId 43]) :=
  .cons (uniqFVarId 2) (.swap (uniqFVarId 42) (uniqFVarId 43) [])

/-- `d` and `c` differ from the result `w`. -/
theorem nested_zFresh :
    ∀ other ∈ [uniqFVarId 43, uniqFVarId 42], other.name ≠ reuseParam.fvarId.name := by
  decide

/-- `ResetOuterFast` of the enclosing fast arm survives every count erasure that keeps the open
cell `0`: the premise `keepErasure` of `countedCoveredResetEntryCellsRecursive` at this fact. -/
theorem fastOuter_keepErasure {state later : State}
    (kept : ResetOuterFast [uniqFVarId 2] [0] 1 outerTokenId outerFlagId 0 state)
    (erasure : later.CountErasure state)
    (heaps : ∀ cell ∈ [0], later.heap cell = state.heap cell) :
    ResetOuterFast [uniqFVarId 2] [0] 1 outerTokenId outerFlagId 0 later :=
  kept.of_reads (fun id _ => erasure.read id) (heaps _ List.mem_cons_self)

/-- Freeing the object at `5`, which is not the open cell `0`, is such a count erasure. -/
theorem fastOuter_eraseObject :
    ResetOuterFast [uniqFVarId 2] [0] 1 outerTokenId outerFlagId 0 (fastOuter.eraseObject 5) :=
  fastOuter_keepErasure fastOuter_outerFast (State.CountErasure.eraseObject _ _)
    fun _ member => by
      rw [List.mem_singleton.mp member]
      exact Heap.erase_other fastOuter.heap 5 0 (by decide)

/-- The layout of `cell`: the tag `0` and no field. -/
def emptyLayout : ConstructorLayout := ⟨0, 0, 0, 0⟩

/-- After `let z := oproj[0] p`, the object `cell` that `z` names matches `emptyLayout`. -/
theorem twoCellProjected_fieldsShaped :
    ResetFieldsShaped [(uniqFVarId 2, [emptyLayout])] twoCellProjected := by
  intro pair member address object read lookup
  obtain rfl := List.mem_singleton.mp member
  rw [twoCellProjected_read_z] at read
  simp only [Option.some.injEq, Value.heap.injEq] at read
  subst read
  rw [twoCellProjected_heap_one] at lookup
  cases lookup
  refine ⟨emptyLayout, List.mem_singleton_self _, ?_⟩
  unfold CertiLean.Simulation.Concrete.Heap.ConstructorLayout.Matches
  exact ⟨rfl, [], [], [], rfl, rfl, rfl, rfl⟩

/-- `dec z` frees `cell`, and `ResetFieldsShaped` holds on (`ResetFieldsShaped.of_countErasure`). -/
theorem twoCellReleased_fieldsShaped :
    ResetFieldsShaped [(uniqFVarId 2, [emptyLayout])] twoCellReleased :=
  twoCellProjected_fieldsShaped.of_countErasure twoCellProjected_release.countErasure

/-- At `twoCellProjected`, `z` has the constructor shape of `emptyLayout`
(`ResetFieldsShaped.shape`). -/
theorem twoCellProjected_shape :
    ∀ address, twoCellProjected.read (uniqFVarId 2) = some (.heap address) →
      ObjectShape.Holds twoCellProjected.heap (.constructor [emptyLayout]) (.heap address) :=
  twoCellProjected_fieldsShaped.shape List.mem_cons_self fun address read => by
    rw [twoCellProjected_read_z] at read
    simp only [Option.some.injEq, Value.heap.injEq] at read
    subst read
    rw [twoCellProjected_heap_one]
    rfl

/-- The layout of `outerCell`: the tag `0` and one object field. -/
def outerLayout : ConstructorLayout := ⟨0, 1, 0, 0⟩

/-- At `twoCell`, the object `outerCell` that `p` names matches `outerLayout`. -/
theorem twoCell_fieldsShaped :
    ResetFieldsShaped [(uniqFVarId 1, [outerLayout])]
      CertiLeanTest.Ownership.Invariant.twoCell := by
  intro pair member address object read lookup
  obtain rfl := List.mem_singleton.mp member
  rw [CertiLeanTest.Ownership.ReuseRun.twoCell_read_p] at read
  simp only [Option.some.injEq, Value.heap.injEq] at read
  subst read
  rw [CertiLeanTest.Heap.ResetCell.twoCell_heap_zero] at lookup
  cases lookup
  refine ⟨outerLayout, List.mem_singleton_self _, ?_⟩
  unfold CertiLean.Simulation.Concrete.Heap.ConstructorLayout.Matches
  exact ⟨rfl, [.heap 1], [], [], rfl, rfl, rfl, rfl⟩

/-- At `twoCell`, the covered fact of `[p]` gives the constructor shape of `p`
(`ResetFieldsShaped.shape_of_covered`). -/
theorem twoCell_shape :
    ∀ address, CertiLeanTest.Ownership.Invariant.twoCell.read (uniqFVarId 1) =
        some (.heap address) →
      ObjectShape.Holds CertiLeanTest.Ownership.Invariant.twoCell.heap
        (.constructor [outerLayout]) (.heap address) :=
  twoCell_fieldsShaped.shape_of_covered List.mem_cons_self
    CertiLeanTest.Heap.ResetCell.twoCell_coveredFact

/-- Back from the constructor shape of `p` at `twoCell` to `ResetFieldsShaped`
(`ResetFieldsShaped.of_shapes`). -/
theorem twoCell_fieldsShaped_of_shape :
    ResetFieldsShaped [(uniqFVarId 1, [outerLayout])]
      CertiLeanTest.Ownership.Invariant.twoCell :=
  ResetFieldsShaped.of_shapes fun _ member => by
    rw [List.mem_singleton.mp member]
    exact twoCell_shape

/-- At `twoCell`, the object `outerCell` that `p` names has the shape `fields [(0, [emptyLayout])]`:
its field at the index `0` is `.heap 1`, the object `cell` of the layout `emptyLayout`. -/
theorem twoCell_outerFields :
    CertiLean.Simulation.Concrete.Heap.Shaped CertiLeanTest.Ownership.Invariant.twoCell.heap
      (some (.fields [(0, [emptyLayout])])) (.heap 0) :=
  CertiLean.Simulation.Concrete.Heap.Shaped.of_holds
    (.fieldsHeap _ 0 outerCell CertiLeanTest.Heap.ResetCell.twoCell_heap_zero
      fun objectFields usizeFields scalarBytes payload index fieldLayouts field found read => by
        simp only [outerCell, CertiLean.Runtime.Payload.constructor.injEq] at payload
        obtain ⟨rfl, -, -⟩ := payload
        cases index with
        | zero =>
          simp [List.lookup] at found read
          subst found
          subst read
          exact twoCellProjected_shape 1 twoCellProjected_read_z
        | succ index => simp at read)

/-- **`ResetFieldsShaped.write_field` at `twoCell`.** The read `let z := oproj[0] p` gives
`ResetFieldsShaped` of `z` at `emptyLayout` from the shape of `p` (`twoCell_outerFields`). -/
theorem twoCellProjected_fieldsShaped_of_field :
    ResetFieldsShaped [(uniqFVarId 2, [emptyLayout])] twoCellProjected :=
  ResetFieldsShaped.write_field (shapes := []) (index := 0)
    (fun _ none => absurd none List.not_mem_nil) (fun _ none => absurd none List.not_mem_nil)
    twoCell_outerFields rfl
    (.constructor CertiLeanTest.Heap.ResetCell.twoCell_heap_zero rfl rfl)

/-- `twoCell` with `F` bound to `1`: the slow arm of an enclosing block whose body owns `p`. -/
def slowField : State := CertiLeanTest.Ownership.Invariant.twoCell.write outerFlagId
  (.scalar (.uint8 1))

theorem slowField_read_p : slowField.read (uniqFVarId 1) = some (.heap 0) := by
  rw [slowField, State.read_write_of_name_ne _ _ _ _ (by decide)]
  exact CertiLeanTest.Ownership.ReuseRun.twoCell_read_p

/-- The slow case of the entry fact of the enclosing reuse switch with the owned local `p`, for
every context: `F` reads `1`, the covered fact of `[p]` stays after the write of `F`, and `p`
reads `.heap 0`, no unboxed scalar. -/
theorem slowField_entry (context : EmitC.Direct.Context) :
    ResetReuseEntryHeldCells context [] [uniqFVarId 1] [] [] 1 outerTokenId outerFlagId []
      slowField := by
  have covered := CertiLeanTest.Heap.ResetCell.twoCell_coveredFact
  refine .inr ⟨?_, ResetCellsFact.nil_iff.mpr
    ⟨covered.1.write (by decide), covered.2.1.write _ _, covered.2.2.write _ _⟩, ?_⟩
  · rw [slowField, State.read_write]
    simp
  · intro id scalar type member read _
    rw [List.mem_singleton.mp member, slowField_read_p] at read
    cases read

/-- **`ResetReuseEntryHeldCells.write_first` at `slowField`.** The read `let z := oproj[0] p` of
the one field of `outerCell` keeps the entry fact and gives the positions of a reset block of `p`
with the masked local `z` at the index `0`, for every context. -/
theorem slowField_firstRead (context : EmitC.Direct.Context) :
    ResetReuseEntryHeldCells context [] [uniqFVarId 1] [] [] 1 outerTokenId outerFlagId []
        (slowField.write (uniqFVarId 2) (.heap 1)) ∧
      ResetPositions (uniqFVarId 1) [] [uniqFVarId 2] [0]
        (slowField.write (uniqFVarId 2) (.heap 1)) ∧
      ObjectLocalsBoxed context ([uniqFVarId 2] ++ [])
        (slowField.write (uniqFVarId 2) (.heap 1)) :=
  ResetReuseEntryHeldCells.write_first (pending := uniqFVarId 1) (slowField_entry context)
    (fun _ none => absurd none List.not_mem_nil)
    (fun _ _ _ member => absurd member List.not_mem_nil)
    (twoCell_fieldsShaped.write (by decide)) List.mem_cons_self
    (fun _ _ _ _ layout member _ => by rw [List.mem_singleton.mp member])
    (by decide) (by decide) (by decide) (by decide) (by decide) slowField_read_p
    (.constructor CertiLeanTest.Heap.ResetCell.twoCell_heap_zero rfl rfl)

/-- **`ResetFieldsShaped.keep_boxed` at `slowField`.** The write of `F` keeps that `outerCell`
matches `outerLayout` and that `p` holds no unboxed scalar, for every context. -/
theorem slowField_keepBoxed (context : EmitC.Direct.Context) :
    ResetFieldsShaped [(uniqFVarId 1, [outerLayout])] slowField ∧
      ObjectLocalsBoxed context [uniqFVarId 1] slowField :=
  (ResetFieldsShaped.keep_boxed (context := context)).1
    ⟨twoCell_fieldsShaped, fun _ _ _ member read _ => by
      rw [List.mem_singleton.mp member, CertiLeanTest.Ownership.ReuseRun.twoCell_read_p] at read
      cases read⟩
    (by decide)

/-- Freeing the object at `5` is a count erasure, and both facts hold on. -/
theorem slowFieldErased_keepBoxed (context : EmitC.Direct.Context) :
    ResetFieldsShaped [(uniqFVarId 1, [outerLayout])] (slowField.eraseObject 5) ∧
      ObjectLocalsBoxed context [uniqFVarId 1] (slowField.eraseObject 5) :=
  (ResetFieldsShaped.keep_boxed (context := context)).2 (slowField_keepBoxed context)
    (State.CountErasure.eraseObject _ _)

/-- **`ResetReuseEntryHeldCells.write_first_kept` at `slowField`.** From the entry fact with the
kept facts of `slowField_keepBoxed`, the read `let z := oproj[0] p` gives the entry fact of a reset
block of `p` with the masked local `z`, for every context. -/
theorem slowField_firstReadKept (context : EmitC.Direct.Context) :
    ResetReuseEntryHeldCells context [] [uniqFVarId 1] [] [] 1 outerTokenId outerFlagId []
        (slowField.write (uniqFVarId 2) (.heap 1)) ∧
      ResetPositions (uniqFVarId 1) [] [uniqFVarId 2] [0]
        (slowField.write (uniqFVarId 2) (.heap 1)) ∧
      ObjectLocalsBoxed context ([uniqFVarId 2] ++ [])
        (slowField.write (uniqFVarId 2) (.heap 1)) :=
  ResetReuseEntryHeldCells.write_first_kept (pending := uniqFVarId 1)
    (fun _ none => absurd none List.not_mem_nil) (List.Perm.refl _)
    (fun _ member => absurd member List.not_mem_nil) List.mem_cons_self
    (fun _ member => by rw [List.mem_singleton.mp member])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨slowField_entry context, slowField_keepBoxed context⟩ slowField_read_p
    (.constructor CertiLeanTest.Heap.ResetCell.twoCell_heap_zero rfl rfl)

/-- `z` has none of the names of the check `c`, the token `T`, the flag `F` and the projections of
`maskedReset`: the premise `guardedFresh` of `countedCoveredResetEntryCellsRecursive` at the
guarded locals `shapes.map Prod.fst` of `ResetFieldsShaped`. -/
theorem nested_shapesFresh :
    ∀ other ∈ [(uniqFVarId 2, [emptyLayout])].map Prod.fst, other.name ≠ maskedReset.check.name ∧
      other.name ≠ tokenParam.fvarId.name ∧ other.name ≠ flagParam.fvarId.name ∧
      ∀ pair ∈ maskedReset.released, other.name ≠ pair.1.name := by
  decide

/-- The inner block `maskedReset` masks exactly the local `z` that the read `let z := oproj[0] p`
binds: the premise `innerMasked` of `countedCoveredResetNestedJoinRecursive`. -/
theorem nested_innerMasked : maskedReset.masked = [uniqFVarId 2] := rfl

/-- An enclosing reuse switch that stores the result `w` of the inner reuse switch at the position
`0` on its fast arm and consumes it on its slow arm. -/
def outerReuse : Source.Ownership.ReuseSwitch :=
  { maskedReuse with stores := [(0, .fvar reuseParam.fvarId)], args := [.fvar reuseParam.fvarId] }

/-- The slow arm of `outerReuse` consumes `w` and leaves `[d, c]`: the premise `slowReorder` of
`countedCoveredResetNestedJoinRecursive` after the inner slow arm of `nested_slowReorder`. -/
theorem nested_outerSlowReorder :
    (reuseParam.fvarId :: [uniqFVarId 43, uniqFVarId 42]).Perm
      ([reuseParam.fvarId] ++ [uniqFVarId 43, uniqFVarId 42]) :=
  .refl _

/-- The fast arm of `outerReuse` stores `w` and keeps no field, and `[d, c]` is left: the premise
`fastReorder` of `countedCoveredResetNestedJoinRecursive`. -/
theorem nested_outerFastReorder :
    (reuseStoredLocals outerReuse.stores ++
      (([] : List (FVarId × Nat)).map Prod.fst ++ [uniqFVarId 43, uniqFVarId 42])).Perm
        (reuseParam.fvarId :: [uniqFVarId 43, uniqFVarId 42]) :=
  .refl _

end CertiLeanTest.Heap.ResetNestedFacts
