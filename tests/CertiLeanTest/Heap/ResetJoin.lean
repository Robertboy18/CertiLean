/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.Reuse
import CertiLeanTest.Heap.ResetCell

/-!
# Instances of the premises of the covered reset block

The block is the join point `jp j t f := del t; return r` of `blockJoin` before the switch
`blockSwitch`, `let c := isShared p; cases c` with the fast arm `fastArm`
(`let z := oproj[0] p; dec z; jmp j p c`, `CertiLeanTest.Heap.ResetCell`) and the slow arm
`dec p; jmp j ◾ c`, over the parameters `t` and `f` of `CertiLeanTest.Ownership.ReuseRun`.
For it, with no other owned local:

* `resetSwitchOf?_blockSwitch`, `blockJoin_value`, `blockJoin_params`: the parse `blockReset` of
  the switch (origin `p`, check `c`, the projection `[(z, 0)]`, no masked local), and the body and
  parameters of the declaration.
* `resetArmsTyped_blockSwitch` and `blockSwitch_declarationType`: the arms are typed and `c` is a
  byte.
* `blockReset_releasedFresh`, `blockReset_checkFresh`, `blockReset_tokenFresh`,
  `blockReset_flagFresh`, `blockJoin_distinct` and `blockRest_joins`: the name premises, and `rest`
  emits no join point.
* `twoCell_blockEntry`: the entry fact `CoveredFact [] [p]` and `ResetSplit p [(z, 0)] []` at
  `twoCell`.
* `twoCellProjected_resetPositions` and `twoCellProjected_resetSplit`: `ResetPositions p [] [z] [0]`
  and `ResetSplit p [] [z]` at `twoCellProjected`, where `z` reads the field of `p`: the split with
  a masked local, from its position `0` (`ResetSplit.of_positions`).
* `twoCellProjected_fieldPositions`: the positions before the first store with `z` kept at `0`
  (`FieldPositions.of_reads`).
* `twoCell_toCoveredFact`: the fast-arm fact `twoCell_resetCellFact` at the reuse cell 0, whose
  child `.heap 1` is the pending value, gives back `CoveredFact [] [p]`
  (`ResetCellFact.toCoveredFact`).
* `twoCellProjected_keptCellFact` and `twoCellStored_resetCellFact`: after `let z := oproj[0] p`,
  the fast-arm fact with `z` owned and no pending field; the store `oset p[0] := z` moves the value
  of `z` to the pending values (`ResetCellFact.objectSet`).
* `twoCellProjected_reuseCellFact`, `twoCellStored_reuseCellFact` and `twoCellStored_coveredFact`:
  the fact `ReuseCellFact` of the stores `reuseStores` (`oset p[0] := z; jmp j p`) before the
  store, its step over the store (`ReuseCellFact.objectSet`), and the covered fact
  `CoveredFact [] [p]` at the jump (`ReuseCellFact.toCoveredFact`).
* `twoCellTagged_resetCellFact` and `twoCellTagged_reuseCellFact`: the step `setTag p 1` after the
  store keeps the fast-arm fact (`ResetCellFact.setTag`) and `ReuseCellFact`
  (`ReuseCellFact.setTag`).
* `twoCellErased_resetCellFact`: the store `oset p[0] := ◾` of the erased value makes it pending
  (`ResetCellFact.pendTagged`, `ResetCellFact.storeField`).
* `twoCellStored_reuseArmFact` and `twoCellTagged_reuseArmFact`: the arm fact `reuseArmFact` of
  the reuse switch over the store (`reuseArmFact_objectSet`) and over `setTag p 1`
  (`reuseArmFact_setTag`).
* `twoCellProjected_selectFast`: the tag `0` selects the fast arm `reuseStores` of the reuse switch
  read from `reuseAlternatives`, at the arm fact (`reuseArmFact_select`).
* `twoCellProjected_erasedReuseCellFact` and `twoCellErased_coveredFact`: `ReuseCellFact` of the
  stores `erasedStores` (`oset p[0] := ◾; jmp j p`) with `z` owned, and after the store
  (`ReuseCellFact.objectSetErased`) the covered fact `CoveredFact [] [p, z]` at the jump.
* `fieldPositions_start`, `fieldPositions_stored` and `fieldPositions_stored_perm`: three fields,
  the stores at the indices `2` then `0` and the field `1` kept; after the two stores
  (`FieldPositions.set`) the fields are, up to order, the stored values and the kept value
  (`FieldPositions.perm`).

The reset block with a reuse body (`countedCoveredResetReuseJoinRecursive`): the join point
`maskedJoin`, `jp j t f := (jp r w := return w; cases f of | 0 => oset t[0] := z; jmp r t |
1 => let a := B z; jmp r a)`, before the switch `maskedSwitch`, `let c := isShared p; cases c of |
0 => jmp j p c | 1 => inc z; dec p; jmp j ◾ c`, where `z` reads the field `0` of `p`. With no other
owned local:

* `resetSwitchOf?_maskedSwitch`, `maskedJoin_value`, `maskedJoin_params`, `resetArmsTyped_maskedSwitch`
  and `maskedSwitch_declarationType`: the parse `maskedReset` (origin `p`, check `c`, no projection,
  the masked local `z`), the body and parameters of the declaration, and the types of the arms.
* `maskedReset_releasedFresh`, `maskedReset_checkReleased`, `maskedReset_checkFresh`,
  `maskedReset_tokenFresh` and `maskedReset_flagFresh`: the name premises of the reset switch.
* `reuseSwitchOf?_maskedAlternatives`, `maskedReuse_target`, `maskedReuseJoin_params`,
  `maskedReuse_reference`, `maskedReuse_room`, `maskedReuse_fits` and `maskedReuse_consumedArgs`: the
  parse `maskedReuse` of the reuse switch, its target `r` with the one parameter `w`, and its
  allocation `B z` from the consumed local `z`.
* `maskedContext_flagType` and `maskedContext_consumedTypes`: a context that types `f` as a byte and
  `z` as an object.
* `maskedReuse_slowReorder`, `maskedReuse_allocFresh`, `maskedReuse_keptPairs`,
  `maskedReuse_storedPositions`, `maskedReuse_fastReorder` and `maskedReuse_zFresh`: the slow arm
  consumes `z`, the fast arm stores `z` at the index `0` of the one field and keeps none, and no
  local is left.
* `twoCellProjected_maskedEntry`: the entry fact of the block at `twoCellProjected`.

Each instance is one block or one state; `countedCoveredResetJoinRecursive` and
`countedCoveredResetReuseJoinRecursive` hold for every program, block, frame, list of owned locals
and state.
-/

namespace CertiLeanTest.Heap.ResetJoin

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.CompCert.V318.Concrete.Runtime (CoveredFact FieldPositions ResetCellFact
  ResetPositions ResetSplit ReuseCellFact reuseArmFact reuseArmFact_objectSet reuseArmFact_select
  reuseArmFact_setTag)
open CertiLeanTest.Ownership.Invariant
open CertiLeanTest.Ownership.ReuseRun (twoCell_read_p joinId checkId tokenId flagId tokenParam
  flagParam boolInfo)
open CertiLeanTest.Heap.ResetCell (fastArm twoCell_coveredFact twoCell_heap_zero
  twoCellProjected twoCell_resetCellFact)

/-- `return r` with `r = _uniq.3`, the code after `del t`. -/
def blockRest : Code .impure := .return (uniqFVarId 3)

/-- The join point `j t f := del t; return r`. -/
def blockJoin : FunDecl .impure :=
  .mk joinId `j #[tokenParam, flagParam] (.const `obj []) (.del tokenId blockRest)

/-- `let c := isShared p; cases c of | 0 => fastArm | 1 => dec p; jmp j ◾ c`. -/
def blockSwitch : Code .impure :=
  .let (.mk checkId `c (.const `UInt8 []) (.isShared (uniqFVarId 1)))
    (.cases (.mk ``Bool (.const `obj []) checkId
      #[.ctorAlt (boolInfo 0) fastArm,
        .ctorAlt (boolInfo 1)
          (.dec (uniqFVarId 1) 1 true false none (.jmp joinId #[.erased, .fvar checkId]))]))

/-- The reset switch of `blockSwitch`: origin `p`, check `c`, the projection `[(z, 0)]` and no
masked local. -/
def blockReset : ResetSwitch :=
  { token := tokenId, flag := flagId, check := checkId, origin := uniqFVarId 1,
    released := [(uniqFVarId 2, 0)], masked := [] }

/-- `resetSwitchOf?` parses `blockSwitch` before `blockJoin` as `blockReset`. -/
theorem resetSwitchOf?_blockSwitch : resetSwitchOf? 2 blockJoin blockSwitch = some blockReset := by
  rfl

/-- The body of `blockJoin` is `del t; return r`. -/
theorem blockJoin_value : blockJoin.value = .del tokenParam.fvarId blockRest := rfl

/-- The parameters of `blockJoin` are `t` and `f`. -/
theorem blockJoin_params : blockJoin.params.toList = [tokenParam, flagParam] := rfl

/-- The projected local `z` of the fast arm of `blockSwitch` has an object type. -/
theorem resetArmsTyped_blockSwitch : resetArmsTyped blockSwitch = true := by
  decide

/-- The local `c` that `blockSwitch` binds is a byte. -/
theorem blockSwitch_declarationType {declaration : LetDecl .impure} {rest : Code .impure}
    (shape : blockSwitch = .let declaration rest) : declaration.type = ImpureType.uint8 := by
  cases shape
  rfl

/-- `z` differs from `p`, the only local of `masked ++ p :: []`. -/
theorem blockReset_releasedFresh :
    ∀ pair ∈ blockReset.released, blockReset.origin.name ≠ pair.1.name ∧
      ∀ other ∈ blockReset.masked ++ blockReset.origin :: ([] : List FVarId),
        other.name ≠ pair.1.name := by
  decide

/-- No local of `masked ++ []` is `c`. -/
theorem blockReset_checkFresh :
    ∀ other ∈ blockReset.masked ++ ([] : List FVarId), other.name ≠ blockReset.check.name := by
  decide

/-- `t` differs from `p`. -/
theorem blockReset_tokenFresh :
    ∀ other ∈ blockReset.masked ++ blockReset.origin :: ([] : List FVarId),
      other.name ≠ tokenParam.fvarId.name := by
  decide

/-- `f` differs from `p`. -/
theorem blockReset_flagFresh :
    ∀ other ∈ blockReset.masked ++ blockReset.origin :: ([] : List FVarId),
      other.name ≠ flagParam.fvarId.name := by
  decide

/-- `t` and `f` differ. -/
theorem blockJoin_distinct : tokenParam.fvarId.name ≠ flagParam.fvarId.name := by
  decide

/-- `return r` emits no join point. -/
theorem blockRest_joins (directContext : EmitC.Direct.Context) :
    EmitC.Direct.emitJoinPoints directContext blockRest = .ok [] := by
  simp [blockRest, EmitC.Direct.emitJoinPoints, Pure.pure, Except.pure]

/-- **The entry fact at `twoCell`.** The covered fact with the owned local `p`, and the split of
the field `.heap 1` of `outerCell` into the projection `(z, 0)` and no masked local. -/
theorem twoCell_blockEntry :
    CoveredFact [] (blockReset.origin :: []) twoCell ∧
      ResetSplit blockReset.origin blockReset.released blockReset.masked twoCell :=
  ⟨twoCell_coveredFact,
    ⟨0, outerCell, [.heap 1], [], [], twoCell_read_p, twoCell_heap_zero, rfl, List.Perm.refl _⟩⟩

/-- After `let z := oproj[0] p`, the field `.heap 1` of `outerCell` is the value of the masked
local `z`: the masked local reads the field at the index `0`, the one position of the fields. -/
theorem twoCellProjected_resetPositions :
    ResetPositions (uniqFVarId 1) [] [uniqFVarId 2] [0] twoCellProjected := by
  refine ⟨0, outerCell, [.heap 1], [], [], ?_, twoCell_heap_zero, rfl, ?_, List.Perm.refl _⟩
  · rw [twoCellProjected, State.read_write_of_name_ne _ _ _ _ (by decide)]
    exact twoCell_read_p
  · simp [twoCellProjected, State.read_write]

/-- The split of `twoCellProjected_resetPositions` (`ResetSplit.of_positions`). -/
theorem twoCellProjected_resetSplit :
    ResetSplit (uniqFVarId 1) [] [uniqFVarId 2] twoCellProjected :=
  ResetSplit.of_positions twoCellProjected_resetPositions

/-- **`FieldPositions.of_reads` at `twoCellProjected`.** The masked local `z` reads the field at
the index `0`, which no store changes: the positions before the first store of an arm that
keeps `z` in place. -/
theorem twoCellProjected_fieldPositions :
    FieldPositions [Value.heap 1] [] [] [0] [] ([uniqFVarId 2].filterMap twoCellProjected.read) :=
  CompCert.V318.Concrete.Runtime.FieldPositions.of_reads
    (by simp [twoCellProjected, State.read_write]) (List.Perm.refl _)


/-- **`ResetCellFact.toCoveredFact` at `twoCell`.** With its one field `.heap 1` pending and no
local moved, the reuse cell 0 gives back the covered fact `CoveredFact [] [p]`: the converse of
`twoCell_resetCellFact`. -/
theorem twoCell_toCoveredFact : CoveredFact [] [uniqFVarId 1] twoCell :=
  CompCert.V318.Concrete.Runtime.ResetCellFact.toCoveredFact (owned := [uniqFVarId 1])
    (moved := []) (children := [.heap 1]) twoCell_resetCellFact twoCell_heap_zero rfl
    (List.Perm.refl _) fun value member => by
      cases List.mem_singleton.mp member
      show (twoCell.heap 1).isSome
      decide

/-- `p` still reads the reuse cell 0 after `let z := oproj[0] p`. -/
theorem twoCellProjected_read_p : twoCellProjected.read (uniqFVarId 1) = some (.heap 0) := by
  rw [twoCellProjected, State.read_write_of_name_ne _ _ _ _ (by decide)]
  exact twoCell_read_p

/-- `z` reads the field `.heap 1` of the reuse cell. -/
theorem twoCellProjected_read_z : twoCellProjected.read (uniqFVarId 2) = some (.heap 1) := by
  rw [twoCellProjected, State.read_write]
  simp

/-- The covered fact `CoveredFact [] [p]` after `let z := oproj[0] p`. -/
theorem twoCellProjected_coveredFact : CoveredFact [] [uniqFVarId 1] twoCellProjected :=
  ⟨twoCell_coveredFact.1.write fun other member => by
      rw [List.mem_singleton.mp member]
      decide,
    twoCell_coveredFact.2.1.write _ _, twoCell_coveredFact.2.2.write _ _⟩

/-- The fast-arm fact at `twoCellProjected` with the field kept by `z`: `p` and `z` are owned and
no field is pending (`ResetCellFact.ofCoveredFact`, then `ResetCellFact.perm`). -/
theorem twoCellProjected_keptCellFact :
    ResetCellFact [] [uniqFVarId 1, uniqFVarId 2] 0 [] twoCellProjected :=
  (ResetCellFact.ofCoveredFact (owned := []) (kept := [uniqFVarId 2]) (cell := 0)
    (dropped := []) (fields := [.heap 1]) twoCellProjected_coveredFact twoCellProjected_read_p
    twoCell_heap_zero rfl rfl
    (List.Perm.of_eq (by
      rw [List.nil_append, List.filterMap_cons_some twoCellProjected_read_z,
        List.filterMap_nil]))).perm
    ((List.Perm.swap (uniqFVarId 1) (uniqFVarId 2) []).filterMap _)

/-- `twoCellProjected` after `oset p[0] := z`. -/
def twoCellStored : Runtime.State :=
  twoCellProjected.replaceObject 0 (outerCell.withObjectField 0 (.heap 1))

/-- **`ResetCellFact.objectSet` at `twoCellProjected`.** The store `oset p[0] := z` into the reuse
cell moves the value `.heap 1` of `z` to the pending values. -/
theorem twoCellStored_resetCellFact :
    ResetCellFact [] [uniqFVarId 1] 0 [.heap 1] twoCellStored :=
  twoCellProjected_keptCellFact.objectSet (index := 0) (value := .heap 1) twoCellProjected_read_p
    twoCellProjected_read_z (.constructor twoCell_heap_zero rfl (by decide) trivial)

/-- The stores `oset p[0] := z; jmp j p` of a fast arm of a reuse switch on `p`. -/
def reuseStores : Code .impure :=
  .oset (uniqFVarId 1) 0 (.fvar (uniqFVarId 2)) (.jmp joinId #[.fvar (uniqFVarId 1)])

/-- **`ReuseCellFact` at `twoCellProjected`.** Before the stores `reuseStores`, the field of the
reuse cell at the index `0` is still to be stored from `z`, and no field is kept or pending. -/
theorem twoCellProjected_reuseCellFact :
    ReuseCellFact [] [] [] [] (uniqFVarId 1) 0 reuseStores twoCellProjected :=
  ⟨2, [(0, .fvar (uniqFVarId 2))], joinId, [], [.heap 1], [], rfl, twoCellProjected_read_p,
    ⟨outerCell, [], [], twoCell_heap_zero, rfl⟩, ⟨by decide, rfl, rfl⟩,
    twoCellProjected_keptCellFact, fun _ member => by simp at member⟩

/-- The constructor of the allocation in `reuseAlternatives`. -/
def reuseCtor : CtorInfo := { name := `B, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- The allocation `let a := B z` of the slow arm in `reuseAlternatives`. -/
def slowAllocation : LetDecl .impure :=
  { fvarId := ⟨`a⟩, binderName := `a, type := .const `obj []
    value := .ctor reuseCtor #[.fvar (uniqFVarId 2)] }

/-- The alternatives of a reuse switch on `p`: the fast arm `reuseStores` and the slow arm
`let a := B z; jmp j a`. -/
def reuseAlternatives : List (Alt .impure) :=
  [.ctorAlt { name := `A, cidx := 0, size := 1, usize := 0, ssize := 0 } reuseStores,
    .ctorAlt reuseCtor (.let slowAllocation (.jmp joinId #[.fvar ⟨`a⟩]))]

/-- **`reuseArmFact_select` at `twoCellProjected`.** The tag `0` selects the fast arm
`reuseStores` of the reuse switch that `reuseSwitchOf?` reads from `reuseAlternatives`, whose
fast fact holds at every rest that parses as its stores. -/
theorem twoCellProjected_selectFast :
    reuseArmFact (ReuseCellFact [] [] [] [] (uniqFVarId 1) 0) (fun _ _ => False) reuseStores
      twoCellProjected :=
  reuseArmFact_select (fuel := 2) (tag := 0) (alternatives := reuseAlternatives)
    (rsw :=
      { tag? := none, stores := [(0, .fvar (uniqFVarId 2))], alloc := slowAllocation,
        info := reuseCtor, args := [.fvar (uniqFVarId 2)], scalars := [], target := joinId })
    rfl
    (fun _ _ parsed => ⟨2, [(0, .fvar (uniqFVarId 2))], joinId, [], [.heap 1], [], parsed,
      twoCellProjected_read_p, ⟨outerCell, [], [], twoCell_heap_zero, rfl⟩, ⟨by decide, rfl, rfl⟩,
      twoCellProjected_keptCellFact, fun _ member => by simp at member⟩)
    (fun impossible => nomatch impossible) rfl

/-- **`ReuseCellFact.objectSet` at `twoCellProjected`.** The store `oset p[0] := z` leaves the jump
`jmp j p`, with the value `.heap 1` of `z` pending. -/
theorem twoCellStored_reuseCellFact :
    ReuseCellFact [] [] [] [] (uniqFVarId 1) 0 (.jmp joinId #[.fvar (uniqFVarId 1)])
      twoCellStored :=
  twoCellProjected_reuseCellFact.objectSet twoCellProjected_read_z
    (.constructor twoCell_heap_zero rfl (by decide) trivial)

/-- **The end of the fast arm after the store.** At the jump `jmp j p`, the field `.heap 1` of the
stored cell is the pending value, so `ReuseCellFact.toCoveredFact` gives back
`CoveredFact [] [p]`. -/
theorem twoCellStored_coveredFact : CoveredFact [] [uniqFVarId 1] twoCellStored :=
  twoCellStored_reuseCellFact.toCoveredFact

/-- `twoCellStored` after `setTag p 1`. -/
def twoCellTagged : Runtime.State :=
  twoCellStored.replaceObject 0 ((outerCell.withObjectField 0 (.heap 1)).withTag 1)

/-- **`ResetCellFact.setTag` at `twoCellStored`.** The step `setTag p 1` keeps the fast-arm fact
with the pending value `.heap 1`. -/
theorem twoCellTagged_resetCellFact :
    ResetCellFact [] [uniqFVarId 1] 0 [.heap 1] twoCellTagged :=
  twoCellStored_resetCellFact.setTag
    (.constructor
      (Heap.insert_self twoCellProjected.heap 0 (outerCell.withObjectField 0 (.heap 1))) rfl)

/-- **`ReuseCellFact.setTag` at `twoCellStored`.** The step `setTag p 1` keeps the fact at the jump
`jmp j p`. -/
theorem twoCellTagged_reuseCellFact :
    ReuseCellFact [] [] [] [] (uniqFVarId 1) 0 (.jmp joinId #[.fvar (uniqFVarId 1)])
      twoCellTagged :=
  twoCellStored_reuseCellFact.setTag
    (.constructor
      (Heap.insert_self twoCellProjected.heap 0 (outerCell.withObjectField 0 (.heap 1))) rfl)

/-- **`reuseArmFact_objectSet` at `twoCellProjected`.** The arm fact of a reuse switch at the
stores `reuseStores`, for the slow fact `fun _ _ => False`, gives the arm fact at the jump
`jmp j p` after the store `oset p[0] := z` (`ReuseCellsFact.reuseArmFact`). -/
theorem twoCellStored_reuseArmFact :
    reuseArmFact (ReuseCellFact [] [] [] [] (uniqFVarId 1) 0) (fun _ _ => False)
      (.jmp joinId #[.fvar (uniqFVarId 1)]) twoCellStored :=
  reuseArmFact_objectSet twoCellProjected_reuseCellFact.reuseArmFact twoCellProjected_read_p
    twoCellProjected_read_z (fun _ member => absurd member List.not_mem_nil)
    (.constructor twoCell_heap_zero rfl (by decide) trivial)

/-- **`reuseArmFact_setTag` at `twoCellStored`.** The arm fact at `setTag p 1; jmp j p` gives the
arm fact at the jump after the tag is set. -/
theorem twoCellTagged_reuseArmFact :
    reuseArmFact (ReuseCellFact [] [] [] [] (uniqFVarId 1) 0) (fun _ _ => False)
      (.jmp joinId #[.fvar (uniqFVarId 1)]) twoCellTagged :=
  reuseArmFact_setTag (tag := 1) (code := .jmp joinId #[.fvar (uniqFVarId 1)])
    (source := twoCellStored) twoCellStored_reuseCellFact twoCellProjected_read_p
    (.constructor
      (Heap.insert_self twoCellProjected.heap 0 (outerCell.withObjectField 0 (.heap 1))) rfl)

/-- `twoCellProjected` after `oset p[0] := ◾`. -/
def twoCellErased : Runtime.State :=
  twoCellProjected.replaceObject 0 (outerCell.withObjectField 0 .erased)

/-- **The store of the erased value at `twoCellProjected`.** The store `oset p[0] := ◾` into the
reuse cell keeps `p` and `z` owned and makes the erased value pending. -/
theorem twoCellErased_resetCellFact :
    ResetCellFact [] [uniqFVarId 1, uniqFVarId 2] 0 [.erased] twoCellErased :=
  (twoCellProjected_keptCellFact.pendTagged 0).storeField (index := 0) (value := .erased)
    (.constructor twoCell_heap_zero rfl (by decide) trivial)

/-- The stores `oset p[0] := ◾; jmp j p` of a fast arm of a reuse switch on `p`. -/
def erasedStores : Code .impure :=
  .oset (uniqFVarId 1) 0 .erased (.jmp joinId #[.fvar (uniqFVarId 1)])

/-- **`ReuseCellFact` before the erased store.** Before the stores `erasedStores` at
`twoCellProjected`, the field at the index `0` is still to be stored and `z` stays owned. -/
theorem twoCellProjected_erasedReuseCellFact :
    ReuseCellFact [] [uniqFVarId 2] [] [] (uniqFVarId 1) 0 erasedStores twoCellProjected :=
  ⟨2, [(0, .erased)], joinId, [], [.heap 1], [], rfl, twoCellProjected_read_p,
    ⟨outerCell, [], [], twoCell_heap_zero, rfl⟩, ⟨by decide, rfl, rfl⟩,
    twoCellProjected_keptCellFact, fun _ member => by simp at member⟩

/-- **`ReuseCellFact.objectSetErased`, then `ReuseCellFact.toCoveredFact`.** After the store
`oset p[0] := ◾`, the jump `jmp j p` gives the covered fact with `p` and `z` owned at
`twoCellErased`: the cell holds the erased value, and `z` owns the object `1`. -/
theorem twoCellErased_coveredFact : CoveredFact [] [uniqFVarId 1, uniqFVarId 2] twoCellErased :=
  (twoCellProjected_erasedReuseCellFact.objectSetErased
    (.constructor twoCell_heap_zero rfl (by decide) trivial)).toCoveredFact

/-- **`FieldPositions` before the stores.** The fields `[10, 11, 12]`, the stores at the indices
`2` then `0`, none made, and the field `1` (the value `11`) kept. -/
theorem fieldPositions_start : FieldPositions ([10, 11, 12] : List Nat) [2, 0] [] [1] [] [11] :=
  ⟨by decide, by decide, by decide⟩

/-- **`FieldPositions.set` twice.** The stores of `22` at the index `2` and of `20` at the index
`0`. -/
theorem fieldPositions_stored :
    FieldPositions ((([10, 11, 12] : List Nat).set 2 22).set 0 20) [] [0, 2] [1] [20, 22] [11] :=
  (fieldPositions_start.set (value := 22)).set (value := 20)

/-- **`FieldPositions.perm` after the stores.** The fields `[20, 11, 22]` are, up to order, the
stored values `[20, 22]` followed by the kept value `11`. -/
theorem fieldPositions_stored_perm :
    ((([10, 11, 12] : List Nat).set 2 22).set 0 20).Perm ([20, 22] ++ [11]) :=
  fieldPositions_stored.perm

/-- The parameter `w` of the reuse join point `r`. -/
def reuseParam : Param .impure :=
  { fvarId := ⟨`w⟩, binderName := `w, type := .const `obj [], borrow := false }

/-- The reuse join point `r w := return w`. -/
def maskedReuseJoin : FunDecl .impure :=
  .mk ⟨`r⟩ `r #[reuseParam] (.const `obj []) (.return ⟨`w⟩)

/-- The alternatives of the reuse switch on `t`: the fast arm `oset t[0] := z; jmp r t` and the
slow arm `let a := B z; jmp r a`. -/
def maskedAlternatives : List (Alt .impure) :=
  [.ctorAlt { name := `A, cidx := 0, size := 1, usize := 0, ssize := 0 }
      (.oset tokenId 0 (.fvar (uniqFVarId 2)) (.jmp ⟨`r⟩ #[.fvar tokenId])),
    .ctorAlt reuseCtor (.let slowAllocation (.jmp ⟨`r⟩ #[.fvar ⟨`a⟩]))]

/-- The join point `j t f := (jp r w := return w; cases f of maskedAlternatives)`. -/
def maskedJoin : FunDecl .impure :=
  .mk joinId `j #[tokenParam, flagParam] (.const `obj [])
    (.jp maskedReuseJoin (.cases (.mk ``Bool (.const `obj []) flagId ⟨maskedAlternatives⟩)))

/-- `let c := isShared p; cases c of | 0 => jmp j p c | 1 => inc z; dec p; jmp j ◾ c`. -/
def maskedSwitch : Code .impure :=
  .let (.mk checkId `c (.const `UInt8 []) (.isShared (uniqFVarId 1)))
    (.cases (.mk ``Bool (.const `obj []) checkId
      #[.ctorAlt (boolInfo 0) (.jmp joinId #[.fvar (uniqFVarId 1), .fvar checkId]),
        .ctorAlt (boolInfo 1)
          (.inc (uniqFVarId 2) 1 true false
            (.dec (uniqFVarId 1) 1 true false none (.jmp joinId #[.erased, .fvar checkId])))]))

/-- The reset switch of `maskedSwitch`: origin `p`, check `c`, no projection and the masked local
`z`. -/
def maskedReset : ResetSwitch :=
  { token := tokenId, flag := flagId, check := checkId, origin := uniqFVarId 1, released := [],
    masked := [uniqFVarId 2] }

/-- `resetSwitchOf?` parses `maskedSwitch` before `maskedJoin` as `maskedReset`. -/
theorem resetSwitchOf?_maskedSwitch :
    resetSwitchOf? 3 maskedJoin maskedSwitch = some maskedReset := by
  rfl

/-- The body of `maskedJoin` is the reuse join point `r` before the reuse switch on `f`. -/
theorem maskedJoin_value :
    maskedJoin.value =
      .jp maskedReuseJoin (.cases (.mk ``Bool (.const `obj []) flagParam.fvarId
        ⟨maskedAlternatives⟩)) :=
  rfl

/-- The parameters of `maskedJoin` are `t` and `f`. -/
theorem maskedJoin_params : maskedJoin.params.toList = [tokenParam, flagParam] := rfl

/-- `maskedSwitch` projects nothing, so its arms are typed. -/
theorem resetArmsTyped_maskedSwitch : resetArmsTyped maskedSwitch = true := by
  decide

/-- The local `c` that `maskedSwitch` binds is a byte. -/
theorem maskedSwitch_declarationType {declaration : LetDecl .impure} {rest : Code .impure}
    (shape : maskedSwitch = .let declaration rest) : declaration.type = ImpureType.uint8 := by
  cases shape
  rfl

/-- `maskedReset` projects nothing. -/
theorem maskedReset_releasedFresh :
    ∀ pair ∈ maskedReset.released, maskedReset.origin.name ≠ pair.1.name ∧
      ∀ other ∈ maskedReset.masked ++ maskedReset.origin :: ([] : List FVarId),
        other.name ≠ pair.1.name := by
  decide

/-- No projected local of `maskedReset` is `c`. -/
theorem maskedReset_checkReleased :
    ∀ pair ∈ maskedReset.released, pair.1.name ≠ maskedReset.check.name := by
  decide

/-- `z` is not `c`. -/
theorem maskedReset_checkFresh :
    ∀ other ∈ maskedReset.masked ++ ([] : List FVarId), other.name ≠ maskedReset.check.name := by
  decide

/-- `t` differs from `z` and `p`. -/
theorem maskedReset_tokenFresh :
    ∀ other ∈ maskedReset.masked ++ maskedReset.origin :: ([] : List FVarId),
      other.name ≠ tokenParam.fvarId.name := by
  decide

/-- `f` differs from `z` and `p`. -/
theorem maskedReset_flagFresh :
    ∀ other ∈ maskedReset.masked ++ maskedReset.origin :: ([] : List FVarId),
      other.name ≠ flagParam.fvarId.name := by
  decide

/-- The reuse switch of `maskedAlternatives`: the store of `z` at the index `0`, the allocation
`let a := B z` and the target `r`. -/
def maskedReuse : ReuseSwitch :=
  { tag? := none, stores := [(0, .fvar (uniqFVarId 2))], alloc := slowAllocation, info := reuseCtor,
    args := [.fvar (uniqFVarId 2)], scalars := [], target := ⟨`r⟩ }

/-- `reuseSwitchOf?` parses `maskedAlternatives` on the token `t` as `maskedReuse`. -/
theorem reuseSwitchOf?_maskedAlternatives :
    reuseSwitchOf? 2 tokenParam.fvarId maskedAlternatives = some maskedReuse := by
  rfl

/-- Both reuse arms jump to `r`. -/
theorem maskedReuse_target : maskedReuse.target = maskedReuseJoin.fvarId := rfl

/-- `r` has the one parameter `w`. -/
theorem maskedReuseJoin_params : maskedReuseJoin.params.toList = [reuseParam] := rfl

/-- The constructor `B` of the allocation has an object field. -/
theorem maskedReuse_reference :
    ¬(maskedReuse.info.size = 0 && maskedReuse.info.usize = 0 && maskedReuse.info.ssize = 0) := by
  decide

/-- The room `1` of the allocation at the headroom `0`. -/
theorem maskedReuse_room : 1 + 0 < 2 ^ 31 := by
  decide

/-- The allocation stores no scalar. -/
theorem maskedReuse_fits :
    ∀ y ∈ maskedReuse.scalars, CompCert.V318.Concrete.Runtime.ScalarSlotFits y.1 := by
  simp [maskedReuse]

/-- The allocation `B z` consumes `z`. -/
theorem maskedReuse_consumedArgs :
    maskedReuse.args = [uniqFVarId 2].map fun id => (.fvar id : Arg .impure) := rfl

/-- `context` with `f` typed as a byte and `z` as an object. -/
def maskedContext (context : EmitC.Direct.Context) : EmitC.Direct.Context :=
  { context with
    localType := fun id =>
      if id == flagId then some ImpureType.uint8
      else if id == uniqFVarId 2 then some (.const `obj []) else none }

/-- `f` is a byte in `maskedContext context`, for every context. -/
theorem maskedContext_flagType (context : EmitC.Direct.Context) :
    (maskedContext context).localType flagParam.fvarId = some ImpureType.uint8 := by
  simp [maskedContext, flagParam]

/-- `z` has an object type in `maskedContext context`, for every context. -/
theorem maskedContext_consumedTypes (context : EmitC.Direct.Context) :
    ∀ id ∈ [uniqFVarId 2], ∃ type, (maskedContext context).localType id = some type ∧
      EmitC.Direct.isObjectType type = true := by
  intro id member
  rw [List.mem_singleton.mp member]
  exact ⟨.const `obj [], by simp [maskedContext, flagId], by decide⟩

/-- The slow arm consumes the masked local `z` and leaves no local. -/
theorem maskedReuse_slowReorder :
    (maskedReset.masked ++ ([] : List FVarId)).Perm ([uniqFVarId 2] ++ []) :=
  List.Perm.refl _

/-- No local is left beside the allocation. -/
theorem maskedReuse_allocFresh :
    ∀ other ∈ ([] : List FVarId), other.name ≠ maskedReuse.alloc.fvarId.name := by
  simp

/-- The fast arm keeps no field. -/
theorem maskedReuse_keptPairs :
    ∀ pair ∈ ([] : List (FVarId × Nat)), pair ∈ maskedReset.masked.zip [0] := by
  simp

/-- The store at the index `0` covers the one field. -/
theorem maskedReuse_storedPositions :
    (maskedReuse.stores.map Prod.fst ++ ([] : List (FVarId × Nat)).map Prod.snd).Perm
      (List.range maskedReset.size) := by
  decide

/-- The fast arm stores `z`, the masked local, and leaves no local. -/
theorem maskedReuse_fastReorder :
    (CompCert.V318.Concrete.Runtime.reuseStoredLocals maskedReuse.stores ++
      (([] : List (FVarId × Nat)).map Prod.fst ++ [])).Perm
        (maskedReset.masked ++ ([] : List FVarId)) :=
  List.Perm.of_eq rfl

/-- No local is left beside `w`. -/
theorem maskedReuse_zFresh : ∀ other ∈ ([] : List FVarId), other.name ≠ reuseParam.fvarId.name := by
  simp

/-- **The entry fact of the masked block at `twoCellProjected`.** The covered fact with `p` owned,
the masked local `z` at the field `0` of `p`, and `z` holds no unboxed scalar. -/
theorem twoCellProjected_maskedEntry (context : EmitC.Direct.Context) :
    CoveredFact [] (maskedReset.origin :: []) twoCellProjected ∧
      ResetPositions maskedReset.origin maskedReset.released maskedReset.masked [0]
        twoCellProjected ∧
      CompCert.V318.Concrete.Runtime.ObjectLocalsBoxed (maskedContext context)
        (maskedReset.masked ++ []) twoCellProjected := by
  refine ⟨twoCellProjected_coveredFact, twoCellProjected_resetPositions, ?_⟩
  intro id scalar type member read _
  simp only [maskedReset, List.append_nil, List.mem_singleton] at member
  subst member
  rw [twoCellProjected_read_z] at read
  cases read

end CertiLeanTest.Heap.ResetJoin
