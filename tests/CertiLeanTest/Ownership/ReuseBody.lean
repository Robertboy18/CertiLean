/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.ReuseBody
import CertiLeanTest.Ownership.Check
import CertiLeanTest.Ownership.Invariant

/-!
# Instances of the reuse switch in the body of a `resetjp`

The reuse switch `cases f | false => setTag t 1; oset t[0] := y; jmp r t | true => let a := ctor
D[y]; jmp r a` (`reuseCases`), with `D` of index 1 and one object field. The counted entry state
`countedEntry` binds `t f y x` to `.heap 0`, `0`, `.heap 1` and `.heap 0`, where cell 0 holds
`oldCell`, a constructor of index 0 with one object field, and the logical entry state
`logicalEntry` binds `t f y x` to `◾`, `1`, `.heap 1` and `.heap 0`; `x` is the origin of the
token `t`, and both states have `oldCell` at 0, `leaf` at 1 and `next = 2`.

Positive instances:

* `reuseCases_switch`: `reuseSwitchOf?` reads off the switch.
* `entry_relOutside`, `entry_belowNext`: `RelOutside` and `BelowNext` outside the names of
  `t`, `f` and `a`.
* `countedEntry_cellStores`, `logicalEntry_allocation`: `CellStores` for the two stores into
  cell 0 and `Allocation` for the allocation of `a`.
* `entry_reuse_allocate`: `RelOutside.reuse_allocate` on these: the states after the switch are
  related by `RelRenamedOutside (reuseRename 0 2)`, with the reused cell 0 and the allocation
  at 2 the same object.
* `countedEntry_exec`, `logicalEntry_exec`: the fast arm in `Runtime.model` and the slow arm in
  `logicalModel`, both entering `r`.
* `entry_reuseSwitch_reuse_allocate`: `Exec.reuseSwitch_reuse_allocate` on these runs.
* `slotState_holds`, `slotState_coversExcept_token`: `Holds` for `ownedP` on `slotState` (from
  `CertiLeanTest/Ownership/Invariant.lean`), and `Holds.coversExcept_token` for the token of
  `p` in it.
* `slotState_tracks_usizeSet`, `slotState_tracks_scalarSet`: `Tracks.usizeSet` and
  `Tracks.scalarSet` for the same store into cell 0 in both copies of `slotState`.
* `slotState_sameCellStore`: `SameCellStore.usizeSet` for that store, an instance of
  `SameCellStore`.
* `slotState_slots_fresh`: `Values.slots_ne_of_next_le` for a state with the slot record of
  `let w := uproj[0] p` and the address `next` of `slotState`.
* `slotState_tracks_usizeSet_forgetSlots`: `Tracks.usizeSet_forgetSlots` for `uset p[0] := 9`
  after `let w := uproj[0] p`, where the slot record of `w` has the origin `p` that the store
  writes.

Negative instance:

* `scalarCases_switch`, `scalarCell_not_match`: `reuseSwitchOf?` accepts a switch on a constructor
  `E` with one machine-word field and no scalar store; a cell of `E`'s layout with the field `5`,
  which the fast arm keeps, is not, up to its count, the allocation of `E`, whose field is `0`.
-/

namespace CertiLeanTest.Ownership.ReuseBody

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership

/-- The token `t`. -/
def tId : FVarId := uniqFVarId 41

/-- The flag `f`. -/
def fId : FVarId := uniqFVarId 42

/-- The stored argument `y`. -/
def yId : FVarId := uniqFVarId 43

/-- The allocated variable `a`. -/
def aId : FVarId := uniqFVarId 44

/-- The target join point `r`. -/
def rId : FVarId := uniqFVarId 45

/-- The parameter `p` of `r`. -/
def pId : FVarId := uniqFVarId 46

/-- The origin `x` of the token `t`. -/
def xId : FVarId := uniqFVarId 47

/-- The constructor `D` of index 1 with one object field. -/
def ctorD : CtorInfo := ctorInfo `D 1 1

/-- The fast arm `setTag t 1; oset t[0] := y; jmp r t`. -/
def fastArm : Code .impure :=
  .setTag tId 1 (.oset tId 0 (.fvar yId) (.jmp rId #[.fvar tId]))

/-- `let a := ctor D[y]`. -/
def allocDecl : LetDecl .impure :=
  { fvarId := aId, binderName := `a, type := obj, value := .ctor ctorD #[.fvar yId] }

/-- The slow arm `let a := ctor D[y]; jmp r a`. -/
def slowArm : Code .impure := .let allocDecl (.jmp rId #[.fvar aId])

/-- `cases f | false => fastArm | true => slowArm`. -/
def reuseCases : Cases .impure := .mk ``Bool u8 fId #[falseAlt fastArm, trueAlt slowArm]

/-- `r (p : obj) := ⊥`. -/
def rDecl : FunDecl .impure :=
  .mk rId `r #[{ fvarId := pId, binderName := `p, type := obj, borrow := false }] obj
    (.unreach obj)

/-- The join points: `r`. -/
def joins : JoinEnv := JoinEnv.empty.insert rDecl

/-- `reuseSwitchOf?` reads off `reuseCases`: the tag `1`, the store of `y` at 0, the allocation
`a`, no scalar store and the target `r`. -/
theorem reuseCases_switch :
    reuseSwitchOf? 8 tId reuseCases.alts.toList =
      some (⟨some 1, [(0, .fvar yId)], allocDecl, ctorD, [.fvar yId], [], rId⟩ : ReuseSwitch) :=
  rfl

/-- An object of index 0 with no field. -/
def leaf : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- An object of index 0 with the object field `◾`. -/
def oldCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 1 }
  payload := .constructor [.tagged 0] [] []

/-- `oldCell` at 0 and `leaf` at 1. -/
def entryHeap : Heap := fun address =>
  if address = 0 then some oldCell else if address = 1 then some leaf else none

/-- The counted entry: `t f y x` bound to `.heap 0`, `0`, `.heap 1` and `.heap 0`. -/
def countedEntry : Runtime.State where
  locals := fun x =>
    if x.name = tId.name then some (.heap 0) else
    if x.name = fId.name then some (.scalar (.uint8 0)) else
    if x.name = yId.name then some (.heap 1) else
    if x.name = xId.name then some (.heap 0) else none
  heap := entryHeap
  next := 2

/-- The logical entry: `t f y x` bound to `◾`, `1`, `.heap 1` and `.heap 0`. -/
def logicalEntry : Runtime.State where
  locals := fun x =>
    if x.name = tId.name then some .erased else
    if x.name = fId.name then some (.scalar (.uint8 1)) else
    if x.name = yId.name then some (.heap 1) else
    if x.name = xId.name then some (.heap 0) else none
  heap := entryHeap
  next := 2

/-- The names of `t`, `f` and `a`. -/
def dead : List Name := [tId.name, fId.name, aId.name]

/-- The entry states are related outside `dead`. -/
theorem entry_relOutside : RelOutside dead logicalEntry countedEntry where
  objects address object hlookup := ⟨object.header.references, hlookup⟩
  read y hy := by
    simp only [dead, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [State.read, countedEntry, logicalEntry, hy.1, hy.2.1]
  next := rfl

/-- Every heap address of `logicalEntry` is below 2. -/
theorem entry_belowNext : BelowNext dead logicalEntry where
  heap address object hlookup := by
    change entryHeap address = some object at hlookup
    change address < 2
    unfold entryHeap at hlookup
    split at hlookup
    · subst_vars
      decide
    · split at hlookup
      · subst_vars
        decide
      · cases hlookup
  children address object hlookup := by
    change entryHeap address = some object at hlookup
    unfold entryHeap at hlookup
    split at hlookup
    · cases hlookup
      exact ⟨[.tagged 0], rfl, by simp [Value.Below]⟩
    · split at hlookup
      · cases hlookup
        exact ⟨[], rfl, by simp⟩
      · cases hlookup
  locals y value _ hread := by
    change logicalEntry.locals y = some value at hread
    unfold logicalEntry at hread
    simp only at hread
    split at hread
    · cases hread
      intro address h
      cases h
    · split at hread
      · cases hread
        intro address h
        cases h
      · split at hread
        · cases hread
          intro address h
          cases h
          decide
        · split at hread
          · cases hread
            intro address h
            cases h
            decide
          · cases hread

/-- The cell 0 after `setTag t 1; oset t[0] := y`. -/
def reusedCell : HeapObject := (oldCell.withTag 1).withObjectField 0 (.heap 1)

/-- The counted state after the stores of the fast arm. -/
def countedStored : Runtime.State :=
  (countedEntry.replaceObject 0 (oldCell.withTag 1)).replaceObject 0 reusedCell

/-- `setTag t 1` on `countedEntry`. -/
theorem countedEntry_setTag :
    SetTag (.heap 0) 1 countedEntry (countedEntry.replaceObject 0 (oldCell.withTag 1)) :=
  SetTag.constructor (object := oldCell) (objectFields := [.tagged 0]) (usizeFields := [])
    (scalarBytes := []) rfl rfl

/-- `oset t[0] := y` after `countedEntry_setTag`. -/
theorem countedEntry_objectSet :
    ObjectSet (.heap 0) 0 (.heap 1) (countedEntry.replaceObject 0 (oldCell.withTag 1))
      countedStored :=
  ObjectSet.constructor (object := oldCell.withTag 1) (objectFields := [.tagged 0])
    (usizeFields := []) (scalarBytes := []) rfl rfl (by decide) trivial

/-- The two stores of the fast arm into cell 0. -/
theorem countedEntry_cellStores : CellStores 0 countedEntry countedStored :=
  .setTag countedEntry_setTag (.objectSet countedEntry_objectSet (.nil _))

/-- The allocation of `a` in the logical run: `ctor D[.heap 1]` at 2. -/
def allocatedCell : HeapObject := HeapObject.initialConstructor ctorD [.heap 1]

/-- The logical state after the slow arm. -/
def logicalStored : Runtime.State :=
  (logicalEntry.allocate allocatedCell).1.write aId (.heap 2)

/-- The allocation of the slow arm is an `Allocation` outside `dead`. -/
theorem logicalEntry_allocation : Allocation dead logicalEntry logicalStored allocatedCell :=
  (Allocation.allocate dead logicalEntry allocatedCell).write (by simp [dead]) _

/-- `RelOutside.reuse_allocate` on the stores into cell 0 and the allocation at 2: the reused
cell is the allocated object. -/
theorem entry_reuse_allocate :
    RelRenamedOutside (reuseRename 0 2) dead logicalStored countedStored :=
  entry_relOutside.reuse_allocate (reused := reusedCell) entry_belowNext countedEntry_cellStores
    rfl logicalEntry_allocation
    ⟨[.heap 1], rfl, fun value hvalue address haddress => by
      simp only [List.mem_singleton] at hvalue
      subst hvalue
      cases haddress
      decide⟩
    ⟨.singleThreaded 1, rfl⟩

/-- The counted run of `reuseCases` from `countedEntry` takes the fast arm and enters `r` with
`p` bound to `.heap 0`. -/
theorem countedEntry_exec (primitives : Runtime.Primitives) :
    Exec (Runtime.model primitives) joins countedEntry (.cases reuseCases)
      (.unreachable (countedStored.write pId (.heap 0))) := by
  refine (Exec.cases_iff _ _ _ _ _).mpr
    ⟨.scalar (.uint8 0), 0, fastArm, rfl, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
  refine (Exec.setTag_iff _ _ _ _ _ _ _).mpr ⟨.heap 0, _, rfl, countedEntry_setTag, ?_⟩
  refine (Exec.objectSet_iff _ _ _ _ _ _ _ _).mpr
    ⟨.heap 0, .heap 1, _, rfl, .fvar rfl, countedEntry_objectSet, ?_⟩
  exact (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨rDecl, [.heap 0], _, rfl, .cons (.fvar rfl) .nil, rfl, .unreachable⟩

/-- `ctor D[.heap 1]` on `logicalEntry` allocates `allocatedCell` at 2. -/
theorem logicalEntry_allocCtor :
    ConstructorAllocation ctorD [.heap 1] logicalEntry (logicalEntry.allocate allocatedCell).1
      (.heap 2) :=
  (ConstructorAllocation.reference_iff rfl).mpr rfl

/-- The logical run of `reuseCases` from `logicalEntry` takes the slow arm and enters `r` with
`p` bound to `.heap 2`. -/
theorem logicalEntry_exec (primitives : Runtime.Primitives) :
    Exec (logicalModel primitives) joins logicalEntry (.cases reuseCases)
      (.unreachable (logicalStored.write pId (.heap 2))) := by
  refine (Exec.cases_iff _ _ _ _ _).mpr
    ⟨.scalar (.uint8 1), 1, slowArm, rfl, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨(logicalEntry.allocate allocatedCell).1, .heap 2, ?_, ?_⟩
  · exact (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr
      ⟨[.heap 1], .cons (.fvar rfl) .nil, logicalEntry_allocCtor⟩
  · exact (Exec.jump_iff _ _ _ _ _ _).mpr
      ⟨rDecl, [.heap 2], _, rfl, .cons (.fvar rfl) .nil, rfl, .unreachable⟩

/-- `Exec.reuseSwitch_reuse_allocate` on `countedEntry_exec` and `logicalEntry_exec`. -/
theorem entry_reuseSwitch_reuse_allocate (primitives logicalPrimitives : Runtime.Primitives) :
    ∃ (stored stored' : Runtime.State) (reused allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      CellStores 0 countedEntry stored ∧ stored.heap 0 = some reused ∧
      Allocation dead logicalEntry stored' allocated ∧
      joins rId = some decl ∧ decl.params.toList = [r] ∧
      Exec (Runtime.model primitives) joins (stored.write r.fvarId (.heap 0)) decl.value
        (.unreachable (countedStored.write pId (.heap 0))) ∧
      Exec (logicalModel logicalPrimitives) joins (stored'.write r.fvarId (.heap 2)) decl.value
        (.unreachable (logicalStored.write pId (.heap 2))) ∧
      ((∃ references, allocated = reused.withReferences references) →
        RelRenamedOutside (reuseRename 0 2) dead (stored'.write r.fvarId (.heap 2))
          (stored.write r.fvarId (.heap 0))) :=
  Exec.reuseSwitch_reuse_allocate (object := oldCell) reuseCases_switch entry_relOutside
    entry_belowNext rfl rfl rfl rfl rfl (by simp [dead, allocDecl])
    (by
      intro y hy
      simp only [List.mem_singleton, Arg.fvar.injEq] at hy
      subst hy
      simp [dead, tId, fId, aId, yId, uniqFVarId])
    rfl (countedEntry_exec primitives) (logicalEntry_exec logicalPrimitives)

/-- The constructor `E` of index 1 with one machine-word field and no object field. -/
def ctorE : CtorInfo := { name := `E, cidx := 1, size := 0, usize := 1, ssize := 0 }

/-- `let a := ctor E[]`. -/
def scalarDecl : LetDecl .impure :=
  { fvarId := aId, binderName := `a, type := obj, value := .ctor ctorE #[] }

/-- `cases f | false => jmp r t | true => let a := ctor E[]; jmp r a`: no arm stores the
machine-word field. -/
def scalarCases : Cases .impure :=
  .mk ``Bool u8 fId #[falseAlt (.jmp rId #[.fvar tId]), trueAlt (.let scalarDecl (.jmp rId
    #[.fvar aId]))]

/-- `reuseSwitchOf?` reads off `scalarCases` with no scalar store, so the scalar condition of
`reuseSwitch` holds for it. -/
theorem scalarCases_switch :
    reuseSwitchOf? 8 tId scalarCases.alts.toList =
      some (⟨none, [], scalarDecl, ctorE, [], [], rId⟩ : ReuseSwitch) :=
  rfl

/-- A cell of index 1 with no object field and the machine-word field `5`. -/
def scalarCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 1, other := 0 }
  payload := .constructor [] [5] []

/-- The fast arm of `scalarCases` keeps the machine-word field `5` of `scalarCell`; the
allocation of `E` in the slow arm has `0` there, so the two objects differ beyond their
counts. -/
theorem scalarCell_not_match :
    ¬ ∃ references,
      HeapObject.initialConstructor ctorE [] = scalarCell.withReferences references := by
  rintro ⟨references, h⟩
  have hpayload := congrArg HeapObject.payload h
  simp [HeapObject.initialConstructor, ctorE, scalarCell, HeapObject.withReferences] at hpayload

/-! ## Scalar stores into a cell in both runs -/

section Stores

open CertiLeanTest.Ownership.Invariant (slotCell slotState ownedP ownedP_get ownedP_values
  slotState_values_usizeProjection usizeRead)

variable {byteOrder : ByteOrder}

/-- `slotState` related to itself with the token `.heap 0`, the count of `slotCell`. -/
theorem slotState_token_entry : Entry [.heap 0] slotState slotState := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases haddress : address = 0
    · subst haddress; decide
    · simp [slotState, haddress] at hlookup
  · by_cases haddress : address = 0
    · subst haddress
      simp only [slotState, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [slotState, haddress] at hlookup
  · cases List.mem_singleton.mp hmem
    decide

/-- `Holds` for `ownedP` on `slotState` with no frame and no reuse cells. -/
theorem slotState_holds : Holds ownedP [] [] slotState slotState := by
  have htokens : tokensOf slotState ownedP ++ [] = [.heap 0] := by
    simp [ownedP, tokensOf, varTokens, slotState, State.read, Kind.tokens]
  exact Holds.of_entry (htokens ▸ slotState_token_entry) (by simp [ownedP])

/-- `Holds.coversExcept_token` for the token of `p` in `slotState_holds`. -/
theorem slotState_coversExcept_token :
    ∃ others : List Runtime.Value,
      (tokensOf slotState ownedP ++ []).Perm (.heap 0 :: others) ∧
        slotState.CoversExcept [] (.heap 0 :: others) [] ∧
        ∃ object, slotState.heap 0 = some object :=
  slotState_holds.coversExcept_token ownedP_get rfl
    (by simp [slotState, State.read])

/-- `uset p[0] := 9` in both copies of `slotState`: `Tracks.usizeSet` keeps `Tracks` for
`ownedP`, which has no slot record. -/
theorem slotState_tracks_usizeSet :
    Tracks byteOrder ownedP [] [] (slotState.replaceObject 0 (slotCell.withUSizeField 0 9))
      (slotState.replaceObject 0 (slotCell.withUSizeField 0 9)) := by
  have hset : USizeSet (.heap 0) 0 (.scalar (.usize 9)) slotState
      (slotState.replaceObject 0 (slotCell.withUSizeField 0 9)) :=
    .constructor (object := slotCell) (by simp [slotState]) rfl (Nat.le_refl 0) (by decide)
  exact (⟨slotState_holds, ownedP_values slotState slotState⟩ :
      Tracks byteOrder ownedP [] [] slotState slotState).usizeSet hset hset
    (fun entry hmem _ _ hslot => by
      simp only [ownedP, List.mem_singleton] at hmem
      subst hmem
      cases hslot)

/-- `uset p[0] := 9` in both copies of `slotState` is a `SameCellStore` at cell 0
(`SameCellStore.usizeSet`). -/
theorem slotState_sameCellStore :
    SameCellStore 0 slotState slotState (slotState.replaceObject 0 (slotCell.withUSizeField 0 9))
      (slotState.replaceObject 0 (slotCell.withUSizeField 0 9)) := by
  have hset : USizeSet (.heap 0) 0 (.scalar (.usize 9)) slotState
      (slotState.replaceObject 0 (slotCell.withUSizeField 0 9)) :=
    .constructor (object := slotCell) (by simp [slotState]) rfl (Nat.le_refl 0) (by decide)
  exact SameCellStore.usizeSet slotState_holds.rel hset hset

/-- `sset p[1, 0] : UInt8 := 3` in both copies of `slotState`, in every byte order:
`Tracks.scalarSet` keeps `Tracks` for `ownedP`. -/
theorem slotState_tracks_scalarSet :
    Tracks byteOrder ownedP [] [] (slotState.replaceObject 0 (slotCell.withScalarBytes 0 [3]))
      (slotState.replaceObject 0 (slotCell.withScalarBytes 0 [3])) := by
  have hset : ScalarSet byteOrder (.heap 0) 1 0 (.scalar (.uint8 3)) (.const `UInt8 [])
      slotState (slotState.replaceObject 0 (slotCell.withScalarBytes 0 [3])) :=
    .constructor (object := slotCell) (by simp [slotState]) rfl rfl rfl
      (by cases byteOrder <;> decide) (by decide)
  exact (⟨slotState_holds, ownedP_values slotState slotState⟩ :
      Tracks byteOrder ownedP [] [] slotState slotState).scalarSet hset hset
    (fun entry hmem _ _ hslot => by
      simp only [ownedP, List.mem_singleton] at hmem
      subst hmem
      cases hslot)

open CertiLean.EndToEnd in
/-- After `let w := uproj[0] p` from `ownedP` on `slotState` (`slotState_values_usizeProjection`),
where `w` is recorded as the slot `usize 0` of `p`: `Values.slots_ne_of_next_le` gives that no slot
origin reads the address `next`, that of a fresh allocation. -/
theorem slotState_slots_fresh (ctx : CertiLean.Source.Ownership.Ctx) :
    ∃ state', CertiLean.Source.Ownership.letValue ctx ownedP usizeRead = .ok state' ∧
      state'.get? (uniqFVarId 3) =
        some { kind := .scalar, slot? := some (uniqFVarId 1, .usize 0) } ∧
      ∀ entry ∈ state', ∀ origin slot, entry.2.slot? = some (origin, slot) →
        (slotState.write (uniqFVarId 3) (.scalar (.usize 7))).read origin ≠
          some (.heap (slotState.write (uniqFVarId 3) (.scalar (.usize 7))).next) := by
  obtain ⟨state', hlet, hget, hvalues⟩ :=
    slotState_values_usizeProjection (byteOrder := .little) ctx
  have hstate : state' =
      [(uniqFVarId 3, { kind := .scalar, slot? := some (uniqFVarId 1, .usize 0) }),
        (uniqFVarId 1, { kind := .owned 1 })] := (Except.ok.inj (hlet.symm.trans rfl))
  subst hstate
  refine ⟨_, hlet, hget, hvalues.slots_ne_of_next_le (fun entry hmem _ => ?_) (Nat.le_refl _)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> simp [slotState, State.read, State.write, uniqFVarId]

open CertiLean.EndToEnd in
/-- `uset p[0] := 9` after `let w := uproj[0] p` from `ownedP` on `slotState`: `w` is recorded as
the slot `usize 0` of `p`, whose cell the store writes, so `Tracks.usizeSet` does not apply, and
`Tracks.usizeSet_forgetSlots` keeps `Tracks` for the state with the slot records forgotten. -/
theorem slotState_tracks_usizeSet_forgetSlots (ctx : CertiLean.Source.Ownership.Ctx) :
    ∃ state', CertiLean.Source.Ownership.letValue ctx ownedP usizeRead = .ok state' ∧
      state'.get? (uniqFVarId 3) =
        some { kind := .scalar, slot? := some (uniqFVarId 1, .usize 0) } ∧
      Tracks .little state'.forgetSlots [] []
        ((slotState.write (uniqFVarId 3) (.scalar (.usize 7))).replaceObject 0
          (slotCell.withUSizeField 0 9))
        ((slotState.write (uniqFVarId 3) (.scalar (.usize 7))).replaceObject 0
          (slotCell.withUSizeField 0 9)) := by
  obtain ⟨state', hlet, hget, hvalues⟩ :=
    slotState_values_usizeProjection (byteOrder := .little) ctx
  have hstate : state' =
      [(uniqFVarId 3, { kind := .scalar, slot? := some (uniqFVarId 1, .usize 0) }),
        (uniqFVarId 1, { kind := .owned 1 })] := (Except.ok.inj (hlet.symm.trans rfl))
  subst hstate
  have hholds := slotState_holds.push (x := uniqFVarId 3)
    (var := { kind := .scalar, slot? := some (uniqFVarId 1, .usize 0) })
    (by simp [ownedP, uniqFVarId]) rfl (.scalar (.usize 7))
  have hset : USizeSet (.heap 0) 0 (.scalar (.usize 9))
      (slotState.write (uniqFVarId 3) (.scalar (.usize 7)))
      ((slotState.write (uniqFVarId 3) (.scalar (.usize 7))).replaceObject 0
        (slotCell.withUSizeField 0 9)) :=
    .constructor (object := slotCell) (by simp [slotState, State.write]) rfl (Nat.le_refl 0)
      (by decide)
  exact ⟨_, hlet, hget, (⟨hholds, hvalues⟩ : Tracks .little _ [] [] _ _).usizeSet_forgetSlots
    hset hset⟩

end Stores

end CertiLeanTest.Ownership.ReuseBody
