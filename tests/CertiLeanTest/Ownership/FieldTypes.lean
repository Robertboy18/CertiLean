/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Ownership.FieldTypes

/-!
# An instance of the field types of the heap

A type `P` with one constructor `P.mk` (tag 0) of one object field of type `S` (and one word
field and one scalar byte), and `S` with one
constructor `S.mk` (tag 0) without fields (`pairLayouts`, `pairFields`). `pairState` is the empty
state after the allocation of `P.mk S.mk` at address 0. Each theorem below is one instance of a
general theorem of `CertiLean.Contract.Ownership.FieldTypes`, with its premises:

* `pair_allocation`: `HeapTyped.constructorAllocation` at the empty typing gives a typing of
  `pairState` at which the cell is of `DeepAt` at `P`.
* `pair_projection`: `DeepAt.objectProjection` at the field 0 of the cell, whose projection reads
  `.tagged 0`, a value of `DeepAt` at `S`.
* `pair_objectSet`: `HeapTyped.objectSet` at the store of `.tagged 0` into that field.
* `pair_kept`: `HeapTyped.kept` and `DeepAt.kept` at the write of a variable.
* `pair_writeProjection`: `DeepsHold.writeProjection` at `let y := oproj[0] x` where `x` reads the
  cell, under every primitives and every calls.
  `proj_field`: its field premise. `pair_writeProjectionAbove`: `DeepsAbove.writeProjection` at
  the same `let`, above a base typing that types the cell `P` (the typing of `proj_deepsHold`).
* `pair_writeCall`: `DeepsAbove.writeCallTyped` at `let y := f x` (`callLet`) under calls that keep
  the state and return `.tagged 0` (`constCall`), above the same base typing. `constCall_typed`:
  those calls have the contract `CallTyped` at every function (arguments `P`, result `S`);
  `pair_callTyped`: the check `callTyped` at that `let` (and its rejection at a wrong type of `x`).
* `pair_storeBack`: `DeepsHold.objectSet` at `oset x[0] := y` after it; `pair_storeErased`:
  `DeepsHold.objectSetDeep` at the store of the erased value into `x[0]` (`DeepAt.erased`).
* `pair_projectionTyped`: the check `projectionTyped` at that projection (and its rejection at a
  wrong type), and `DeepsHold.writeProjectionTyped` from it.
* `pair_scalarStores`: `DeepsHold.kept` at a word store (`CellsKept.usizeSet`) and then a byte
  store (`CellsKept.scalarSet`) into the cell of `x` after it, at every byte order.
* `pair_ctorFieldsTyped`: the check `ctorFieldsTyped` at `let z := P.mk y` after the projection
  (and its rejection at a wrong type of `y`), and `DeepsHold.writeCtor` from it;
  `pair_ctorUntyped`: the same at a `z` without a type; `pair_ctorErased`: the same at `let z :=
  P.mk` of an erased argument (`DeepAt.erased`).
* `pair_projectionUntyped`: `DeepsHold.writeUntyped` at `let w := oproj[0] x` where `w` has no
  type.
* `pair_letDeepsTyped`: the check `letDeepsTyped` at the three lets above (and its rejection at a
  wrong type), and `DeepsHold.writeLet` at `let w := oproj[0] x`.
* `pair_objectSetTyped`: the check `objectSetTyped` at `oset x[0] := y` and at an erased store (and
  its rejection at a wrong type), and `DeepsHold.objectSetTyped` at the erased store.
* `allocate_twice`: `CellsKept.trans` of two allocations (`CellsKept.allocate`), at every state and
  every two objects.
* `pair_literalUntyped`: `DeepsHold.writeUntypedLet` at `let w := 7` in `projState` under the
  primitives of the source model (`prims_keepsCells`) and calls without a step, where `w` has no
  type; `prims_keepsLayouts_ofCells`: those primitives keep the layouts by
  `Primitives.KeepsCells.keepsLayouts`.
-/

namespace CertiLeanTest.Ownership.FieldTypes

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean (EvalLet)
open CertiLean.Source (CallRel ghostRC withCall)

/-- `P.mk`: tag 0, one object field, one word field and one scalar byte. -/
def pairInfo : CtorInfo := { name := `P.mk, cidx := 0, size := 1, usize := 1, ssize := 1 }

/-- `S.mk`: tag 0, no field. -/
def unitInfo : CtorInfo := { name := `S.mk, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- The constructors of `P` and `S`. -/
def pairLayouts (typeName : Name) (tag : Nat) : Option CtorInfo :=
  if typeName == `P && tag == 0 then some pairInfo
  else if typeName == `S && tag == 0 then some unitInfo else none

/-- The field 0 of `P.mk` has the type `S`. -/
def pairFields (typeName : Name) (tag index : Nat) : Option Name :=
  if typeName == `P && tag == 0 && index == 0 then some `S else none

/-- The empty state after the allocation of `P.mk S.mk` at address 0. -/
def pairState : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocateConstructor pairInfo [.tagged 0]).1

/-- `.tagged 0` is of `DeepAt` at `S` at every typing and in every state. -/
theorem unit_deepAt (typed : Address → Option Name) (state : CertiLean.Runtime.State) :
    DeepAt pairLayouts typed `S state (.tagged 0) := by
  refine ⟨⟨fun _ he => (by cases he), fun tag htag => ?_⟩, fun _ he => (by cases he)⟩
  simp only [Value.caseTag?, Option.some.injEq] at htag
  subst htag
  exact ⟨unitInfo, rfl, by simp [unitInfo, CtorInfo.isRef]⟩

/-- `HeapTyped.constructorAllocation` from the empty state at the empty typing. -/
theorem pair_allocation : ∃ typed : Address → Option Name,
    HeapTyped pairLayouts pairFields typed pairState ∧
      DeepAt pairLayouts typed `P pairState (.heap 0) := by
  obtain ⟨typed, -, hheap, hdeep⟩ := HeapTyped.constructorAllocation (layouts := pairLayouts)
    (fields := pairFields) (typed := fun _ => none) (typeName := `P) (info := pairInfo)
    (values := [.tagged 0]) (state := .empty) (fun _ _ h => by cases h)
    (rfl : [Value.tagged 0].length = pairInfo.size)
    ((ConstructorAllocation.reference_iff (by decide)).2 rfl) (rfl : pairLayouts `P 0 = _)
    (by decide) fun index fieldType value hfield hget => by
      cases index with
      | zero =>
          obtain rfl : `S = fieldType :=
            Option.some.inj ((rfl : pairFields `P pairInfo.cidx 0 = some `S).symm.trans hfield)
          obtain rfl : Value.tagged 0 = value := Option.some.inj hget
          exact unit_deepAt _ _
      | succ => simp at hget
  exact ⟨typed, hheap, hdeep⟩

/-- The cell of `pairState` at address 0 is `P.mk S.mk`. -/
theorem pairState_heap :
    pairState.heap 0 = some (HeapObject.initialConstructor pairInfo [.tagged 0]) := rfl

/-- `DeepAt.objectProjection` at the field 0 of the cell: its projection reads `.tagged 0`,
a value of `DeepAt` at `S`. -/
theorem pair_projection : ∃ typed : Address → Option Name,
    HeapTyped pairLayouts pairFields typed pairState ∧
      ObjectProjection 0 (.heap 0) pairState pairState (.tagged 0) ∧
        DeepAt pairLayouts typed `S pairState (.tagged 0) := by
  obtain ⟨typed, hheap, hdeep⟩ := pair_allocation
  have hproj : ObjectProjection 0 (.heap 0) pairState pairState (.tagged 0) :=
    .constructor pairState_heap rfl rfl
  exact ⟨typed, hheap, hproj, DeepAt.objectProjection hheap hdeep
    (by simp only [Value.caseTag?, pairState_heap]; rfl) rfl hproj⟩

/-- `HeapTyped.objectSet` at the store of `.tagged 0` into the field 0 of the cell. -/
theorem pair_objectSet : ∃ (typed : Address → Option Name) (state' : CertiLean.Runtime.State),
    ObjectSet (.heap 0) 0 (.tagged 0) pairState state' ∧
      HeapTyped pairLayouts pairFields typed state' := by
  obtain ⟨typed, hheap, hdeep⟩ := pair_allocation
  have hset : ObjectSet (.heap 0) 0 (.tagged 0) pairState _ :=
    .constructor pairState_heap rfl (by decide) trivial
  exact ⟨typed, _, hset, HeapTyped.objectSet hheap hdeep
    (by simp only [Value.caseTag?, pairState_heap]; rfl) (fun _ hfield => by
      cases hfield
      exact unit_deepAt _ _) hset⟩

/-- `HeapTyped.kept` and `DeepAt.kept` at the write of a variable, which keeps the heap. -/
theorem pair_kept (x : FVarId) : ∃ typed : Address → Option Name,
    HeapTyped pairLayouts pairFields typed (pairState.write x (.heap 0)) ∧
      DeepAt pairLayouts typed `P (pairState.write x (.heap 0)) (.heap 0) := by
  obtain ⟨typed, hheap, hdeep⟩ := pair_allocation
  have hkept : CellsKept pairState (pairState.write x (.heap 0)) :=
    ⟨LayoutsKept.ofHeap rfl (Nat.le_refl _), fun _ _ object hlookup =>
      ⟨object, hlookup, rfl, fun _ _ _ hpayload => ⟨_, _, hpayload⟩⟩⟩
  exact ⟨typed, hheap.kept hkept, hdeep.kept hkept.1⟩

/-- `x : P` and `y : S`. -/
def projTypes : List (FVarId × Name) := [(⟨`x⟩, `P), (⟨`y⟩, `S)]

/-- `let y := oproj[0] x`. -/
def projLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const `S [], value := .oproj 0 ⟨`x⟩ }

/-- `pairState` where `x` reads the cell. -/
def projState : CertiLean.Runtime.State := pairState.write ⟨`x⟩ (.heap 0)

/-- `DeepsHold` at `x : P`, `y : S` in `projState`: `x` reads the cell, `y` reads nothing. -/
theorem proj_deepsHold : DeepsHold pairLayouts pairFields projTypes projState := by
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  obtain ⟨typed, hheap, hdeep⟩ := pair_kept ⟨`x⟩
  refine ⟨typed, hheap, fun z typeName value hmem hread' => ?_⟩
  simp only [projTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hread, Option.some.injEq] at hread'
    subst hread'
    exact hdeep
  · have hnone : projState.read ⟨`y⟩ = none := by
      rw [projState, State.read_write_of_name_ne _ _ _ _ (by decide)]
      first | rfl | decide | simp [pairState, State.read]
    rw [hnone] at hread'
    cases hread'

/-- The field premise of `DeepsHold.writeProjection` at `let y := oproj[0] x` in `projState`: at
the tag of the cell that `x` reads, the field type `S` is every type of a variable of `projTypes`
with the name `y`. -/
theorem proj_field (value : Value) (tag : Nat) (hread' : projState.read ⟨`x⟩ = some value)
    (htag : value.caseTag? projState = some tag) (y : FVarId) (typeName : Name)
    (hmem : (y, typeName) ∈ projTypes) (hy : y.name = projLet.fvarId.name) :
    pairFields `P tag 0 = some typeName := by
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  rw [hread, Option.some.injEq] at hread'
  subst hread'
  obtain rfl : 0 = tag := Option.some.inj (by
    rw [← htag]; simp only [Value.caseTag?, projState]; rfl)
  simp only [projTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hy (by decide)
  · rfl

/-- `DeepsHold.writeProjection` at `let y := oproj[0] x` in `projState`, under every primitives
and every calls: the projection reads `.tagged 0`, and its write keeps `DeepsHold` at `x : P`,
`y : S`. -/
theorem pair_writeProjection (primitives : Primitives)
    (R : CallRel (ghostRC (model primitives))) :
    EvalLet (withCall (ghostRC (model primitives)) R) projState projLet.type projLet.value
        projState (.tagged 0) ∧
      DeepsHold pairLayouts pairFields projTypes (projState.write projLet.fvarId (.tagged 0)) := by
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  have hv : EvalLet (withCall (ghostRC (model primitives)) R) projState projLet.type
      projLet.value projState (.tagged 0) :=
    (EvalLet.objectProjection_iff _ _ _ _ _ _ _).2
      ⟨_, hread, (.constructor pairState_heap rfl rfl : ObjectProjection 0 (.heap 0) projState
        projState (.tagged 0))⟩
  exact ⟨hv, DeepsHold.writeProjection (base := ⟨`x⟩) (baseType := `P) rfl (by simp [projTypes])
    proj_field hv proj_deepsHold⟩

/-- `DeepsAbove.writeProjection` at a base typing that types the cell `P`: the typing of
`proj_deepsHold` is the base of its own `DeepsAbove`, and the write of `let y := oproj[0] x`
keeps `DeepsAbove` above it, under every primitives and every calls. -/
theorem pair_writeProjectionAbove (primitives : Primitives)
    (R : CallRel (ghostRC (model primitives))) : ∃ above : Address → Option Name,
      above 0 = some `P ∧ DeepsAbove pairLayouts pairFields projTypes above
        (projState.write projLet.fvarId (.tagged 0)) := by
  obtain ⟨typed, hheap, hvars⟩ := proj_deepsHold
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  exact ⟨typed, (hvars ⟨`x⟩ `P _ (by simp [projTypes]) hread).2 0 rfl,
    DeepsAbove.writeProjection (base := ⟨`x⟩) (baseType := `P) rfl (by simp [projTypes])
      proj_field (pair_writeProjection primitives R).1 ⟨typed, fun _ _ h => h, hheap, hvars⟩⟩

/-- `let y := f x`: a call of `f` at `x`, whose variable `y` has the type `S` in `projTypes`. -/
def callLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const `S [], value := .fap `f #[.fvar ⟨`x⟩] }

/-- The calls that keep the state and return `.tagged 0`. -/
def constCall (primitives : Primitives) : CallRel (ghostRC (model primitives)) :=
  fun _ _ s s' v => s' = s ∧ v = Value.tagged 0

/-- Every function takes arguments of type `P` and returns a value of type `S`. -/
def callSignature (_ : Name) : Option ((Nat → Option Name) × Name) := some (fun _ => some `P, `S)

/-- `CallTyped` at `constCall`, at every function: its result `.tagged 0` is of `DeepAt` at `S` at
every typing (`unit_deepAt`). -/
theorem constCall_typed (primitives : Primitives) (function : Name) :
    CallTyped pairLayouts pairFields (constCall primitives) function (fun _ => some `P) `S := by
  rintro values s s' v ⟨rfl, rfl⟩
  exact ⟨LayoutsKept.refl _, fun _ => rfl, fun typed hheap _ =>
    ⟨typed, fun _ _ h => h, hheap, unit_deepAt _ _⟩⟩

/-- `callTyped` accepts `let y := f x` at `x : P`, `y : S` and rejects it at `x : S`. -/
theorem pair_callTyped : callTyped pairLayouts projTypes callSignature callLet = true ∧
    callTyped pairLayouts [(⟨`x⟩, `S), (⟨`y⟩, `S)] callSignature callLet = false := by
  decide

/-- `DeepsAbove.writeCallTyped` at `let y := f x` in `projState` (`pair_callTyped`), under every
primitives and the calls of `constCall` (`constCall_typed`): the write keeps `DeepsAbove` above a
base typing that types the cell `P` (the typing of `proj_deepsHold`). -/
theorem pair_writeCall (primitives : Primitives) : ∃ above : Address → Option Name,
    above 0 = some `P ∧ DeepsAbove pairLayouts pairFields projTypes above
      (projState.write callLet.fvarId (.tagged 0)) := by
  obtain ⟨typed, hheap, hvars⟩ := proj_deepsHold
  have hread : projState.read ⟨`x⟩ = some (.heap 0) := by
    simp only [projState, State.read_write, ite_true]
  refine ⟨typed, (hvars ⟨`x⟩ `P _ (by simp [projTypes]) hread).2 0 rfl,
    DeepsAbove.writeCallTyped (primitives := primitives) (R := constCall primitives)
      (s := projState) (s' := projState) (v := Value.tagged 0) pair_callTyped.1
      (fun _ _ _ hsig => ?_) (.fullApply (.cons (.fvar (by exact hread)) .nil) ⟨rfl, rfl⟩)
      ⟨typed, fun _ _ h => h, hheap, hvars⟩⟩
  simp only [callSignature, Option.some.injEq, Prod.mk.injEq] at hsig
  obtain ⟨rfl, rfl⟩ := hsig
  exact constCall_typed primitives _

/-- `DeepsHold.objectSet` at `oset x[0] := y` after `let y := oproj[0] x`: the store of the
field back into the cell keeps `DeepsHold` at `x : P`, `y : S`, under every primitives and every
calls. -/
theorem pair_storeBack (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    ∃ state', ObjectSet (.heap 0) 0 (.tagged 0) (projState.write projLet.fvarId (.tagged 0))
      state' ∧ DeepsHold pairLayouts pairFields projTypes state' := by
  have hset : ObjectSet (.heap 0) 0 (.tagged 0) (projState.write projLet.fvarId (.tagged 0)) _ :=
    .constructor pairState_heap rfl (by decide) trivial
  have hx : (projState.write projLet.fvarId (.tagged 0)).read ⟨`x⟩ = some (.heap 0) := by
    rw [State.read_write_of_name_ne _ _ _ _ (by decide)]
    simp only [projState, State.read_write, ite_true]
  have hy : (projState.write projLet.fvarId (.tagged 0)).read ⟨`y⟩ = some (.tagged 0) := by
    simp only [projLet, State.read_write, ite_true]
  refine ⟨_, hset, DeepsHold.objectSet (typeName := `P) (by simp [projTypes]) hx hy
    (fun tag fieldType htag hfield => ?_) hset (pair_writeProjection primitives R).2⟩
  obtain rfl : 0 = tag := Option.some.inj (by rw [← htag]; simp only [Value.caseTag?]; rfl)
  obtain rfl : `S = fieldType := Option.some.inj ((rfl : pairFields `P 0 0 = some `S).symm.trans
    hfield)
  simp [projTypes]

/-- `DeepsHold.objectSetDeep` at the store of the erased value into `x[0]` in `projState` (the
field type `S` has `DeepAt.erased`): it keeps `DeepsHold` at `x : P`, `y : S`. -/
theorem pair_storeErased : ∃ state', ObjectSet (.heap 0) 0 Value.erased projState state' ∧
    DeepsHold pairLayouts pairFields projTypes state' := by
  have hset : ObjectSet (.heap 0) 0 Value.erased projState _ :=
    .constructor pairState_heap rfl (by decide) trivial
  refine ⟨_, hset, DeepsHold.objectSetDeep (x := ⟨`x⟩) (typeName := `P) (by simp [projTypes])
    (by simp only [projState, State.read_write, ite_true])
    (fun _ _ tag fieldType _ hfield => DeepAt.erased ?_) hset proj_deepsHold⟩
  unfold pairFields at hfield
  split at hfield
  · cases hfield
    decide
  · cases hfield

/-- `DeepsHold.kept` at `uset x[1] := 7` and then `sset x[2, 0] := (7 : UInt8)` after
`let y := oproj[0] x`: both stores keep `DeepsHold` at `x : P`, `y : S`, at every byte order,
under every primitives and every calls. -/
theorem pair_scalarStores (byteOrder : ByteOrder) (primitives : Primitives)
    (R : CallRel (ghostRC (model primitives))) : ∃ state' state'',
      USizeSet (.heap 0) 1 (.scalar (.usize 7)) (projState.write projLet.fvarId (.tagged 0))
        state' ∧
      ScalarSet byteOrder (.heap 0) 2 0 (.scalar (.uint8 7)) ImpureType.uint8 state' state'' ∧
        DeepsHold pairLayouts pairFields projTypes state'' := by
  let state := projState.write projLet.fvarId (.tagged 0)
  let word := (HeapObject.initialConstructor pairInfo [.tagged 0]).withUSizeField 0 7
  let state' := state.replaceObject 0 word
  have hword : USizeSet (.heap 0) 1 (.scalar (.usize 7)) state state' :=
    .constructor (show state.heap 0 = _ from pairState_heap) rfl
      (show [Value.tagged 0].length ≤ 1 by decide) (by decide)
  have hbyte : ScalarSet byteOrder (.heap 0) 2 0 (.scalar (.uint8 7)) ImpureType.uint8 state' _ :=
    .constructor (show state'.heap 0 = some word from Heap.insert_self state.heap 0 word) rfl
      rfl rfl (by cases byteOrder <;> rfl) (by decide)
  exact ⟨_, _, hword, hbyte, DeepsHold.kept (CellsKept.scalarSet hbyte) (fun _ => rfl)
    (DeepsHold.kept (CellsKept.usizeSet hword) (fun _ => rfl)
      (pair_writeProjection primitives R).2)⟩

/-- One constructor of `P` and of `S`. -/
def pairCtors (typeName : Name) : Nat := if typeName == `P || typeName == `S then 1 else 0

/-- Every constructor of `pairLayouts` has a tag below `pairCtors`. -/
theorem pair_ctors (typeName : Name) (tag : Nat) (info : CtorInfo)
    (h : pairLayouts typeName tag = some info) : tag < pairCtors typeName := by
  unfold pairLayouts at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ : typeName = `P ∧ tag = 0 := by simpa using hc
    decide
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ : typeName = `S ∧ tag = 0 := by simpa using hc
      decide
    · cases h

/-- `projectionTyped` accepts `let y := oproj[0] x` at `x : P`, `y : S` and rejects it at
`y : P`; `DeepsHold.writeProjectionTyped` gives the write of it `DeepsHold`, under every
primitives and every calls. -/
theorem pair_projectionTyped (primitives : Primitives)
    (R : CallRel (ghostRC (model primitives))) :
    projectionTyped pairCtors pairFields projTypes projLet = true ∧
      projectionTyped pairCtors pairFields [(⟨`x⟩, `P), (⟨`y⟩, `P)] projLet = false ∧
        DeepsHold pairLayouts pairFields projTypes (projState.write projLet.fvarId (.tagged 0)) :=
  have hd : projectionTyped pairCtors pairFields projTypes projLet = true := by decide
  ⟨hd, by decide, DeepsHold.writeProjectionTyped pair_ctors hd
    (pair_writeProjection primitives R).1 proj_deepsHold⟩

/-- `x : P`, `y : S` and `z : P`. -/
def ctorTypes : List (FVarId × Name) := [(⟨`x⟩, `P), (⟨`y⟩, `S), (⟨`z⟩, `P)]

/-- `let z := P.mk y`. -/
def ctorLet : LetDecl .impure :=
  { fvarId := ⟨`z⟩, binderName := `z, type := .const `P [], value := .ctor pairInfo #[.fvar ⟨`y⟩] }

/-- The state after `let y := oproj[0] x`: `x` reads the cell and `y` reads `.tagged 0`. -/
def ctorState : CertiLean.Runtime.State := projState.write projLet.fvarId (.tagged 0)

/-- `let z := P.mk y` in `ctorState` allocates `P.mk (.tagged 0)` at the next address, under every
primitives and every calls. -/
theorem ctor_evalLet (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    EvalLet (withCall (ghostRC (model primitives)) R) ctorState ctorLet.type ctorLet.value
      (ctorState.allocateConstructor pairInfo [.tagged 0]).1 (.heap ctorState.next) := by
  have hy : ctorState.read ⟨`y⟩ = some (.tagged 0) := by
    simp only [ctorState, projLet, State.read_write, ite_true]
  exact (EvalLet.constructor_iff _ _ _ _ _ _ _).2 ⟨[.tagged 0], .cons (.fvar hy) .nil,
    (ConstructorAllocation.reference_iff (info := pairInfo) (fields := [.tagged 0])
      (state := ctorState) (by decide)).2 rfl⟩

/-- `ctorState` is of `DeepsHold` at `x : P`, `y : S`, `z : P` (`z` reads nothing), under every
primitives and every calls. -/
theorem ctor_deepsHold (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    DeepsHold pairLayouts pairFields ctorTypes ctorState := by
  obtain ⟨typed, hheap, hvars⟩ := (pair_writeProjection primitives R).2
  have hz : ctorState.read ⟨`z⟩ = none := by
    rw [ctorState, State.read_write_of_name_ne _ _ _ _ (by decide), projState,
      State.read_write_of_name_ne _ _ _ _ (by decide)]
    first | rfl | decide | simp [pairState, State.read]
  refine ⟨typed, hheap, fun w typeName value hmem hread => ?_⟩
  simp only [ctorTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hvars _ _ _ (by simp [projTypes]) hread
  · exact hvars _ _ _ (by simp [projTypes]) hread
  · rw [hz] at hread
    cases hread

/-- `ctorFieldsTyped` accepts `let z := P.mk y` at `x : P`, `y : S`, `z : P` and rejects it at
`y : P`; `DeepsHold.writeCtor` gives the write of it `DeepsHold` at `x : P`, `y : S`, `z : P`
after `let y := oproj[0] x`, under every primitives and every calls. -/
theorem pair_ctorFieldsTyped (primitives : Primitives)
    (R : CallRel (ghostRC (model primitives))) :
    ctorFieldsTyped pairLayouts pairFields ctorTypes ctorLet = true ∧
      ctorFieldsTyped pairLayouts pairFields [(⟨`x⟩, `P), (⟨`y⟩, `P), (⟨`z⟩, `P)] ctorLet = false ∧
        ∃ state' value, EvalLet (withCall (ghostRC (model primitives)) R) ctorState ctorLet.type
            ctorLet.value state' value ∧
          DeepsHold pairLayouts pairFields ctorTypes (state'.write ctorLet.fvarId value) :=
  have hd : ctorFieldsTyped pairLayouts pairFields ctorTypes ctorLet = true := by decide
  ⟨hd, by decide, _, _, ctor_evalLet primitives R,
    DeepsHold.writeCtor hd (ctor_evalLet primitives R) (ctor_deepsHold primitives R)⟩

/-- `let z := P.mk` of an erased argument. -/
def erasedLet : LetDecl .impure := { ctorLet with value := .ctor pairInfo #[.erased] }

/-- `ctorFieldsTyped` accepts `let z := P.mk` of an erased argument at `x : P`, `y : S`, `z : P`
(the constructor of tag 0 of `S` has no fields, `DeepAt.erased`); `DeepsHold.writeCtor` gives the
write of it in `ctorState` `DeepsHold`, under every primitives and every calls. -/
theorem pair_ctorErased (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    ctorFieldsTyped pairLayouts pairFields ctorTypes erasedLet = true ∧
      DeepsHold pairLayouts pairFields ctorTypes
        ((ctorState.allocateConstructor pairInfo [.tagged 0]).1.write erasedLet.fvarId
          (.heap ctorState.next)) :=
  have hd : ctorFieldsTyped pairLayouts pairFields ctorTypes erasedLet = true := by decide
  ⟨hd, DeepsHold.writeCtor (R := R) hd ((EvalLet.constructor_iff _ _ _ _ _ _ _).2 ⟨[.tagged 0],
    .cons .erased .nil, (ConstructorAllocation.reference_iff (info := pairInfo)
      (fields := [.tagged 0]) (state := ctorState) (by decide)).2 rfl⟩)
    (ctor_deepsHold primitives R)⟩

/-- `ctorFieldsTyped` accepts `let z := P.mk y` at `x : P`, `y : S`, where `z` has no type;
`DeepsHold.writeCtor` gives the write of it `DeepsHold` at `x : P`, `y : S`, under every
primitives and every calls. -/
theorem pair_ctorUntyped (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    ctorFieldsTyped pairLayouts pairFields projTypes ctorLet = true ∧
      DeepsHold pairLayouts pairFields projTypes
        ((ctorState.allocateConstructor pairInfo [.tagged 0]).1.write ctorLet.fvarId
          (.heap ctorState.next)) :=
  have hd : ctorFieldsTyped pairLayouts pairFields projTypes ctorLet = true := by decide
  ⟨hd, DeepsHold.writeCtor hd (ctor_evalLet primitives R) (pair_writeProjection primitives R).2⟩

/-- `DeepsHold.writeUntyped` at `let w := oproj[0] x` in `projState` (a projection keeps the state
and reads `.tagged 0`), where `w` has no type in `x : P`, `y : S`. -/
theorem pair_projectionUntyped :
    DeepsHold pairLayouts pairFields projTypes (projState.write ⟨`w⟩ (.tagged 0)) :=
  DeepsHold.writeUntyped (by decide) (CellsKept.ofHeap rfl (Nat.le_refl _)) (fun _ => rfl)
    proj_deepsHold

/-- `let w := oproj[0] x`. -/
def untypedLet : LetDecl .impure := { projLet with fvarId := ⟨`w⟩, binderName := `w }

/-- `letDeepsTyped` accepts `let y := oproj[0] x` at `x : P`, `y : S` (`projectionTyped`),
`let z := P.mk y` at `ctorTypes` (`ctorFieldsTyped`) and `let w := oproj[0] x` with `w` untyped,
and rejects `let y := oproj[0] x` at `y : P`; `DeepsHold.writeLet` gives the write of the last
accepted one `DeepsHold`, under every primitives and every calls. -/
theorem pair_letDeepsTyped (primitives : Primitives)
    (R : CallRel (ghostRC (model primitives))) :
    letDeepsTyped pairCtors pairLayouts pairFields projTypes projLet = true ∧
      letDeepsTyped pairCtors pairLayouts pairFields ctorTypes ctorLet = true ∧
        letDeepsTyped pairCtors pairLayouts pairFields [(⟨`x⟩, `P), (⟨`y⟩, `P)] projLet = false ∧
          letDeepsTyped pairCtors pairLayouts pairFields projTypes untypedLet = true ∧
            DeepsHold pairLayouts pairFields projTypes
              (projState.write untypedLet.fvarId (.tagged 0)) :=
  have hd : letDeepsTyped pairCtors pairLayouts pairFields projTypes untypedLet = true := by
    decide
  ⟨by decide, by decide, by decide, hd,
    DeepsHold.writeLet pair_ctors hd (pair_writeProjection primitives R).1 proj_deepsHold⟩

/-- `objectSetTyped` accepts `oset x[0] := y` and the store of an erased argument into `x[0]` at
`x : P`, `y : S`, and rejects `oset x[0] := y` at `y : P`; `DeepsHold.objectSetTyped` gives the
store of the erased value into `x[0]` in `projState` `DeepsHold`, under every primitives and every
calls. -/
theorem pair_objectSetTyped (primitives : Primitives) (R : CallRel (ghostRC (model primitives))) :
    objectSetTyped pairCtors pairLayouts pairFields projTypes ⟨`x⟩ 0 (.fvar ⟨`y⟩) = true ∧
      objectSetTyped pairCtors pairLayouts pairFields projTypes ⟨`x⟩ 0 .erased = true ∧
        objectSetTyped pairCtors pairLayouts pairFields [(⟨`x⟩, `P), (⟨`y⟩, `P)] ⟨`x⟩ 0
            (.fvar ⟨`y⟩) = false ∧
          ∃ state', ObjectSet (.heap 0) 0 Value.erased projState state' ∧
            DeepsHold pairLayouts pairFields projTypes state' :=
  have hd : objectSetTyped pairCtors pairLayouts pairFields projTypes ⟨`x⟩ 0 .erased = true := by
    decide
  have hset : ObjectSet (.heap 0) 0 Value.erased projState _ :=
    .constructor pairState_heap rfl (by decide) trivial
  ⟨by decide, hd, by decide, _, hset, DeepsHold.objectSetTyped (R := R) pair_ctors hd
    (by simp only [projState, State.read_write, ite_true]) .erased hset proj_deepsHold⟩

/-- Two allocations keep the cells together: `CellsKept.trans` of two `CellsKept.allocate`, at
every state and every two objects. -/
theorem allocate_twice (state : CertiLean.Runtime.State) (object object' : HeapObject) :
    CellsKept state ((state.allocate object).1.allocate object').1 :=
  (CellsKept.allocate _ _).trans (CellsKept.allocate _ _)

/-- `let w := 7`, a `Nat` literal of `w`, which has no type in `x : P`, `y : S`. -/
def literalLet : LetDecl .impure :=
  { fvarId := ⟨`w⟩, binderName := `w, type := .const ``Nat [], value := .lit (.nat 7) }

/-- `DeepsHold.writeUntypedLet` at `let w := 7` in `projState`, under the primitives of the source
model (`prims_keepsCells`, `prims_keepsLocals`) and calls without a step: the literal evaluates
(`natLiteral_exists`), and the write of every evaluation of it keeps `DeepsHold` at `x : P`,
`y : S`. -/
theorem pair_literalUntyped :
    (∃ s' v, EvalLet (withCall (ghostRC (model CertiLean.Source.Model.prims))
      fun _ _ _ _ _ => False) projState literalLet.type literalLet.value s' v) ∧
    ∀ s' v, EvalLet (withCall (ghostRC (model CertiLean.Source.Model.prims))
      fun _ _ _ _ _ => False) projState literalLet.type literalLet.value s' v →
        DeepsHold pairLayouts pairFields projTypes (s'.write literalLet.fvarId v) :=
  ⟨let ⟨s', v, h⟩ := CertiLean.Source.Model.natLiteral_exists projState 7; ⟨s', v, .literal h⟩,
    fun _ _ hv => DeepsHold.writeUntypedLet prims_keepsCells prims_keepsLocals
      (fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim) (by decide) hv proj_deepsHold⟩

/-- The primitives of the source model keep the layouts because they keep the cells
(`Primitives.KeepsCells.keepsLayouts` of `prims_keepsCells`). -/
theorem prims_keepsLayouts_ofCells : CertiLean.Source.Model.prims.KeepsLayouts :=
  prims_keepsCells.keepsLayouts

end CertiLeanTest.Ownership.FieldTypes
