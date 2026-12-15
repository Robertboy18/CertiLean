/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredResetEntry
import CertiLean.Simulation.Concrete.Heap.CoveredObjTag
import CertiLean.Simulation.Concrete.Heap.CoveredResetCalls
import CertiLean.Simulation.Concrete.Heap.ResetHeldJoin

/-!
# A reset block in the body of an enclosing reset block

Lean's reset and reuse expansion of a field update of a field, such as
`{ o with i := { o.i with a := x } }`, nests two reset blocks: the body of the join point `resetjp`
of the outer block, whose owned locals hold the fields of the outer object, resets one of them
with an inner block. On the fast arm of the outer block the outer object stays in its cell, an
open reuse cell for the inner block, and the outer token, flag and field locals keep their values
through the inner block; on the slow arm the outer flag reads `1`.

* `ResetCellsFact.cons_owned_iff`: the value of the first owned local of `ResetCellsFact` can move
  to the front of the frame and back.
* `ResetOuterFast`: what the fast arm of an enclosing reset block keeps for its reuse switch: the
  flag reads `0`, the token reads the reuse cell, whose object has the fields that the field
  locals read. `ResetOuterFast.of_reads` and `ResetOuterFast.write`: steps that keep these reads
  and that object keep it, and so do the scalar and machine-word stores (`ResetOuterFast.scalarSet`,
  `ResetOuterFast.usizeSet`, both `ResetOuterFast.replaceObject`). `ResetOuterFast.entry`: it gives
  the fast case of the entry fact of the enclosing reuse switch.
* `ResetOuterSlow`: what the slow arm of an enclosing reset block keeps: the flag reads `1` and no
  owned local holds an unboxed scalar at an object type. `ResetOuterSlow.of_reads` and
  `ResetOuterSlow.write` are its steps, `ResetOuterSlow.bind` the write of the result of a reuse
  switch, and `ResetOuterSlow.entry` gives the slow case of the entry fact of the enclosing reuse
  switch.
* `ResetFieldsShaped`: the objects of field locals match their constructor layouts when present.
  `ResetFieldsShaped.of_shapes` gives it from constructor shapes of the field locals,
  `ResetFieldsShaped.write_field` adds the read of a field of an object of the shape `fields`,
  `ResetFieldsShaped.write` and `ResetFieldsShaped.of_countErasure` are its steps, and
  `ResetFieldsShaped.shape` gives the constructor shape that the field reads of an inner reset
  block take (`ResetPositions.write_first`), with the object present by the covered fact in
  `ResetFieldsShaped.shape_of_covered`, or at the entry of an enclosing reuse switch in
  `ResetReuseEntryHeldCells.write_first`. With no unboxed scalar in the object locals of a list,
  it is a kept fact `keep` of `countedCoveredResetEntryCellsRecursive`
  (`ResetFieldsShaped.keep_boxed`), and `ResetReuseEntryHeldCells.write_first_kept` is then the
  transport of the read for `countedProjectionLetRecursive`.
* `JumpStructuralEnvironment.countedCoveredResetNestedRecursive`: a reset block at the entry fact
  `ResetReuseEntryHeldCells` of the body of an enclosing `resetjp` has a counted simulation when
  its body has one on each arm of the enclosing block, keeping `ResetOuterFast` with the enclosing
  reuse cell open, or `ResetOuterSlow`.
* `JumpStructuralEnvironment.countedCoveredResetNestedReuseRecursive`: such a block whose body is a
  reuse switch, whose `reusejp` body runs at the entry fact of the enclosing reuse switch.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ConstructorLayout ObjectShape ObjectShape.Holds)

/-- The field positions of a reset object before its field reads: when `x` holds the address of
an object that matches the constructor layout `layout`, pairs whose positions are, up to order,
those of the `layout.objectFields` object fields give `ResetPositions x pairs [] []`, for every
local, pairs and state. -/
theorem ResetPositions.of_layout {x : FVarId} {pairs : List (FVarId × Nat)}
    {state : CertiLean.Runtime.State} {cell : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {layout : ConstructorLayout}
    (read : state.read x = some (.heap cell)) (lookup : state.heap cell = some object)
    (matched : layout.Matches object)
    (positions : (pairs.map Prod.snd).Perm (List.range layout.objectFields)) :
    ResetPositions x pairs [] [] state := by
  obtain ⟨_, fields, usizeFields, scalarBytes, payload, count, _⟩ := matched
  refine ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, rfl, ?_⟩
  rw [List.append_nil, count]
  exact positions

/-- **A field read before a reset block.** Reading the field at `index` of the object of `x` into a
local `y` whose name neither `x` nor a local of `masked` has moves the position `index` from the
pairs not yet read to the masked locals: `ResetPositions x ((pending, index) :: released) masked
indices` before the read gives `ResetPositions x released (y :: masked) (index :: indices)` after
the write of `y`, for every name `pending`, pairs, locals, indices and state. Starting from the
pairs of all field positions of a constructor with no masked local, the field reads of an arm
give the positions that `CoveredJoinsReadyWith.resetReuse` enters with. -/
theorem ResetPositions.write_projection {x y pending : FVarId}
    {released : List (FVarId × Nat)} {masked : List FVarId} {indices : List Nat} {index : Nat}
    {state : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value}
    (holds : ResetPositions x ((pending, index) :: released) masked indices state)
    (originFresh : x.name ≠ y.name) (maskedFresh : ∀ other ∈ masked, other.name ≠ y.name)
    (read : state.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ResetPositions x released (y :: masked) (index :: indices) (state.write y result) := by
  obtain ⟨cell, cellObject, fields, usizeFields, scalarBytes, originRead, lookup, payload,
    maskedReads, positions⟩ := holds
  rw [originRead] at read
  cases read
  rcases projection with ⟨projectionLookup, projectionPayload, field⟩
  rw [lookup] at projectionLookup
  cases projectionLookup
  rw [payload] at projectionPayload
  cases projectionPayload
  refine ⟨cell, cellObject, fields, usizeFields, scalarBytes, ?_, lookup, payload, ?_, ?_⟩
  · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ originFresh]
    exact originRead
  · rw [List.map_cons, List.map_cons, CertiLean.Runtime.State.read_write, ite_eq_left rfl, field,
      List.map_congr_left fun other member =>
        CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (maskedFresh other member),
      maskedReads]
  · exact List.perm_middle.trans positions

/-- The value of the first owned local of `ResetCellsFact` can move to the front of the frame and
back, for every frame, list of owned locals, list of cells, pending values and state: the fact reads
the owned locals only through their values, up to order (`ResetCellsFact.roots`). -/
theorem ResetCellsFact.cons_owned_iff {frame : List CertiLean.Runtime.Value} {localId : FVarId}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (read : state.read localId = some value) :
    ResetCellsFact frame (localId :: owned) cells pending state ↔
      ResetCellsFact (value :: frame) owned cells pending state := by
  constructor
  · intro holds
    refine holds.roots ?_
    rw [List.filterMap_cons_some read]
    exact List.perm_middle.symm
  · intro holds
    refine holds.roots ?_
    rw [List.filterMap_cons_some read]
    exact List.perm_middle

/-- `ResetOuterFast masked indices size token flag cell state`: the facts that the fast arm of an
enclosing reset block keeps for its reuse switch, with the token `token`, the flag `flag` and the
reuse cell `cell`: `flag` reads `0`, `token` reads `cell`, and `cell` holds a constructor with
`size` object fields, none an unboxed scalar, whose fields at `indices` are the values of the
locals `masked`. -/
def ResetOuterFast (masked : List FVarId) (indices : List Nat) (size : Nat) (token flag : FVarId)
    (cell : CertiLean.Runtime.Address) (state : CertiLean.Runtime.State) : Prop :=
  state.read flag = some (.scalar (.uint8 0)) ∧ state.read token = some (.heap cell) ∧
    ∃ fields : List CertiLean.Runtime.Value,
      (∃ object usizeFields scalarBytes, state.heap cell = some object ∧
        object.payload = .constructor fields usizeFields scalarBytes) ∧
      masked.map state.read = indices.map (fun index => fields[index]?) ∧
      (∀ value ∈ fields, ∀ scalar, value ≠ .scalar scalar) ∧ fields.length = size

/-- A step that keeps the reads of `token`, `flag` and the locals `masked` and the object at `cell`
keeps `ResetOuterFast`, for every list of locals, list of indices, size and pair of states. -/
theorem ResetOuterFast.of_reads {masked : List FVarId} {indices : List Nat} {size : Nat}
    {token flag : FVarId} {cell : CertiLean.Runtime.Address}
    {state later : CertiLean.Runtime.State}
    (holds : ResetOuterFast masked indices size token flag cell state)
    (reads : ∀ id ∈ token :: flag :: masked, later.read id = state.read id)
    (heap : later.heap cell = state.heap cell) :
    ResetOuterFast masked indices size token flag cell later := by
  obtain ⟨flagRead, tokenRead, fields, object, maskedReads, nonScalar, length⟩ := holds
  refine ⟨(reads flag (List.mem_cons_of_mem _ List.mem_cons_self)).trans flagRead,
    (reads token List.mem_cons_self).trans tokenRead, fields, ?_, ?_, nonScalar, length⟩
  · rw [heap]
    exact object
  · rw [← maskedReads]
    exact List.map_congr_left fun id member =>
      reads id (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))

/-- Writing a local whose name is not that of `token`, `flag` or a local of `masked` keeps
`ResetOuterFast`, for every value: a write changes no other read and no object. -/
theorem ResetOuterFast.write {masked : List FVarId} {indices : List Nat} {size : Nat}
    {token flag : FVarId} {cell : CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetOuterFast masked indices size token flag cell state)
    (fresh : ∀ other ∈ token :: flag :: masked, other.name ≠ localId.name) :
    ResetOuterFast masked indices size token flag cell (state.write localId value) :=
  holds.of_reads (fun id member =>
    CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (fresh id member)) rfl

/-- Replacing the object at an address by one with the same object fields keeps `ResetOuterFast`,
for every list of locals, list of indices, size, token, flag, cell, state, address and pair of
objects: the reads stay, and the reuse cell keeps its object fields when it is the address. -/
theorem ResetOuterFast.replaceObject {masked : List FVarId} {indices : List Nat} {size : Nat}
    {token flag : FVarId} {cell address : CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {object replacement : CertiLean.Runtime.HeapObject}
    (holds : ResetOuterFast masked indices size token flag cell state)
    (lookup : state.heap address = some object)
    (sameFields : ∀ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          replacement.payload = .constructor objectFields usizeFields' scalarBytes') :
    ResetOuterFast masked indices size token flag cell
      (state.replaceObject address replacement) := by
  by_cases same : cell = address
  · subst same
    obtain ⟨flagRead, tokenRead, fields, ⟨found, usizeFields, scalarBytes, heapCell, payload⟩,
      maskedReads, nonScalar, length⟩ := holds
    obtain rfl := Option.some.inj (heapCell.symm.trans lookup)
    obtain ⟨usizeFields', scalarBytes', payload'⟩ := sameFields _ _ _ payload
    exact ⟨flagRead, tokenRead, fields,
      ⟨replacement, usizeFields', scalarBytes', CertiLean.Runtime.Heap.insert_self _ _ _,
        payload'⟩, maskedReads, nonScalar, length⟩
  · exact holds.of_reads (fun _ _ => rfl) (CertiLean.Runtime.Heap.insert_other _ _ _ _ same)

/-- A scalar store (`ScalarSet`) keeps `ResetOuterFast`, for every byte order, store and pair of
states: it changes only the scalar bytes of one constructor object (`ResetOuterFast.replaceObject`).
-/
theorem ResetOuterFast.scalarSet {masked : List FVarId} {indices : List Nat} {size : Nat}
    {token flag : FVarId} {cell : CertiLean.Runtime.Address}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {state later : CertiLean.Runtime.State}
    (holds : ResetOuterFast masked indices size token flag cell state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later) :
    ResetOuterFast masked indices size token flag cell later := by
  cases step with
  | constructor lookup payload _ _ _ _ =>
      refine holds.replaceObject lookup fun _ _ _ same => ?_
      rw [payload] at same
      cases same
      exact ⟨_, _, congrArg CertiLean.Runtime.HeapObject.payload
        (CertiLean.Simulation.Concrete.Heap.withScalarBytes_of_payload payload _ _)⟩

/-- A machine-word store (`USizeSet`) keeps `ResetOuterFast`, for every store and pair of states: it
changes only the machine-word fields of one constructor object (`ResetOuterFast.replaceObject`). -/
theorem ResetOuterFast.usizeSet {masked : List FVarId} {indices : List Nat} {size : Nat}
    {token flag : FVarId} {cell : CertiLean.Runtime.Address}
    {object value : CertiLean.Runtime.Value} {index : Nat}
    {state later : CertiLean.Runtime.State}
    (holds : ResetOuterFast masked indices size token flag cell state)
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    ResetOuterFast masked indices size token flag cell later := by
  cases step with
  | constructor lookup payload _ _ =>
      refine holds.replaceObject lookup fun _ _ _ same => ?_
      rw [payload] at same
      cases same
      exact ⟨_, _, congrArg CertiLean.Runtime.HeapObject.payload
        (CertiLean.Simulation.Concrete.Heap.withUSizeField_of_payload payload _ _)⟩

/-- `ResetOuterFast` and `ResetCellsFact` with the reuse cell named by the front of the frame and
open give the fast case of `ResetReuseEntryHeldCells` of the enclosing block, for every context,
frame, lists of owned and field locals, indices, size, token, flag, cell, list of cells and state:
the value of the token moves back from the frame (`ResetCellsFact.cons_owned_iff`). -/
theorem ResetOuterFast.entry {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {held masked : List FVarId} {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State}
    (outer : ResetOuterFast masked indices size token flag cell state)
    (holds : ResetCellsFact (.heap cell :: frame) held (cell :: cells) [] state) :
    ResetReuseEntryHeldCells context frame held masked indices size token flag cells state := by
  obtain ⟨flagRead, tokenRead, fields, object, maskedReads, nonScalar, length⟩ := outer
  exact .inl ⟨cell, fields, flagRead, (ResetCellsFact.cons_owned_iff tokenRead).mpr holds,
    tokenRead, object, maskedReads, nonScalar, length⟩

/-- `ResetOuterSlow context owned flag state`: the facts that the slow arm of an enclosing reset
block keeps for its reuse switch, with the flag `flag`: `flag` reads `1`, and no local of `owned`
holds an unboxed scalar at an object type (`ObjectLocalsBoxed`). -/
def ResetOuterSlow (context : Direct.Context) (owned : List FVarId) (flag : FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  state.read flag = some (.scalar (.uint8 1)) ∧ ObjectLocalsBoxed context owned state

/-- A step that keeps the reads of all locals keeps `ResetOuterSlow`, for every context, list of
owned locals, flag and pair of states. -/
theorem ResetOuterSlow.of_reads {context : Direct.Context} {owned : List FVarId} {flag : FVarId}
    {state later : CertiLean.Runtime.State} (holds : ResetOuterSlow context owned flag state)
    (same : ∀ id, later.read id = state.read id) : ResetOuterSlow context owned flag later :=
  ⟨(same flag).trans holds.1, holds.2.of_read same⟩

/-- Writing a local whose name is not that of `flag` or a local of `owned` keeps `ResetOuterSlow`,
for every value. -/
theorem ResetOuterSlow.write {context : Direct.Context} {owned : List FVarId} {flag : FVarId}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetOuterSlow context owned flag state)
    (fresh : ∀ other ∈ flag :: owned, other.name ≠ localId.name) :
    ResetOuterSlow context owned flag (state.write localId value) :=
  ⟨(CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
      (fresh flag List.mem_cons_self)).trans holds.1,
    holds.2.write_fresh fun other member => fresh other (List.mem_cons_of_mem _ member)⟩

/-- Writing a heap value to a local whose name is not that of `flag` keeps `ResetOuterSlow` with
that local owned, for every context, list of owned locals, state and address: a heap value is no
unboxed scalar (`ObjectLocalsBoxed.write`). -/
theorem ResetOuterSlow.bind {context : Direct.Context} {owned : List FVarId} {flag : FVarId}
    {state : CertiLean.Runtime.State} {localId : FVarId} {address : CertiLean.Runtime.Address}
    (holds : ResetOuterSlow context owned flag state) (fresh : flag.name ≠ localId.name) :
    ResetOuterSlow context (localId :: owned) flag (state.write localId (.heap address)) :=
  ⟨(CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ fresh).trans holds.1,
    holds.2.write fun same _ => nomatch same⟩

/-- `ResetOuterSlow` and `ResetCellsFact` give the slow case of `ResetReuseEntryHeldCells` of the
enclosing block at owned locals among those of `ResetOuterSlow`, for every context, frame, lists of
owned and field locals, indices, size, token, flag, list of cells and state. -/
theorem ResetOuterSlow.entry {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned held masked : List FVarId} {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (outer : ResetOuterSlow context owned flag state)
    (holds : ResetCellsFact frame held cells [] state) (sub : ∀ id ∈ held, id ∈ owned) :
    ResetReuseEntryHeldCells context frame held masked indices size token flag cells state :=
  .inr ⟨outer.1, holds, outer.2.subset sub⟩

/-- `ResetFieldsShaped shapes state`: for each pair `(y, layouts)` of `shapes`, the object that `y`
names, when the heap holds it, matches one of `layouts`. It is the shape of a field local of an
enclosing reset block that an inner block resets. Unlike `ObjectShape.Holds`, it does not ask that
the object be present, so the count changes and frees of the enclosing block keep it. -/
def ResetFieldsShaped (shapes : List (FVarId × List ConstructorLayout))
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ pair ∈ shapes, ∀ cell object, state.read pair.1 = some (.heap cell) →
    state.heap cell = some object → ∃ layout ∈ pair.2, layout.Matches object

/-- Writing a local whose name is that of no local of `shapes` keeps `ResetFieldsShaped`, for every
list of shapes, state and value. -/
theorem ResetFieldsShaped.write {shapes : List (FVarId × List ConstructorLayout)}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetFieldsShaped shapes state)
    (fresh : ∀ other ∈ shapes.map Prod.fst, other.name ≠ localId.name) :
    ResetFieldsShaped shapes (state.write localId value) := by
  intro pair member cell object read lookup
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
    (fresh pair.1 (List.mem_map.mpr ⟨pair, member, rfl⟩))] at read
  exact holds pair member cell object read lookup

/-- A count erasure keeps `ResetFieldsShaped`, for every list of shapes and two states: the locals
read the same values (`State.CountErasure.read`), and each object of the later state is one of the
earlier state with other counts, the same tag and the same payload. -/
theorem ResetFieldsShaped.of_countErasure {shapes : List (FVarId × List ConstructorLayout)}
    {state later : CertiLean.Runtime.State} (holds : ResetFieldsShaped shapes state)
    (erasure : later.CountErasure state) : ResetFieldsShaped shapes later := by
  intro pair member cell object read lookup
  obtain ⟨references, before⟩ := erasure.objects cell object lookup
  obtain ⟨layout, layoutMember, matched⟩ :=
    holds pair member cell _ ((erasure.read pair.1).symm.trans read) before
  exact ⟨layout, layoutMember, matched⟩

/-- `ResetFieldsShaped` gives the constructor shape of a local of `shapes` whose object is present
(`present`), for every list of shapes, local, layouts and state: the premise `shape` of the first
field read of a reset block (`ResetPositions.write_first`). -/
theorem ResetFieldsShaped.shape {shapes : List (FVarId × List ConstructorLayout)}
    {state : CertiLean.Runtime.State} {y : FVarId} {layouts : List ConstructorLayout}
    (holds : ResetFieldsShaped shapes state) (member : (y, layouts) ∈ shapes)
    (present : ∀ cell, state.read y = some (.heap cell) → (state.heap cell).isSome) :
    ∀ cell, state.read y = some (.heap cell) →
      ObjectShape.Holds state.heap (.constructor layouts) (.heap cell) := by
  intro cell read
  obtain ⟨object, lookup⟩ := Option.isSome_iff_exists.mp (present cell read)
  obtain ⟨layout, layoutMember, matched⟩ := holds _ member cell object read lookup
  exact .constructorHeap layouts cell object lookup layout layoutMember matched

/-- Constructor shapes of the field locals give `ResetFieldsShaped`, for every list of shapes and
state: the converse of `ResetFieldsShaped.shape`, where a local takes the shape of the field it
reads (for instance from the shape `fields` of the object it reads). A constructor shape at an
address is `constructorHeap`, whose object is the object at the address. -/
theorem ResetFieldsShaped.of_shapes {shapes : List (FVarId × List ConstructorLayout)}
    {state : CertiLean.Runtime.State}
    (shaped : ∀ pair ∈ shapes, ∀ cell, state.read pair.1 = some (.heap cell) →
      ObjectShape.Holds state.heap (.constructor pair.2) (.heap cell)) :
    ResetFieldsShaped shapes state := by
  intro pair member cell object read lookup
  cases shaped pair member cell read with
  | constructorHeap _ _ found foundLookup layout layoutMember matched =>
    rw [lookup] at foundLookup
    cases foundLookup
    exact ⟨layout, layoutMember, matched⟩

/-- **The read of a field local keeps `ResetFieldsShaped` with the local added.** A read
`let y := x.i` (`ObjectProjection`) of an object of the shape `fields positions` whose position
`index` has the layouts `layouts`, into a local whose name no local of `shapes` has, gives
`ResetFieldsShaped` of `(y, layouts) :: shapes`, for every list of shapes, state and positions: the
read has the shape `constructor layouts` (`Shaped.field`), and the write keeps the other locals
(`ResetFieldsShaped.write`). -/
theorem ResetFieldsShaped.write_field {shapes : List (FVarId × List ConstructorLayout)}
    {state : CertiLean.Runtime.State} {y : FVarId} {index : Nat}
    {positions : List (Nat × List ConstructorLayout)} {layouts : List ConstructorLayout}
    {object result : CertiLean.Runtime.Value}
    (holds : ResetFieldsShaped shapes state)
    (fresh : ∀ other ∈ shapes.map Prod.fst, other.name ≠ y.name)
    (shaped : CertiLean.Simulation.Concrete.Heap.Shaped state.heap (some (.fields positions))
      object)
    (found : positions.lookup index = some layouts)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ResetFieldsShaped ((y, layouts) :: shapes) (state.write y result) := by
  intro pair member cell cellObject read lookup
  rcases List.mem_cons.mp member with rfl | member
  · rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at read
    obtain rfl := Option.some.inj read
    have field := CertiLean.Simulation.Concrete.Heap.Shaped.field shaped projection
      (.constructor layouts) (by simp [CertiLean.Simulation.Concrete.Heap.fieldShape, found])
    cases field with
    | constructorHeap _ _ fieldObject fieldLookup layout layoutMember matched =>
      change state.heap cell = some cellObject at lookup
      rw [lookup] at fieldLookup
      cases fieldLookup
      exact ⟨layout, layoutMember, matched⟩
  · exact holds.write fresh pair member cell cellObject read lookup

/-- At the covered fact of `y :: owned`, `ResetFieldsShaped` gives the constructor shape of `y`
when `(y, layouts)` is a pair of `shapes`: `ResetFieldsShaped.shape`, the object of `y` present by
the covered fact (`OwnedLocalsCovered.live`), for every frame, list of shapes, locals, layouts and
state. -/
theorem ResetFieldsShaped.shape_of_covered {frame : List CertiLean.Runtime.Value}
    {shapes : List (FVarId × List ConstructorLayout)} {state : CertiLean.Runtime.State}
    {y : FVarId} {owned : List FVarId} {layouts : List ConstructorLayout}
    (holds : ResetFieldsShaped shapes state) (member : (y, layouts) ∈ shapes)
    (covered : CoveredFact frame (y :: owned) state) :
    ∀ cell, state.read y = some (.heap cell) →
      ObjectShape.Holds state.heap (.constructor layouts) (.heap cell) :=
  holds.shape member fun _ read => covered.1.live _
    (List.mem_append_left _ (List.mem_filterMap.mpr ⟨y, List.mem_cons_self, read⟩))

/-- **The kept fact of an enclosing reset block whose body resets a field.** `ResetFieldsShaped`
together with no unboxed scalar in an object local of `boxedLocals` is a fact `keep` of
`countedCoveredResetEntryCellsRecursive` at the guarded locals `shapes.map Prod.fst ++ boxedLocals`,
for every context, list of shapes and list of locals: a write of a local named by no guarded local
keeps both (`ResetFieldsShaped.write`, `ObjectLocalsBoxed.write_fresh`), and so does every count
erasure (`ResetFieldsShaped.of_countErasure`, `ObjectLocalsBoxed.of_read` with
`State.CountErasure.read`), whatever the open cells. -/
theorem ResetFieldsShaped.keep_boxed {context : EmitC.Direct.Context}
    {shapes : List (FVarId × List ConstructorLayout)} {boxedLocals : List FVarId} :
    (∀ {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value},
      ResetFieldsShaped shapes state ∧ ObjectLocalsBoxed context boxedLocals state →
      (∀ other ∈ shapes.map Prod.fst ++ boxedLocals, other.name ≠ localId.name) →
      ResetFieldsShaped shapes (state.write localId value) ∧
        ObjectLocalsBoxed context boxedLocals (state.write localId value)) ∧
    (∀ {state later : CertiLean.Runtime.State},
      ResetFieldsShaped shapes state ∧ ObjectLocalsBoxed context boxedLocals state →
      later.CountErasure state →
      ResetFieldsShaped shapes later ∧ ObjectLocalsBoxed context boxedLocals later) :=
  ⟨fun kept fresh =>
      ⟨kept.1.write fun other member => fresh other (List.mem_append_left _ member),
        kept.2.write_fresh fun other member => fresh other (List.mem_append_right _ member)⟩,
    fun kept erasure => ⟨kept.1.of_countErasure erasure, kept.2.of_read erasure.read⟩⟩

/-- **A field read of an inner reset object at the entry of an enclosing reuse switch.** At the
entry fact `ResetReuseEntryHeldCells` of the body of an enclosing `resetjp` whose owned locals are
`x :: owned`, with the open cells `cells` named by the frame (`named`), the positions
`ResetPositions x ((pending, index) :: released) masked indices` of a reset block of `x` and no
unboxed scalar in an object local of `masked ++ owned`, reading the field at `index` of the object
of `x` into a local `y` whose name no local of `masked ++ x :: owned`, no enclosing masked local,
the enclosing token and the enclosing flag have gives the same three facts with `y` at the head of
the masked locals and `index` at the head of their indices: the entry fact by
`ResetReuseEntryHeldCells.writeFresh`, the positions by `ResetPositions.write_projection`, and no
unboxed scalar in `y` since the object of `x` lies outside the open cells
(`ResetCellsFact.away` for the enclosing reuse cell, `ResetCellsFact.away_frame` for the others),
so its fields are present values. For every context, frame, locals, enclosing masked locals,
indices, size, token, flag, list of cells, pairs and state. This is the premise `transport` of
`countedProjectionLetRecursive` at each field read before an inner reset block. -/
theorem ResetReuseEntryHeldCells.write_projection {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {x y pending outerToken outerFlag : FVarId}
    {owned masked outerMasked : List FVarId} {outerIndices indices : List Nat} {outerSize : Nat}
    {cells : List CertiLean.Runtime.Address} {released : List (FVarId × Nat)} {index : Nat}
    {state : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value}
    (holds : ResetReuseEntryHeldCells context frame (x :: owned) outerMasked outerIndices
        outerSize outerToken outerFlag cells state ∧
      ResetPositions x ((pending, index) :: released) masked indices state ∧
      ObjectLocalsBoxed context (masked ++ owned) state)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (fresh : ∀ other ∈ masked ++ x :: owned, other.name ≠ y.name)
    (maskedFresh : ∀ other ∈ outerMasked, other.name ≠ y.name)
    (tokenFresh : outerToken.name ≠ y.name) (flagFresh : outerFlag.name ≠ y.name)
    (read : state.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ResetReuseEntryHeldCells context frame (x :: owned) outerMasked outerIndices outerSize
        outerToken outerFlag cells (state.write y result) ∧
      ResetPositions x released (y :: masked) (index :: indices) (state.write y result) ∧
      ObjectLocalsBoxed context ((y :: masked) ++ owned) (state.write y result) := by
  obtain ⟨entry, positions, boxed⟩ := holds
  obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
    rcases projection with ⟨⟩
    exact ⟨_, rfl⟩
  have present : CertiLean.Source.Ownership.Invariant.PresentValue state result := by
    rcases projection with ⟨lookup, payload, field⟩
    have children : ∀ {open_ : List CertiLean.Runtime.Address} {roots : List FVarId},
        ResetCellsFact frame roots open_ [] state → address ∉ open_ →
          CertiLean.Source.Ownership.Invariant.PresentValue state result := by
      intro _ _ fact outside
      obtain ⟨children, synchronous, childrenPresent⟩ := fact.present _ _ outside lookup
      rw [payload] at synchronous
      simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
        at synchronous
      subst synchronous
      exact childrenPresent _ (List.mem_of_getElem? field)
    rcases entry with ⟨cell, _, _, cellFact, tokenRead, _⟩ | ⟨_, covered, _⟩
    · refine children cellFact fun inCells => ?_
      rcases List.mem_cons.mp inCells with same | inner
      · exact cellFact.away tokenRead _
          (List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, List.mem_cons_self, read⟩))
          (by rw [same])
      · exact cellFact.away_frame (List.mem_cons_of_mem _ inner) (named _ inner) _
          (List.mem_append_right _ (List.mem_filterMap.mpr
            ⟨x, List.mem_cons_of_mem _ List.mem_cons_self, read⟩)) rfl
    · exact children covered fun inCells => covered.away_frame inCells (named _ inCells) _
          (List.mem_append_right _ (List.mem_filterMap.mpr ⟨x, List.mem_cons_self, read⟩)) rfl
  refine ⟨entry.writeFresh (fun other member => fresh other (List.mem_append_right _ member))
      maskedFresh tokenFresh flagFresh,
    positions.write_projection (fresh x (List.mem_append_right _ List.mem_cons_self))
      (fun other member => fresh other (List.mem_append_left _ member)) read projection,
    boxed.write fun isScalar _ => ?_⟩
  subst isScalar
  exact (show False from present).elim

/-- **The first field read of an inner reset object at the entry of an enclosing reuse switch.**
With `ResetFieldsShaped shapes` and the pair `(x, layouts)`, when every layout of `layouts` that
matches the object of `x` has `count` object fields (`sized`) and the positions of
`(pending, index) :: pairs` are, up to order, those of the `count` fields, the first read of a
field of `x` at the entry fact `ResetReuseEntryHeldCells` of `x :: owned` with no unboxed scalar in
an object local of `owned` (`boxed`) gives the facts of a reset block of `x` with the one masked
local `y` at `index` and the pairs `pairs`: `ResetPositions.of_layout` gives the positions with no
masked local, then `ResetReuseEntryHeldCells.write_projection`. For every context, frame, locals,
enclosing masked locals, indices, size, token, flag, list of cells, list of shapes, layouts, pairs
and state. These are the facts at which `countedCoveredResetNestedRecursive` takes the inner block
after its other field reads. -/
theorem ResetReuseEntryHeldCells.write_first {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {x y pending outerToken outerFlag : FVarId}
    {owned outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {cells : List CertiLean.Runtime.Address} {shapes : List (FVarId × List ConstructorLayout)}
    {layouts : List ConstructorLayout} {pairs : List (FVarId × Nat)} {index count : Nat}
    {state : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value}
    (entry : ResetReuseEntryHeldCells context frame (x :: owned) outerMasked outerIndices
      outerSize outerToken outerFlag cells state)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (boxed : ObjectLocalsBoxed context owned state)
    (shaped : ResetFieldsShaped shapes state) (member : (x, layouts) ∈ shapes)
    (sized : ∀ cell object, state.read x = some (.heap cell) → state.heap cell = some object →
      ∀ layout ∈ layouts, layout.Matches object → layout.objectFields = count)
    (positions : (((pending, index) :: pairs).map Prod.snd).Perm (List.range count))
    (fresh : ∀ other ∈ x :: owned, other.name ≠ y.name)
    (maskedFresh : ∀ other ∈ outerMasked, other.name ≠ y.name)
    (tokenFresh : outerToken.name ≠ y.name) (flagFresh : outerFlag.name ≠ y.name)
    (read : state.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ResetReuseEntryHeldCells context frame (x :: owned) outerMasked outerIndices outerSize
        outerToken outerFlag cells (state.write y result) ∧
      ResetPositions x pairs [y] [index] (state.write y result) ∧
      ObjectLocalsBoxed context ([y] ++ owned) (state.write y result) := by
  have start : ResetPositions x ((pending, index) :: pairs) [] [] state := by
    rcases projection with ⟨lookup, _, _⟩
    obtain ⟨layout, layoutMember, matched⟩ := shaped _ member _ _ read lookup
    rw [← sized _ _ read lookup layout layoutMember matched] at positions
    exact ResetPositions.of_layout read lookup matched positions
  exact ResetReuseEntryHeldCells.write_projection ⟨entry, start, boxed⟩ named fresh maskedFresh
    tokenFresh flagFresh read projection

/-- **The first field read of an inner reset object in the body of an enclosing reset block.** At
the entry fact of the body of an enclosing `resetjp` whose owned locals `held` are a reordering of
`x :: owned`, kept with `ResetFieldsShaped shapes` and no unboxed scalar in an object local of
`boxedLocals` (`ResetFieldsShaped.keep_boxed`), where `x` has the layouts `layouts` in `shapes`,
each with `count` object fields, the local `y` has none of the names of `held`, of the enclosing
masked locals, token and flag, and the positions `(pending, index) :: pairs` are those of `count`
fields: every read `let y := x.i` at the index `index` (`ObjectProjection`) reaches the entry fact
of a reset block of `x` with the masked local `y`, the premise of
`countedCoveredResetNestedRecursive` at `x :: owned`, for every context, frame, list of open
cells named by the frame, list of shapes and state. It is the premise `transport` of
`countedProjectionLetRecursive` at these facts: the entry fact moves to `x :: owned`
(`ResetReuseEntryHeldCells.perm`), `ObjectLocalsBoxed` to `owned` when `boxedLocals` holds it
(`ObjectLocalsBoxed.subset`), and `ResetReuseEntryHeldCells.write_first` reads the field. -/
theorem ResetReuseEntryHeldCells.write_first_kept {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {x y pending outerToken outerFlag : FVarId}
    {held owned boxedLocals outerMasked : List FVarId} {outerIndices : List Nat}
    {outerSize : Nat} {cells : List CertiLean.Runtime.Address}
    {shapes : List (FVarId × List ConstructorLayout)} {layouts : List ConstructorLayout}
    {pairs : List (FVarId × Nat)} {index count : Nat}
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (reorder : held.Perm (x :: owned)) (sub : ∀ id ∈ owned, id ∈ boxedLocals)
    (member : (x, layouts) ∈ shapes) (sized : ∀ layout ∈ layouts, layout.objectFields = count)
    (positions : (((pending, index) :: pairs).map Prod.snd).Perm (List.range count))
    (fresh : ∀ other ∈ held, other.name ≠ y.name)
    (maskedFresh : ∀ other ∈ outerMasked, other.name ≠ y.name)
    (tokenFresh : outerToken.name ≠ y.name) (flagFresh : outerFlag.name ≠ y.name) :
    ∀ {state : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
      ResetReuseEntryHeldCells context frame held outerMasked outerIndices outerSize outerToken
          outerFlag cells state ∧
        ResetFieldsShaped shapes state ∧ ObjectLocalsBoxed context boxedLocals state →
      state.read x = some object →
      CertiLean.Runtime.ObjectProjection index object state state result →
      ResetReuseEntryHeldCells context frame (x :: owned) outerMasked outerIndices outerSize
          outerToken outerFlag cells (state.write y result) ∧
        ResetPositions x pairs [y] [index] (state.write y result) ∧
        ObjectLocalsBoxed context ([y] ++ owned) (state.write y result) :=
  fun holds read projection =>
    (holds.1.perm reorder).write_first named (holds.2.2.subset sub) holds.2.1 member
      (fun _ _ _ _ layout layoutMember _ => sized layout layoutMember) positions
      (fun other inside => fresh other (reorder.symm.subset inside)) maskedFresh tokenFresh
      flagFresh read projection

namespace JumpStructuralEnvironment

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A reset block in the body of an enclosing reset block.** Under lexical entries anchored at `root`
and before the Clight tail `clightTail`, the reset block `jp resetjp t f := body; next` of
`countedCoveredResetEntryCellsRecursive` (with the origin `x`) has a counted simulation from
`headroom + masked.length` at the entry fact `ResetReuseEntryHeldCells directContext frame
(x :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells` of the body of an
enclosing `resetjp` with the token `outerToken` and the flag `outerFlag`, with `ResetPositions` and
`ObjectLocalsBoxed` of the block, for every frame, list of owned locals, list `cells` of open reuse
cells, each named by a frame value (`named`), and enclosing field locals, indices and size, under
the premises of that theorem, when no local of `outerToken :: outerFlag :: outerMasked` has the
name of `c`, `t`, `f` or a projected local (`outerFresh`) and the body of the block has a
simulation on each arm of the enclosing block: with the enclosing reuse cell `cell` open, its value
in front of the frame, and `ResetOuterFast` (`fastRecursive`), and at `cells` with `ResetOuterSlow`
of `owned` (`slowRecursive`). On the fast arm the enclosing token's value moves to the frame
(`ResetCellsFact.cons_owned_iff`); on each arm the block is `countedCoveredResetEntryCellsRecursive`
at that fact, whose writes and steps keep it (`ResetOuterFast.write`, `ResetOuterFast.of_reads`,
`ResetOuterSlow.write`, `ResetOuterSlow.of_reads`); and `CountedLocatedRecursiveWith.of_exists`
joins the two arms.
-/
theorem countedCoveredResetNestedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (fastRecursive : ∀ cell : CertiLean.Runtime.Address,
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl)
              sourceResult resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    (.heap cell :: frame) (sw.masked ++ owned) sw.masked indices sw.size
                    token.fvarId flag.fvarId (cell :: cells) sourceState ∧
                      ResetOuterFast outerMasked outerIndices outerSize outerToken
                        outerFlag cell sourceState]))
    (slowRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl)
              sourceResult resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                    (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId
                    cells sourceState ∧
                      ResetOuterSlow directContext owned outerFlag sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => ResetReuseEntryHeldCells directContext frame (sw.origin :: owned) outerMasked
          outerIndices outerSize outerToken outerFlag cells source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail := by
  refine CountedLocatedRecursiveWith.of_exists
    (facts := fun (arm : Option CertiLean.Runtime.Address) source => match arm with
      | some cell => (ResetCellsFact (.heap cell :: frame) (sw.origin :: owned) (cell :: cells) []
            source ∧ ResetPositions sw.origin sw.released sw.masked indices source ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧
        ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell source
      | none => (ResetCellsFact frame (sw.origin :: owned) cells [] source ∧
          ResetPositions sw.origin sw.released sw.masked indices source ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧
        ResetOuterSlow directContext owned outerFlag source)
    (fun source holds => ?_) (fun arm => ?_)
  · obtain ⟨entry, positions, boxed⟩ := holds
    rcases entry with ⟨cell, fields, flagRead, cellFact, tokenRead, object, maskedReads, nonScalar,
      length⟩ | ⟨flagRead, cellFact, heldBoxed⟩
    · exact ⟨some cell, ⟨(ResetCellsFact.cons_owned_iff tokenRead).mp cellFact, positions, boxed⟩,
        flagRead, tokenRead, fields, object, maskedReads, nonScalar, length⟩
    · exact ⟨none, ⟨cellFact, positions, boxed⟩, flagRead,
        heldBoxed.subset fun _ member => List.mem_cons_of_mem _ member⟩
  · cases arm with
    | some cell =>
      exact countedCoveredResetEntryCellsRecursive (frame := .heap cell :: frame)
        (cells := cell :: cells) (clightTail := clightTail)
        (keep := ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell)
        (guarded := outerToken :: outerFlag :: outerMasked)
        projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
        directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
        functionNames compatibility argumentsEnvironment header structural switch params typed
        declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
        flagFresh distinct
        (fun other member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (named other member))
        outerFresh (fun kept fresh => kept.write fresh)
        (fun kept erasure heaps =>
          kept.of_reads (fun id _ => erasure.read id) (heaps _ List.mem_cons_self))
        (fastRecursive cell)
    | none =>
      exact countedCoveredResetEntryCellsRecursive (clightTail := clightTail)
        (keep := ResetOuterSlow directContext owned outerFlag) (guarded := outerFlag :: owned)
        projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
        directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
        functionNames compatibility argumentsEnvironment header structural switch params typed
        declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
        flagFresh distinct named
        (fun other member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact outerFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · have inner : other ∈ sw.masked ++ sw.origin :: owned :=
              List.mem_append_right _ (List.mem_cons_of_mem _ member)
            exact ⟨checkFresh other (List.mem_append_right _ member), tokenFresh other inner,
              flagFresh other inner, fun pair pairMember => (releasedFresh pair pairMember).2 other
                inner⟩)
        (fun kept fresh => kept.write fresh) (fun kept erasure _ => kept.of_reads erasure.read)
        slowRecursive

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A reset block whose reuse switch runs in the body of an enclosing reset block, followed by the
enclosing reuse switch.** Under lexical entries anchored at `root` and before the Clight tail
`clightTail`, the reset block `jp resetjp t f := (jp reusejp z := body; cases f ...); next` of
`countedCoveredResetNestedRecursive`, whose body is the reuse switch of
`LocatedEntryRelation.countedHeldReuseJoinKeptRecursive` on its flag `f` and token `t`, has a
counted simulation from `headroom + masked.length` at the entry fact `ResetReuseEntryHeldCells
directContext frame (x :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells` of
the body of an enclosing `resetjp`, with `ResetPositions` and `ObjectLocalsBoxed` of the block, for
every frame, list of owned locals, list `cells` of open reuse cells, each named by a frame value,
and enclosing field locals, indices and size, under the premises of both theorems, when no local of
`outerToken :: outerFlag :: outerMasked` has the name of the new local of the slow reuse arm or of
`z` (`reuseFresh`), no local of `owned` has the name of that new local (`ownedAllocFresh`), the
locals that the reuse switch keeps are owned locals of the enclosing block (`restKept`), and the
body of `reusejp` has a simulation at the entry fact `ResetReuseEntryHeldCells directContext frame
(z :: restOwned) outerMasked outerIndices outerSize outerToken outerFlag cells` of the enclosing
reuse switch, at the owned locals `z :: restOwned` (`reuseBodyRecursive`). On the fast arm of the
enclosing block the reuse switch keeps `ResetOuterFast` with the enclosing reuse cell open
(`ResetOuterFast.write`, `ResetOuterFast.of_reads`, `ResetOuterFast.scalarSet`,
`ResetOuterFast.usizeSet`), which gives the fast case of that entry fact (`ResetOuterFast.entry`);
on the slow arm it keeps `ResetOuterSlow` (`ResetOuterSlow.write`, `ResetOuterSlow.of_reads`), with
`z` owned after the jump (`ResetOuterSlow.bind`), which gives the slow case
(`ResetOuterSlow.entry`).
-/
theorem countedCoveredResetNestedReuseRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (value :
      decl.value = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : (sw.masked ++ owned).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (sw.masked ++ owned))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation reuseJoin.value
              bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    frame (z.fvarId :: restOwned) outerMasked outerIndices outerSize outerToken
                    outerFlag cells sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => ResetReuseEntryHeldCells directContext frame (sw.origin :: owned) outerMasked
          outerIndices outerSize outerToken outerFlag cells source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail :=
  countedCoveredResetNestedRecursive projection_eq certificate composites_eq includes
    decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    structural switch params typed declarationType discriminantType releasedFresh checkReleased
    checkFresh tokenFresh flagFresh distinct named outerFresh
    (fun cell => by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      exact LocatedEntryRelation.countedHeldReuseJoinKeptRecursive (frame := .heap cell :: frame)
        (cells := cell :: cells) (held := sw.masked ++ owned) (masked := sw.masked)
        (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
        (keep := ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell)
        (guarded := outerToken :: outerFlag :: outerMasked)
        (bodyKeep := ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell)
        constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
        littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
        reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
        storedPositions fastReorder zFresh
        (fun other member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (named other member))
        (fun other member => (reuseFresh other member).1) (fun kept fresh => kept.write fresh)
        (fun kept reads heaps => kept.of_reads (fun id _ => reads id) (heaps _ List.mem_cons_self))
        (fun kept step => kept.scalarSet step) (fun kept step => kept.usizeSet step)
        (fun kept => kept.write fun other member => (reuseFresh other member).2)
        (fun {reuseContinuation} same {reuseSurface reuseInitial reuseFinal reuseBodies}
            reuseLowering => by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds
          exact reuseBodyRecursive (same.trans callContinuation_eq) reuseLowering valid avoids
            below unreserved located counts (holds.2.entry holds.1)))
    (by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      exact LocatedEntryRelation.countedHeldReuseJoinKeptRecursive (frame := frame)
        (cells := cells) (held := sw.masked ++ owned) (masked := sw.masked)
        (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
        (keep := ResetOuterSlow directContext owned outerFlag) (guarded := outerFlag :: owned)
        (bodyKeep := ResetOuterSlow directContext (z.fvarId :: owned) outerFlag)
        constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
        littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
        reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
        storedPositions fastReorder zFresh named
        (fun other member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          · exact ownedAllocFresh other member)
        (fun kept fresh => kept.write fresh) (fun kept reads _ => kept.of_reads reads)
        (fun kept step => kept.of_reads (CertiLean.Runtime.ScalarSet.preserves_read step))
        (fun kept step => kept.of_reads (CertiLean.Runtime.USizeSet.preserves_read step))
        (fun kept => kept.bind (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).2)
        (fun {reuseContinuation} same {reuseSurface reuseInitial reuseFinal reuseBodies}
            reuseLowering => by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds
          exact reuseBodyRecursive (same.trans callContinuation_eq) reuseLowering valid avoids
            below unreserved located counts (holds.2.entry holds.1 fun id member => by
              rcases List.mem_cons.mp member with rfl | member
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (restKept id member))))

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
