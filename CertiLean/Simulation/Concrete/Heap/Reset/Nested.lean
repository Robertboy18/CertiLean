/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.ObjTag
public import CertiLean.Simulation.Concrete.Heap.Covered.ResetCalls
public import CertiLean.Simulation.Concrete.Heap.Covered.ResetEntry
public import CertiLean.Simulation.Concrete.Heap.Reset.HeldJoin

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
  `JumpStructuralEnvironment.countedCoveredResetNestedKeptExtra` is the same with a kept fact of
  the enclosing blocks and one further entry premise that the block's steps keep;
  `JumpStructuralEnvironment.countedCoveredResetNestedKeptRecursive` is its case at the premise
  `True`.
* `letHeld` and `letsHeld`: the owned locals after a `let` and after `let`s: a literal keeps
  them, a constructor with a runtime field puts its local in place of its arguments, any other
  value puts its local in front. `letsReady`: the check along `let`s that each binds a fresh name
  and passes a check at the owned locals before it, and `reuseLetReady` the check of a
  constructor `let` before a reuse switch, which splits the owned locals
  (`reuseLetReady_split`). `ResetReuseEntryHeldCells.constructorLetHeld`,
  `ResetOuterFast.constructorLet` and `ResetOuterSlow.constructorLet`: a constructor `let` keeps
  these facts.
* `LocatedEntryRelation.countedHeldLetsRecursive`: `let`s of unboxed scalar literals, boxed
  scalars and constructors before a code, at a fact indexed by the owned locals.
* `JumpStructuralEnvironment.countedCoveredResetNestedLiteralsReuseRecursive`: such a block whose
  body runs such `let`s, none or more, before a reuse switch on the owned locals `letsHeld` that
  they leave, whose `reusejp` body runs at the entry fact of the enclosing reuse switch.
-/

@[expose] public section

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

/-- The owned locals after the `let` `declaration` from the owned locals `owned`: a literal keeps
them, a constructor with a runtime field puts its local in front of those that are not its
arguments, and any other value puts its local in front. -/
def letHeld (declaration : LetDecl .impure) (owned : List FVarId) : List FVarId :=
  match declaration.value with
  | .lit _ => owned
  | .ctor info arguments =>
    if info.size = 0 && info.usize = 0 && info.ssize = 0 then declaration.fvarId :: owned
    else declaration.fvarId :: owned.filter fun id => !arguments.contains (.fvar id)
  | _ => declaration.fvarId :: owned

/-- A literal `let` keeps the owned locals (`letHeld`). -/
theorem letHeld_of_lit {declaration : LetDecl .impure} {owned : List FVarId} {literal : LitValue}
    (valueShape : declaration.value = .lit literal) : letHeld declaration owned = owned := by
  rcases declaration with ⟨fvarId, binderName, type, value⟩
  dsimp only at valueShape
  subst valueShape
  rfl

/-- A `let` of a value that lowers to `lean_box(index)` puts its local in front of the owned
locals (`letHeld`). -/
theorem letHeld_of_boxed {declaration : LetDecl .impure} {owned : List FVarId} {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value) :
    letHeld declaration owned = declaration.fvarId :: owned := by
  rcases declaration with ⟨fvarId, binderName, type, value⟩
  dsimp only at valueShape
  cases valueShape with
  | erased => rfl
  | constructor scalar =>
    obtain ⟨size, usize, ssize⟩ := scalar
    simp [letHeld, size, usize, ssize]

/-- A `let` of a constructor with a runtime field puts its local in front of the owned locals
that are not its arguments (`letHeld`). -/
theorem letHeld_of_reference {declaration : LetDecl .impure} {owned : List FVarId}
    {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
    letHeld declaration owned =
      declaration.fvarId :: owned.filter fun id => !arguments.contains (.fvar id) := by
  rcases declaration with ⟨fvarId, binderName, type, value⟩
  dsimp only at valueShape ⊢
  subst valueShape
  simp only [letHeld]
  rw [ite_eq_right_of_eq_false _ _ (eq_false reference)]

/-- `letsHeld lets held`: the owned locals that the `let`s `lets` leave from the owned locals
`held`, `letHeld` along them. -/
def letsHeld (lets : List (LetDecl .impure)) (held : List FVarId) : List FVarId :=
  lets.foldl (fun owned declaration => letHeld declaration owned) held

/-- `letsReady ready lets held`: along the `let`s `lets` from the owned locals `held`, at the owned
locals `owned` that the `let`s before it leave (`letHeld`), each `let` binds a local whose name no
local of `owned` has and passes `ready declaration owned`. -/
def letsReady (ready : LetDecl .impure → List FVarId → Bool) :
    List (LetDecl .impure) → List FVarId → Bool
  | [], _ => true
  | declaration :: rest, owned =>
    owned.all (fun other => decide (other.name ≠ declaration.fvarId.name)) &&
      ready declaration owned && letsReady ready rest (letHeld declaration owned)

/-- The head of `letsReady`: the name of the local of the first `let` is fresh, it passes
`ready`, and the rest passes `letsReady` at the owned locals that it leaves. -/
theorem letsReady_cons {ready : LetDecl .impure → List FVarId → Bool}
    {declaration : LetDecl .impure} {rest : List (LetDecl .impure)} {owned : List FVarId} :
    letsReady ready (declaration :: rest) owned = true ↔
      (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) ∧
        ready declaration owned = true ∧ letsReady ready rest (letHeld declaration owned) = true :=
  by simp only [letsReady, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- A constructor `let` with a runtime field allocates: the state after it allocates an object at
the next address, which the value names. -/
theorem EvalLet.referenceConstructor_allocates {primitives : Runtime.Primitives}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value
        evaluatedState value) :
    ∃ object, evaluatedState = (state.allocate object).1 ∧ value = .heap state.next := by
  rw [valueShape] at evaluation
  obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
  exact ⟨_, rfl, rfl⟩

/-- A constructor `let` with a runtime field keeps the read of every local whose name is not that
of its local. -/
theorem EvalLet.referenceConstructor_read {primitives : Runtime.Primitives}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value
        evaluatedState value)
    {id : FVarId} (ne : id.name ≠ declaration.fvarId.name) :
    ((Runtime.model primitives).write evaluatedState declaration.fvarId value).read id =
      state.read id := by
  obtain ⟨object, rfl, rfl⟩ :=
    EvalLet.referenceConstructor_allocates valueShape reference evaluation
  exact CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne

/-- A constructor `let` with a runtime field keeps `ResetOuterFast` when its local has the name of
no local of `token :: flag :: masked` and the heap lies below the next address: the reads stay, and
the reuse cell, a present object, is not the new address. -/
theorem ResetOuterFast.constructorLet {primitives : Runtime.Primitives}
    {masked : List FVarId} {indices : List Nat} {size : Nat}
    {token flag : FVarId} {cell : CertiLean.Runtime.Address}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (holds : ResetOuterFast masked indices size token flag cell state)
    (below : state.HeapBelowNext)
    (fresh : ∀ other ∈ token :: flag :: masked, other.name ≠ declaration.fvarId.name)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value
        evaluatedState value) :
    ResetOuterFast masked indices size token flag cell
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  refine holds.of_reads (fun id member =>
    EvalLet.referenceConstructor_read valueShape reference evaluation (fresh id member)) ?_
  obtain ⟨object, rfl, rfl⟩ :=
    EvalLet.referenceConstructor_allocates valueShape reference evaluation
  obtain ⟨-, -, -, ⟨present, -, -, lookup, -⟩, -⟩ := holds
  exact CertiLean.Runtime.State.allocate_preserves_lookup state _ cell
    (Nat.ne_of_lt (below _ _ lookup))

/-- A constructor `let` with a runtime field keeps `ResetOuterSlow` when its local has the name of
no local of `flag :: owned`: the allocation keeps every read. -/
theorem ResetOuterSlow.constructorLet {primitives : Runtime.Primitives}
    {context : Direct.Context} {owned : List FVarId} {flag : FVarId}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (holds : ResetOuterSlow context owned flag state)
    (fresh : ∀ other ∈ flag :: owned, other.name ≠ declaration.fvarId.name)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value
        evaluatedState value) :
    ResetOuterSlow context owned flag
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  obtain ⟨object, rfl, rfl⟩ :=
    EvalLet.referenceConstructor_allocates valueShape reference evaluation
  exact (holds.of_reads fun _ => rfl).write fresh

/-- `localArguments arguments`: the locals among the arguments `arguments`, in order. -/
def localArguments (arguments : Array (Arg .impure)) : List FVarId :=
  arguments.toList.filterMap fun
    | .fvar id => some id
    | _ => none

/-- The locals among arguments that are the locals `consumed` are `consumed`. -/
theorem localArguments_eq {arguments : Array (Arg .impure)} {consumed : List FVarId}
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure)) :
    localArguments arguments = consumed := by
  rw [localArguments, arguments_eq, List.filterMap_map]
  exact List.filterMap_some

section ReuseLetReady

attribute [local instance 5] instDecidableEqOfLawfulBEq

/-- `reuseLetReady masked declaration owned`: a constructor `let` with a runtime field passes when
its local arguments and the locals `masked` are pairwise distinct locals of the owned locals
`owned`, which are pairwise distinct; every other `let` passes. -/
def reuseLetReady (masked : List FVarId) (declaration : LetDecl .impure) (owned : List FVarId) :
    Bool :=
  match declaration.value with
  | .ctor info arguments =>
    if info.size = 0 && info.usize = 0 && info.ssize = 0 then true
    else
      decide ((localArguments arguments ++ masked).Nodup ∧ owned.Nodup ∧
        ∀ id ∈ localArguments arguments ++ masked, id ∈ owned)
  | _ => true

/-- A constructor `let` with a runtime field whose arguments are the locals `consumed` that passes
`reuseLetReady masked` at the owned locals `owned` splits them into `consumed`, `masked` and the
others `rest`, none of `masked ++ rest` among `consumed`. -/
theorem reuseLetReady_split {masked owned consumed : List FVarId} {declaration : LetDecl .impure}
    {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (ready : reuseLetReady masked declaration owned = true) :
    ∃ rest, owned.Perm (consumed ++ (masked ++ rest)) ∧ ∀ id ∈ masked ++ rest, id ∉ consumed := by
  rcases declaration with ⟨fvarId, binderName, type, value⟩
  dsimp only at valueShape
  subst valueShape
  simp only [reuseLetReady] at ready
  rw [ite_eq_right_of_eq_false _ _ (eq_false reference), localArguments_eq arguments_eq,
    decide_eq_true_eq] at ready
  obtain ⟨nodup, ownedNodup, sub⟩ := ready
  refine ⟨owned.filter fun id => !((consumed ++ masked).contains id), ?_, ?_⟩
  · rw [← List.append_assoc]
    refine (List.perm_ext_iff_of_nodup ownedNodup ?_).mpr fun id => ?_
    · refine List.nodup_append.mpr ⟨nodup, ownedNodup.filter _, fun a inside b member same => ?_⟩
      subst same
      have := (List.mem_filter.mp member).2
      simp [inside] at this
    · constructor
      · intro member
        by_cases inside : id ∈ consumed ++ masked
        · exact List.mem_append_left _ inside
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨member, by simp [inside]⟩)
      · intro member
        rcases List.mem_append.mp member with inside | inside
        · exact sub id inside
        · exact (List.mem_filter.mp inside).1
  · intro id member inConsumed
    rcases List.mem_append.mp member with inMasked | inRest
    · exact (List.nodup_append.mp nodup).2.2 id inConsumed id inMasked rfl
    · have := (List.mem_filter.mp inRest).2
      simp [inConsumed] at this

end ReuseLetReady

/-- The heap lies below the next address at the entry fact of a reuse switch, on both arms
(`ResetCellsFact.below`). -/
theorem ResetReuseEntryHeldCells.below {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state) :
    state.HeapBelowNext := by
  rcases holds with ⟨_, _, _, cellFact, _⟩ | ⟨_, covered, _⟩
  · exact cellFact.below
  · exact covered.below

/-- **A constructor `let` at the entry of a reset block's body, at `letHeld`.** A constructor `let
y := ctor info xs` with a runtime field, whose arguments `xs` are the locals `consumed` of object
type, keeps `ResetReuseEntryHeldCells` at the owned locals `letHeld`, when the owned locals `held`
split into `consumed`, the masked locals `masked` and others `rest`, none of `masked ++ rest` among
`consumed`, and `y` has a name that none of `masked ++ rest`, `token` and `flag` has, for every
frame, list of open cells, each named by a frame value, typed state and evaluation:
`ResetReuseEntryHeldCells.constructorLet` at the kept locals `masked ++ rest`, keeping every masked
local and its index. -/
theorem ResetReuseEntryHeldCells.constructorLetHeld {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {held masked rest consumed : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (split : held.Perm (consumed ++ (masked ++ rest)))
    (kept : ∀ id ∈ masked ++ rest, id ∉ consumed)
    (fresh : ∀ other ∈ masked ++ rest, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry :
      ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells state)
    (typed : SourceStateTyped directContext state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntryHeldCells directContext frame (letHeld declaration held) masked indices size
      token flag cells
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  have contains_iff : ∀ id, arguments.contains (.fvar id) = true ↔ id ∈ consumed := by
    intro id
    rw [Array.contains_iff_mem, ← Array.mem_toList_iff, arguments_eq, List.mem_map]
    exact ⟨fun ⟨other, member, same⟩ => by cases same; exact member,
      fun member => ⟨id, member, rfl⟩⟩
  have general : ResetReuseEntryHeldCells directContext frame
      (declaration.fvarId :: (masked ++ rest)) masked indices size token flag cells
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) :=
    ResetReuseEntryHeldCells.constructorLet (kept := masked ++ rest) (masked' := masked)
      (indices' := indices) valueShape arguments_eq reference objectTypes split
      (fun _ member => member) id fresh
      (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh flagFresh
      named entry typed evaluation
  have heldEq := letHeld_of_reference (owned := held) valueShape reference
  rw [heldEq]
  refine general.perm (List.Perm.cons _ ?_)
  have filtered := split.filter (fun id => !arguments.contains (.fvar id))
  rw [List.filter_append] at filtered
  have none : consumed.filter (fun id => !arguments.contains (.fvar id)) = [] :=
    List.filter_eq_nil_iff.mpr fun id member => by rw [(contains_iff id).mpr member]; decide
  have all : (masked ++ rest).filter (fun id => !arguments.contains (.fvar id)) = masked ++ rest :=
    List.filter_eq_self.mpr fun id member => by
      cases found : arguments.contains (.fvar id) with
      | false => rfl
      | true => exact absurd ((contains_iff id).mp found) (kept id member)
  rw [none, all, List.nil_append] at filtered
  exact filtered.symm

/--
**`let`s of unboxed scalar literals, boxed scalars and constructors before a code.** The `let`s
`lets`, each of an unboxed scalar literal, of a value that lowers to `lean_box(index)` with
`index < 2 ^ 31` at an object type, or of a constructor with a runtime field (`values`), before
`next` extend a counted simulation of `next` at `headroom` and the fact `fact` at the owned locals
`letsHeld lets held` that they leave from `held` to one of `lets.foldr .let next` at the same
headroom and `fact held`, at every result relation, Clight tail and lexical root, for every family
of facts `fact` indexed by lists of owned locals, every list `held` and every check `ready`, when
along the `let`s each binds a local whose name no owned local has and passes `ready` (`readyLets`,
`letsReady`), the write of the local of a literal `let` keeps `fact` at every list of owned locals
none of which has its name (`keep`), the write of the tagged value of an index to the local of a
boxed `let` keeps `fact` with that local owned in front (`keepBoxed`), and the evaluation of a
constructor `let` that passes `ready` keeps `fact` at `letHeld` from every typed state
(`keepCtor`). A constructor `let` needs the constructor layer (`includes`), the object setter
header (`setterHeader`) and room for one more count (`room`). A literal `let` keeps the state
(`scalarLiteralLet_unheaped`, `LocatedEntryRelation.countedScalarLiteralLetRecursive`), a boxed
one keeps it and binds the tagged value of its index (`Clight1.BoxedScalarValue.evalLet_result`,
`LocatedEntryRelation.countedBoxedScalarLetRecursive`), and a constructor one allocates
(`LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith`). `literalRefinement` states,
when `lets` is not empty, that every literal step of the primitive set is a step of the concrete
literal relation.
-/
theorem LocatedEntryRelation.countedHeldLetsRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {lets : List (LetDecl .impure)}
    (literalRefinement :
      lets ≠ [] → CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact : List FVarId → CertiLean.Runtime.State → Prop}
    {held : List FVarId}
    {ready : LetDecl .impure → List FVarId → Bool}
    (values : ∀ declaration ∈ lets, (∃ literal, declaration.value = .lit literal ∧
        LiteralLowering.IsScalarLiteral literal) ∨
      (∃ index, Clight1.BoxedScalarValue index declaration.value ∧ index < 2 ^ 31 ∧
        Direct.isObjectType declaration.type = true) ∨
      ∃ info arguments, declaration.value = .ctor info arguments ∧
        ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (includes : (∃ declaration ∈ lets, ∃ info arguments, declaration.value = .ctor info arguments ∧
        ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) →
      ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterHeader : (∃ declaration ∈ lets, ∃ info arguments,
        declaration.value = .ctor info arguments ∧
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) →
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (room : (∃ declaration ∈ lets, ∃ info arguments, declaration.value = .ctor info arguments ∧
        ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) →
      1 + headroom < 2 ^ 31)
    (readyLets : letsReady ready lets held = true)
    (keep : ∀ declaration ∈ lets, ∀ {owned : List FVarId} {state : CertiLean.Runtime.State}
      {value : CertiLean.Runtime.Value}, (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) →
        fact owned state → fact owned (state.write declaration.fvarId value))
    (keepBoxed : ∀ declaration ∈ lets, ∀ {owned : List FVarId}
      {state : CertiLean.Runtime.State} {index : Nat},
        (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) → fact owned state →
          fact (declaration.fvarId :: owned)
            (state.write declaration.fvarId (.tagged index)))
    (keepCtor : ∀ declaration ∈ lets, ∀ info arguments, declaration.value = .ctor info arguments →
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) →
      ∀ {owned : List FVarId} {state evaluatedState : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value},
        (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) → ready declaration owned = true →
        fact owned state →
        SourceStateTyped directContext state →
        EvalLet (Runtime.model primitives) state declaration.type declaration.value
          evaluatedState value →
        fact (letHeld declaration owned)
          ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom
        (fact (letsHeld lets held)) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fact held)
      (lets.foldr (fun declaration code => .let declaration code) next) root clightTail := by
  induction lets generalizing held with
  | nil => exact nextRecursive
  | cons declaration rest restRecursive =>
    have refinement := literalRefinement (List.cons_ne_nil _ _)
    obtain ⟨fresh, isReady, restReady⟩ := letsReady_cons.mp readyLets
    rw [letsHeld, List.foldl_cons] at nextRecursive
    have restValues := fun other member => values other (List.mem_cons_of_mem _ member)
    have restIncludes := fun (found : ∃ other ∈ rest, ∃ info arguments,
        other.value = .ctor info arguments ∧
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) => includes (by
      obtain ⟨other, member, shape⟩ := found
      exact ⟨other, List.mem_cons_of_mem _ member, shape⟩)
    have restSetter := fun (found : ∃ other ∈ rest, ∃ info arguments,
        other.value = .ctor info arguments ∧
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) => setterHeader (by
      obtain ⟨other, member, shape⟩ := found
      exact ⟨other, List.mem_cons_of_mem _ member, shape⟩)
    have restRoom := fun (found : ∃ other ∈ rest, ∃ info arguments,
        other.value = .ctor info arguments ∧
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) => room (by
      obtain ⟨other, member, shape⟩ := found
      exact ⟨other, List.mem_cons_of_mem _ member, shape⟩)
    have restRec := restRecursive (held := letHeld declaration held) (fun _ => refinement)
      restValues restIncludes restSetter restRoom restReady
      (fun other member => keep other (List.mem_cons_of_mem _ member))
      (fun other member => keepBoxed other (List.mem_cons_of_mem _ member))
      (fun other member => keepCtor other (List.mem_cons_of_mem _ member)) nextRecursive
    rcases values declaration List.mem_cons_self with
      ⟨literal, valueShape, isScalar⟩ | ⟨index, valueShape, fit, objectType⟩ |
        ⟨info, arguments, valueShape, reference⟩
    · rw [letHeld_of_lit valueShape] at restRec
      exact LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
        ⟨environment.directContext_eq⟩ refinement valueShape isScalar
        (fun holds evaluation => by
          obtain ⟨rfl, -⟩ := scalarLiteralLet_unheaped refinement valueShape isScalar evaluation
          exact keep declaration List.mem_cons_self fresh holds)
        restRec
    · rw [letHeld_of_boxed valueShape] at restRec
      exact LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
        environment boxHeader refinement valueShape fit objectType
        (nextFact := fact (declaration.fvarId :: held))
        (fun holds evaluation => by
          obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
          exact keepBoxed declaration List.mem_cons_self fresh holds)
        restRec
    · have found : ∃ other ∈ declaration :: rest, ∃ info arguments,
          other.value = .ctor info arguments ∧
            ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) :=
        ⟨declaration, List.mem_cons_self, info, arguments, valueShape, reference⟩
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds
      exact
        LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith (includes found)
          environment.checkedProgramInput environment.directContext_eq environment.functionNames
          (setterHeader found) valueShape reference (room found)
          (fun holds typed evaluation => keepCtor declaration List.mem_cons_self info arguments
            valueShape reference fresh isReady holds typed evaluation)
          (extra := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located
            exact withEntryPremises_append [_]
              (restRec reservedValid rootAvoids rootBelow localsUnreserved located))
          reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial


/-- A local written with an address whose object, if any, is counted is counted after the write,
for every state, local and address. -/
theorem _root_.CertiLean.Runtime.State.CountedAt.write_heap {state : CertiLean.Runtime.State}
    {written : FVarId} {address : CertiLean.Runtime.Address}
    (counted : ∀ object, state.heap address = some object → object.header.references ≠ .uncounted) :
    (state.write written (.heap address)).CountedAt written := by
  intro found read object lookup
  rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at read
  cases read
  exact counted object lookup

namespace JumpStructuralEnvironment

section NestedKept

open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.CompCert.V318.Concrete.Laws

/-! The two theorems below share the premises of the nested reset block with a kept fact. -/

variable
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
        some ids.release.projection.objectLayout)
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
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepErasure : ∀ {state later : CertiLean.Runtime.State}, keep state →
      later.CountErasure state →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)

include projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
    outerFresh guardedFresh keepWrite keepErasure

/--
`countedCoveredResetNestedKeptRecursive` under one further entry premise `extra` that the steps of
the block keep (`KeepsLetAssign`, `KeepsJump`, `KeepsIncrementZero`, `KeepsDecrement`,
`KeepsRelease`, `KeepsPreserveTarget`), on the entry premises of the block and of the bodies of both
arms, for every premise `extra` with these laws and every frame, list of owned locals, list of open
cells, fact `keep` and list of guarded locals there: each arm is
`countedCoveredResetEntryCellsExtra`. The theorem below is its case at `extra := True`.
-/
theorem countedCoveredResetNestedKeptExtra
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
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
                        outerFlag cell sourceState ∧ keep sourceState,
                  extra]))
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
                      ResetOuterSlow directContext owned outerFlag sourceState ∧
                        keep sourceState,
                  extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.jp decl next)
      clightTail root
      (entryPremises :=
        [CountsReady (headroom + sw.masked.length),
          fun _ source _ => (ResetReuseEntryHeldCells directContext frame (sw.origin :: owned)
            outerMasked outerIndices outerSize outerToken outerFlag cells source ∧
            ResetPositions sw.origin sw.released sw.masked indices source ∧
            ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source,
          extra]) := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
  obtain ⟨⟨entry, positions, boxed⟩, kept⟩ := holds
  rcases entry with ⟨cell, fields, flagRead, cellFact, tokenRead, object, maskedReads, nonScalar,
    length⟩ | ⟨flagRead, cellFact, heldBoxed⟩
  · have recursive := countedCoveredResetEntryCellsExtra (frame := .heap cell :: frame)
      (cells := cell :: cells) (clightTail := clightTail)
      (keep := fun state =>
        ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
          keep state)
      (guarded := guarded ++ outerToken :: outerFlag :: outerMasked)
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
      functionNames compatibility argumentsEnvironment header structural switch params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (named other member))
      (fun other member =>
        (List.mem_append.mp member).elim (guardedFresh other) (outerFresh other))
      (fun kept fresh =>
        ⟨kept.1.write fun other member => fresh other (List.mem_append_right _ member),
          keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
      (fun kept erasure heaps =>
        ⟨kept.1.of_reads (fun id _ => erasure.read id) (heaps _ List.mem_cons_self),
          keepErasure kept.2 erasure fun other member =>
            heaps other (List.mem_cons_of_mem _ member)⟩)
      extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
      (fastRecursive cell)
    exact recursive valid avoids below unreserved located counts
      ⟨⟨(ResetCellsFact.cons_owned_iff tokenRead).mp cellFact, fun _ _ => positions, boxed⟩,
        ⟨flagRead, tokenRead, fields, object, maskedReads, nonScalar, length⟩, kept⟩ extraHeld
  · have recursive := countedCoveredResetEntryCellsExtra (clightTail := clightTail)
      (keep := fun state => ResetOuterSlow directContext owned outerFlag state ∧ keep state)
      (guarded := guarded ++ outerFlag :: owned)
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
      functionNames compatibility argumentsEnvironment header structural switch params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct named
      (fun other member => by
        rcases List.mem_append.mp member with member | member
        · exact guardedFresh other member
        rcases List.mem_cons.mp member with rfl | member
        · exact outerFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · have inner : other ∈ sw.masked ++ sw.origin :: owned :=
            List.mem_append_right _ (List.mem_cons_of_mem _ member)
          exact ⟨checkFresh other (List.mem_append_right _ member), tokenFresh other inner,
            flagFresh other inner, fun pair pairMember => (releasedFresh pair pairMember).2 other
              inner⟩)
      (fun kept fresh =>
        ⟨kept.1.write fun other member => fresh other (List.mem_append_right _ member),
          keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
      (fun kept erasure heaps => ⟨kept.1.of_reads erasure.read, keepErasure kept.2 erasure heaps⟩)
      extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
      slowRecursive
    exact recursive valid avoids below unreserved located counts
      ⟨⟨cellFact, fun _ _ => positions, boxed⟩,
        ⟨flagRead, heldBoxed.subset fun _ member => List.mem_cons_of_mem _ member⟩, kept⟩ extraHeld

/--
**A reset block in the body of an enclosing reset block, with a kept fact.** The theorem
`countedCoveredResetNestedRecursive` together with a fact `keep` of the enclosing blocks: for every
fact `keep` that each write of a local named by no local of `guarded` keeps (`keepWrite`) and each
count erasure that keeps the objects at the open cells `cells` keeps (`keepErasure`), when no local
of `guarded` has the name of `c`, `t`, `f` or a projected local (`guardedFresh`) and the body of
the block has a simulation on each arm at the facts of that theorem and `keep`, the block has a
simulation at its entry fact and `keep`. On each arm `countedCoveredResetEntryCellsRecursive` keeps
the arm's fact and `keep` together (the guarded locals of both, and the open cells of the fast arm
contain `cells`). With `keep` the facts of further enclosing blocks, it gives a reset block at every
nesting depth.
-/
theorem countedCoveredResetNestedKeptRecursive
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
                        outerFlag cell sourceState ∧ keep sourceState]))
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
                      ResetOuterSlow directContext owned outerFlag sourceState ∧
                        keep sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => (ResetReuseEntryHeldCells directContext frame (sw.origin :: owned)
          outerMasked outerIndices outerSize outerToken outerFlag cells source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source)
      (.jp decl next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedCoveredResetNestedKeptExtra (extra := fun _ _ _ => True) projection_eq certificate
      composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
      objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
      argumentsEnvironment header structural switch params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh
      guardedFresh keepWrite keepErasure (by unfold KeepsLetAssign; intros; trivial)
      (by unfold KeepsJump; intros; trivial) (by unfold KeepsIncrementZero; intros; trivial)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial)
      (fun cell {_} callContinuation_eq {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (fastRecursive cell callContinuation_eq bodyLowering))
      fun {_} callContinuation_eq {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (slowRecursive callContinuation_eq bodyLowering))

end NestedKept

section ResetNested

open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.CompCert.V318.Concrete.Laws

variable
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
        some ids.release.projection.objectLayout)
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

include projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
    outerFresh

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
joins the two arms. It is `countedCoveredResetNestedKeptRecursive` at the fact `True`.
-/
theorem countedCoveredResetNestedRecursive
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
  refine CountedLocatedRecursiveWith.of_exists (index := Unit)
    (facts := fun _ source => (ResetReuseEntryHeldCells directContext frame (sw.origin :: owned)
        outerMasked outerIndices outerSize outerToken outerFlag cells source ∧
      ResetPositions sw.origin sw.released sw.masked indices source ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ True)
    (fun _ holds => ⟨(), holds, trivial⟩) fun _ => ?_
  exact countedCoveredResetNestedKeptRecursive (clightTail := clightTail) (keep := fun _ => True)
    (guarded := []) projection_eq certificate composites_eq includes decrementRefinement
    checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
    decrementHeader functionNames compatibility argumentsEnvironment header structural switch
    params typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
    flagFresh distinct named outerFresh (fun _ member => absurd member List.not_mem_nil)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (by
      intro cell
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp
          (fastRecursive cell callContinuation_eq bodyLowering valid avoids below unreserved
            located)
          fun premise member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact held _ List.mem_cons_self
            · rcases List.mem_singleton.mp member with rfl
              obtain ⟨entry, kept, -⟩ := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
              exact ⟨entry, kept⟩)
    (by
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp
          (slowRecursive callContinuation_eq bodyLowering valid avoids below unreserved located)
          fun premise member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact held _ List.mem_cons_self
            · rcases List.mem_singleton.mp member with rfl
              obtain ⟨entry, kept, -⟩ := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
              exact ⟨entry, kept⟩)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A reset block whose reuse switch runs in the body of an enclosing reset block, after
`let`s.** Under lexical entries anchored at `root` and before the Clight tail `clightTail`, the
reset block `jp resetjp t f := (lets; jp reusejp z := body; cases f ...); next` of
`countedCoveredResetNestedRecursive`, whose body runs the `let`s `lets` (`literals`), none or more,
each of an unboxed scalar literal, of a value that lowers to `lean_box(index)` with `index < 2 ^ 31`
at an object type, or of a constructor with a runtime field whose arguments are locals of object
type, each binding a local whose name no owned local before it has and each constructor consuming
owned locals other than `masked` (`readyLets`, `reuseLetReady`, by `rfl` at no `let`), before
the reuse switch of
`LocatedEntryRelation.countedHeldReuseJoinKeptRecursive` on its flag `f` and token `t` at the owned
locals `letsHeld lets (masked ++ owned)` that they leave (`slowReorder`, `fastReorder`), has a
counted simulation from `headroom + masked.length` at the entry fact `ResetReuseEntryHeldCells
directContext frame (x :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells` of
the body of an enclosing `resetjp`, with `ResetPositions` and `ObjectLocalsBoxed` of the block, for
every frame, list of owned locals, list `cells` of open reuse cells, each named by a frame value,
and enclosing field locals, indices and size, under the premises of both theorems, when the locals
of `lets` have the name of no local of `outerToken :: outerFlag :: outerMasked`, of `t`, of `f` or
of a local of `masked ++ owned`, no local of `outerToken :: outerFlag :: outerMasked` has the name
of the new local of the slow reuse arm or of `z` (`reuseFresh`), no local of `owned` has the name of
that new local (`ownedAllocFresh`), the locals that the reuse switch keeps are owned locals of the
enclosing block (`restKept`), and the body of `reusejp` has a simulation at the entry fact
`ResetReuseEntryHeldCells directContext frame (z :: restOwned) outerMasked outerIndices outerSize
outerToken outerFlag cells` of the enclosing reuse switch, at the owned locals `z :: restOwned`,
with `z` counted (`reuseBodyRecursive`). On each arm of the enclosing block
`LocatedEntryRelation.countedHeldLetsRecursive` runs the `let`s, whose steps keep the entry fact
(`ResetReuseEntryHeldCells.writeFresh` for a literal, `ResetReuseEntryHeldCells.writeOwned` with the
local owned for a boxed scalar, `ResetReuseEntryHeldCells.constructorLetHeld` for a constructor) and
`ResetOuterFast` (`ResetOuterFast.write`, `ResetOuterFast.constructorLet`) or `ResetOuterSlow`
(`ResetOuterSlow.write`, `ResetOuterSlow.constructorLet`). On the fast arm the reuse switch keeps
`ResetOuterFast` with the enclosing reuse cell open (`ResetOuterFast.write`,
`ResetOuterFast.of_reads`, `ResetOuterFast.scalarSet`, `ResetOuterFast.usizeSet`), which gives the
fast case of that entry fact (`ResetOuterFast.entry`); on the slow arm it keeps `ResetOuterSlow`
(`ResetOuterSlow.write`, `ResetOuterSlow.of_reads`), with `z` owned after the jump
(`ResetOuterSlow.bind`), which gives the slow case (`ResetOuterSlow.entry`). On both arms the jump
writes to `z` a counted object (`State.CountedAt.write_heap`).
-/
theorem countedCoveredResetNestedLiteralsReuseRecursive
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
    {lets : List (LetDecl .impure)}
    (value :
      decl.value = lets.foldr (fun declaration code => .let declaration code)
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))))
    (literalRefinement :
      lets ≠ [] → CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (literals : ∀ declaration ∈ lets, ((∃ literal, declaration.value = .lit literal ∧
        LiteralLowering.IsScalarLiteral literal) ∨
        (∃ index, Clight1.BoxedScalarValue index declaration.value ∧ index < 2 ^ 31 ∧
          Direct.isObjectType declaration.type = true) ∨
        ∃ info arguments, ∃ consumed : List FVarId, declaration.value = .ctor info arguments ∧
          arguments.toList = consumed.map (fun id => (.fvar id : Arg .impure)) ∧
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) ∧
          ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
            Direct.isObjectType type = true) ∧
      (∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ declaration.fvarId.name) ∧
      token.fvarId.name ≠ declaration.fvarId.name ∧ flag.fvarId.name ≠ declaration.fvarId.name ∧
      ∀ other ∈ sw.masked ++ owned, other.name ≠ declaration.fvarId.name)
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
    (slowReorder : (letsHeld lets (sw.masked ++ owned)).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (letsHeld lets (sw.masked ++ owned)))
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
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation
              reuseJoin.value
              bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    frame (z.fvarId :: restOwned) outerMasked outerIndices outerSize outerToken
                    outerFlag cells sourceState ∧ sourceState.CountedAt z.fvarId]))
    (readyLets : letsReady (reuseLetReady sw.masked) lets (sw.masked ++ owned) = true :=
      by rfl) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => ResetReuseEntryHeldCells directContext frame (sw.origin :: owned) outerMasked
          outerIndices outerSize outerToken outerFlag cells source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail := by
  have values : ∀ declaration ∈ lets, (∃ literal, declaration.value = .lit literal ∧
        LiteralLowering.IsScalarLiteral literal) ∨
      (∃ index, Clight1.BoxedScalarValue index declaration.value ∧ index < 2 ^ 31 ∧
        Direct.isObjectType declaration.type = true) ∨
      ∃ info arguments, declaration.value = .ctor info arguments ∧
        ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) := fun declaration member => by
    rcases (literals declaration member).1 with literal | boxed |
        ⟨info, arguments, -, valueShape, -, reference, -⟩
    · exact Or.inl literal
    · exact Or.inr (Or.inl boxed)
    · exact Or.inr (Or.inr ⟨info, arguments, valueShape, reference⟩)
  have ctorData : ∀ declaration ∈ lets, ∀ info arguments,
      declaration.value = .ctor info arguments →
        ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) → ∃ consumed : List FVarId,
          arguments.toList = consumed.map (fun id => (.fvar id : Arg .impure)) ∧
          ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
            Direct.isObjectType type = true := by
    intro declaration member info arguments valueShape reference
    rcases (literals declaration member).1 with ⟨literal, literalShape, -⟩ |
        ⟨index, boxedShape, -, -⟩ | ⟨info', arguments', consumed, ctorShape, arguments_eq, -,
          objectTypes⟩
    · rw [valueShape] at literalShape
      cases literalShape
    · rw [valueShape] at boxedShape
      cases boxedShape with
      | constructor scalar =>
        obtain ⟨size, usize, ssize⟩ := scalar
        simp [size, usize, ssize] at reference
    · rw [valueShape] at ctorShape
      cases ctorShape
      exact ⟨consumed, arguments_eq, objectTypes⟩
  exact countedCoveredResetNestedRecursive projection_eq certificate composites_eq includes
    decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    structural switch params typed declarationType discriminantType releasedFresh checkReleased
    checkFresh tokenFresh flagFresh distinct named outerFresh
    (fun cell => by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      have cellsNamed : ∀ other ∈ cell :: cells,
          CertiLean.Runtime.Value.heap other ∈ .heap cell :: frame := fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (named other member)
      refine LocatedEntryRelation.countedHeldLetsRecursive (certified := certified)
        argumentsEnvironment header literalRefinement
        (fact := fun held source => ResetReuseEntryHeldCells directContext (.heap cell :: frame)
          held sw.masked indices sw.size token.fvarId flag.fvarId (cell :: cells) source ∧
            ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell source)
        (held := sw.masked ++ owned) (ready := reuseLetReady sw.masked) values
        (fun _ => constructorIncludes) (fun _ => objectSetHeader) (fun _ => room) readyLets
        (fun declaration member {_} {_} {_} heldFresh holds => by
          obtain ⟨-, outer, tokenFresh, flagFresh, ownedFresh⟩ := literals declaration member
          exact ⟨holds.1.writeFresh heldFresh
              (fun other inside => ownedFresh other (List.mem_append_left _ inside)) tokenFresh
              flagFresh,
            holds.2.write outer⟩)
        (fun declaration member {_} {_} {_} heldFresh holds => by
          obtain ⟨-, outer, tokenFresh, flagFresh, ownedFresh⟩ := literals declaration member
          exact ⟨holds.1.writeOwned heldFresh
              (fun other inside => ownedFresh other (List.mem_append_left _ inside)) tokenFresh
              flagFresh (by nofun) (fun same _ => by cases same),
            holds.2.write outer⟩)
        (fun declaration member info arguments valueShape reference {_} {_} {_} {_} heldFresh
            isReady holds typed evaluation => by
          obtain ⟨-, outer, tokenFresh, flagFresh, -⟩ := literals declaration member
          obtain ⟨consumed, arguments_eq, objectTypes⟩ :=
            ctorData declaration member info arguments valueShape reference
          obtain ⟨rest, split, kept⟩ :=
            reuseLetReady_split valueShape arguments_eq reference isReady
          exact ⟨holds.1.constructorLetHeld valueShape arguments_eq reference objectTypes split
              kept (fun other inside =>
                heldFresh other (split.symm.subset (List.mem_append_right _ inside)))
              tokenFresh flagFresh cellsNamed typed evaluation,
            holds.2.constructorLet valueShape reference holds.1.below outer evaluation⟩) ?_
      exact LocatedEntryRelation.countedHeldReuseJoinKeptRecursive (frame := .heap cell :: frame)
        (cells := cell :: cells) (held := letsHeld lets (sw.masked ++ owned))
        (masked := sw.masked)
        (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
        (keep := ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell)
        (guarded := outerToken :: outerFlag :: outerMasked)
        (bodyKeep := fun state =>
          ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
            state.CountedAt z.fvarId)
        constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
        littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
        reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
        storedPositions fastReorder zFresh cellsNamed
        (fun other member => (reuseFresh other member).1) (fun kept fresh => kept.write fresh)
        (fun kept reads heaps => kept.of_reads (fun id _ => reads id) (heaps _ List.mem_cons_self))
        (fun kept step => kept.scalarSet step) (fun kept step => kept.usizeSet step)
        (fun kept counted => ⟨kept.write fun other member => (reuseFresh other member).2,
          CertiLean.Runtime.State.CountedAt.write_heap counted⟩)
        (fun {reuseContinuation} same {reuseSurface reuseInitial reuseFinal reuseBodies}
            reuseLowering => by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds
          exact reuseBodyRecursive (same.trans callContinuation_eq) reuseLowering valid avoids
            below unreserved located counts ⟨holds.2.1.entry holds.1, holds.2.2⟩))
    (by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      have slowWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
          {value : CertiLean.Runtime.Value},
          ResetOuterSlow directContext owned outerFlag state →
            ResetOuterSlow directContext owned outerFlag (state.write declaration.fvarId value) :=
        fun declaration member {_} {_} holds => by
          obtain ⟨-, outer, -, -, ownedFresh⟩ := literals declaration member
          refine holds.write fun other inside => ?_
          rcases List.mem_cons.mp inside with rfl | inside
          · exact outer _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact ownedFresh other (List.mem_append_right _ inside)
      refine LocatedEntryRelation.countedHeldLetsRecursive (certified := certified)
        argumentsEnvironment header literalRefinement
        (fact := fun held source => ResetReuseEntryHeldCells directContext frame held sw.masked
          indices sw.size token.fvarId flag.fvarId cells source ∧
          ResetOuterSlow directContext owned outerFlag source)
        (held := sw.masked ++ owned) (ready := reuseLetReady sw.masked) values
        (fun _ => constructorIncludes) (fun _ => objectSetHeader) (fun _ => room) readyLets
        (fun declaration member {_} {_} {_} heldFresh holds => by
          obtain ⟨-, -, tokenFresh, flagFresh, ownedFresh⟩ := literals declaration member
          exact ⟨holds.1.writeFresh heldFresh
              (fun other inside => ownedFresh other (List.mem_append_left _ inside)) tokenFresh
              flagFresh, slowWrite declaration member holds.2⟩)
        (fun declaration member {_} {_} {_} heldFresh holds => by
          obtain ⟨-, -, tokenFresh, flagFresh, ownedFresh⟩ := literals declaration member
          exact ⟨holds.1.writeOwned heldFresh
              (fun other inside => ownedFresh other (List.mem_append_left _ inside)) tokenFresh
              flagFresh (by nofun) (fun same _ => by cases same),
            slowWrite declaration member holds.2⟩)
        (fun declaration member info arguments valueShape reference {_} {_} {_} {_} heldFresh
            isReady holds typed evaluation => by
          obtain ⟨-, outer, tokenFresh, flagFresh, ownedFresh⟩ := literals declaration member
          obtain ⟨consumed, arguments_eq, objectTypes⟩ :=
            ctorData declaration member info arguments valueShape reference
          obtain ⟨rest, split, kept⟩ :=
            reuseLetReady_split valueShape arguments_eq reference isReady
          refine ⟨holds.1.constructorLetHeld valueShape arguments_eq reference objectTypes split
              kept (fun other inside =>
                heldFresh other (split.symm.subset (List.mem_append_right _ inside)))
              tokenFresh flagFresh named typed evaluation,
            holds.2.constructorLet valueShape reference (fun other inside => ?_) evaluation⟩
          rcases List.mem_cons.mp inside with rfl | inside
          · exact outer _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact ownedFresh other (List.mem_append_right _ inside)) ?_
      exact LocatedEntryRelation.countedHeldReuseJoinKeptRecursive (frame := frame)
        (cells := cells) (held := letsHeld lets (sw.masked ++ owned)) (masked := sw.masked)
        (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
        (keep := ResetOuterSlow directContext owned outerFlag) (guarded := outerFlag :: owned)
        (bodyKeep := fun state => ResetOuterSlow directContext (z.fvarId :: owned) outerFlag state ∧
          state.CountedAt z.fvarId)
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
        (fun kept counted =>
          ⟨kept.bind (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).2,
            CertiLean.Runtime.State.CountedAt.write_heap counted⟩)
        (fun {reuseContinuation} same {reuseSurface reuseInitial reuseFinal reuseBodies}
            reuseLowering => by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds
          exact reuseBodyRecursive (same.trans callContinuation_eq) reuseLowering valid avoids
            below unreserved located counts ⟨holds.2.1.entry holds.1 fun id member => by
              rcases List.mem_cons.mp member with rfl | member
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (restKept id member), holds.2.2⟩))

end ResetNested

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
